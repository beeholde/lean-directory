import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

/-- A computation whose every error outcome leaves the state unchanged. -/
private def ErrPure {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (code : UInt64) (s' : SvmState), m s = .err code s' → s' = s

/-- A computation that never errors (its state may still change). -/
private def NeverErr {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState), ∃ a s', m s = .ok a s'

/-- Every outcome (success or error) writes only inside `R`. -/
private def Frame (R : UInt64 → Prop) {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s s' : SvmState),
    (∃ a, m s = .ok a s') ∨ (∃ code, m s = .err code s') →
    memEqOutside s'.mem s.mem R

namespace ErrPure

theorem pure {α : Type} (a : α) : ErrPure (Pure.pure a : SolanaM α) := by
  intro s code s' h
  cases h

theorem fail {α : Type} (code : UInt64) : ErrPure (SolanaM.fail code : SolanaM α) := by
  intro s c s' h
  cases h
  rfl

theorem require (cond : Bool) (code : UInt64) : ErrPure (SolanaM.require cond code) := by
  intro s c s' h
  unfold SolanaM.require at h
  cases cond <;> cases h <;> rfl

theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hpure : PureM m) (herr : ErrPure m) (hf : ∀ a, ErrPure (f a)) :
    ErrPure (m >>= f) := by
  intro s code s' h
  change SolanaM.bind m f s = .err code s' at h
  unfold SolanaM.bind at h
  cases hm : m s with
  | err c st =>
    rw [hm] at h
    cases h
    exact herr s code s' hm
  | ok a s1 =>
    rw [hm] at h
    have hs1 : s1 = s := hpure s a s1 hm
    exact (hf a s1 code s' h).trans hs1

theorem cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : ErrPure t) (he : ErrPure e) : ErrPure (if b then t else e) := by
  cases b with
  | false => simpa using he
  | true => simpa using ht

theorem rawLoadU8 (ptr : Ptr) : ErrPure (rawLoadU8 ptr) := by
  intro s code s' h
  unfold LeanSVM.rawLoadU8 at h
  cases h

theorem rawLoadU64 (ptr : Ptr) : ErrPure (rawLoadU64 ptr) := by
  intro s code s' h
  unfold LeanSVM.rawLoadU64 at h
  cases h

theorem of_neverErr {α : Type} {m : SolanaM α} (h : NeverErr m) : ErrPure m := by
  intro s code s' herr
  obtain ⟨a, s1, hok⟩ := h s
  rw [hok] at herr
  cases herr

end ErrPure

namespace NeverErr

theorem pure {α : Type} (a : α) : NeverErr (Pure.pure a : SolanaM α) :=
  fun s => ⟨a, s, rfl⟩

theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NeverErr m) (hf : ∀ a, NeverErr (f a)) : NeverErr (m >>= f) := by
  intro s
  obtain ⟨a, s1, h1⟩ := hm s
  obtain ⟨b, s2, h2⟩ := hf a s1
  refine ⟨b, s2, ?_⟩
  change SolanaM.bind m f s = .ok b s2
  unfold SolanaM.bind
  rw [h1]
  exact h2

theorem cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : NeverErr t) (he : NeverErr e) : NeverErr (if b then t else e) := by
  cases b with
  | false => simpa using he
  | true => simpa using ht

theorem rawLoadU8 (ptr : Ptr) : NeverErr (rawLoadU8 ptr) :=
  fun s => ⟨s.readU8 ptr, s, rfl⟩

theorem rawLoadU64 (ptr : Ptr) : NeverErr (rawLoadU64 ptr) :=
  fun s => ⟨s.readU64 ptr, s, rfl⟩

theorem rawStoreU64 (ptr v : UInt64) : NeverErr (rawStoreU64 ptr v) :=
  fun s => ⟨(), s.writeU64 ptr v, rfl⟩

theorem loadU64 (ptr off : UInt64) : NeverErr (loadU64 ptr off) :=
  rawLoadU64 (ptr + off)

theorem pubkeyEq (p1 p2 : Ptr) : NeverErr (pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  refine bind (rawLoadU64 p1) fun _ => bind (rawLoadU64 p2) fun _ =>
    cond _ (pure false) ?_
  refine bind (rawLoadU64 (p1 + 8)) fun _ => bind (rawLoadU64 (p2 + 8)) fun _ =>
    cond _ (pure false) ?_
  refine bind (rawLoadU64 (p1 + 16)) fun _ => bind (rawLoadU64 (p2 + 16)) fun _ =>
    cond _ (pure false) ?_
  exact bind (rawLoadU64 (p1 + 24)) fun _ =>
    bind (rawLoadU64 (p2 + 24)) fun _ => pure _

theorem pubkeyCopy (dst src : Ptr) : NeverErr (pubkeyCopy dst src) := by
  unfold LeanSVM.pubkeyCopy
  exact bind (rawLoadU64 src) fun w0 =>
    bind (rawStoreU64 dst w0) fun _ =>
    bind (rawLoadU64 (src + 8)) fun w1 =>
    bind (rawStoreU64 (dst + 8) w1) fun _ =>
    bind (rawLoadU64 (src + 16)) fun w2 =>
    bind (rawStoreU64 (dst + 16) w2) fun _ =>
    bind (rawLoadU64 (src + 24)) fun w3 =>
    rawStoreU64 (dst + 24) w3

theorem writeDataU64 (acc : AccountView) (off v : UInt64) :
    NeverErr (AccountView.writeDataU64 acc off v) :=
  rawStoreU64 (acc + (ABI.accDataOffset + off)) v

theorem nextCursor (acc : AccountView) : NeverErr (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  exact bind (rawLoadU8 acc) fun _ =>
    cond _ (bind (rawLoadU64 (acc + ABI.accDataLenOffset)) fun _ => pure _) (pure _)

theorem skipAccounts (cursor : Ptr) (rem : UInt64) :
    NeverErr (Input.skipAccounts cursor rem) := by
  suffices ∀ n : Nat, ∀ (r : UInt64) (c : Ptr), r.toNat = n →
      NeverErr (Input.skipAccounts c r) from this rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r c hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    unfold Input.skipAccounts
    simpa using pure c
  | succ k ih =>
    intro r c hr
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts
    simp only [hne, ↓reduceDIte]
    refine bind (nextCursor c) fun next => ih (r - 1) next ?_
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [UInt64.toNat_sub_of_le _ _
      (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
    omega

end NeverErr

namespace ErrPure

theorem numAccounts (input : Ptr) : ErrPure (Input.numAccounts input) :=
  rawLoadU64 input

theorem dataLen (acc : AccountView) : ErrPure (AccountView.dataLen acc) :=
  rawLoadU64 (acc + ABI.accDataLenOffset)

theorem readDataU64 (acc : AccountView) (off : UInt64) :
    ErrPure (AccountView.readDataU64 acc off) :=
  rawLoadU64 (acc + (ABI.accDataOffset + off))

theorem isSigner (acc : AccountView) : ErrPure (AccountView.isSigner acc) :=
  bind (PureM.rawLoadU8 _) (rawLoadU8 _) fun _ => pure _

theorem isWritable (acc : AccountView) : ErrPure (AccountView.isWritable acc) :=
  bind (PureM.rawLoadU8 _) (rawLoadU8 _) fun _ => pure _

theorem requireSigner (acc : AccountView) (err : UInt64) :
    ErrPure (AccountView.requireSigner acc err) :=
  bind (PureM.isSigner acc) (isSigner acc) fun _ => require _ _

theorem requireWritable (acc : AccountView) (err : UInt64) :
    ErrPure (AccountView.requireWritable acc err) :=
  bind (PureM.isWritable acc) (isWritable acc) fun _ => require _ _

theorem requireNonDup (acc : AccountView) (err : UInt64) :
    ErrPure (AccountView.requireNonDup acc err) :=
  bind (PureM.rawLoadU8 _) (rawLoadU8 _) fun _ => require _ _

theorem requireKeyEq (p1 p2 : Ptr) (err : UInt64) :
    ErrPure (requireKeyEq p1 p2 err) :=
  bind (PureM.pubkeyEq p1 p2) (of_neverErr (NeverErr.pubkeyEq p1 p2)) fun _ =>
    require _ _

theorem parse2 (input : Ptr) : ErrPure (Input.parse2 input) := by
  unfold Input.parse2
  refine bind (PureM.numAccounts input) (numAccounts input) fun n =>
    bind (PureM.require _ _) (require _ _) fun _ =>
    bind (PureM.nextCursor _) (of_neverErr (NeverErr.nextCursor _)) fun _ =>
    bind (PureM.nextCursor _) (of_neverErr (NeverErr.nextCursor _)) fun _ =>
    bind (PureM.skipAccounts _ _) (of_neverErr (NeverErr.skipAccounts _ _)) fun _ =>
    bind (PureM.rawLoadU64 _) (rawLoadU64 _) fun _ => pure _

end ErrPure

namespace Frame

theorem weaken {α : Type} {R1 R2 : UInt64 → Prop} {m : SolanaM α}
    (hSub : ∀ x, R1 x → R2 x) (h : Frame R1 m) : Frame R2 m :=
  fun s s' hout x hx => h s s' hout x (fun hr => hx (hSub x hr))

theorem bind {α β : Type} {R : UInt64 → Prop} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Frame R m) (hf : ∀ a, Frame R (f a)) : Frame R (m >>= f) := by
  intro s s' hout
  cases hm_out : m s with
  | err code st =>
    have hst : st = s' := by
      rcases hout with ⟨b, hb⟩ | ⟨c, hc⟩
      · change SolanaM.bind m f s = .ok b s' at hb
        unfold SolanaM.bind at hb
        rw [hm_out] at hb
        cases hb
      · change SolanaM.bind m f s = .err c s' at hc
        unfold SolanaM.bind at hc
        rw [hm_out] at hc
        cases hc
        rfl
    rw [← hst]
    exact hm s st (Or.inr ⟨code, hm_out⟩)
  | ok a s1 =>
    have hrest : (∃ b, f a s1 = .ok b s') ∨ ∃ code, f a s1 = .err code s' := by
      rcases hout with ⟨b, hb⟩ | ⟨c, hc⟩
      · refine Or.inl ⟨b, ?_⟩
        change SolanaM.bind m f s = .ok b s' at hb
        unfold SolanaM.bind at hb
        rwa [hm_out] at hb
      · refine Or.inr ⟨c, ?_⟩
        change SolanaM.bind m f s = .err c s' at hc
        unfold SolanaM.bind at hc
        rwa [hm_out] at hc
    exact memEqOutside_trans (hf a s1 s' hrest) (hm s s1 (Or.inl ⟨a, hm_out⟩))

theorem of_pure_errPure {α : Type} {R : UInt64 → Prop} {m : SolanaM α}
    (hp : PureM m) (he : ErrPure m) : Frame R m := by
  intro s s' hout
  rcases hout with ⟨a, h⟩ | ⟨c, h⟩
  · rw [hp s a s' h]
    exact memEqOutside_refl _ _
  · rw [he s c s' h]
    exact memEqOutside_refl _ _

theorem of_writesWithin_errPure {α : Type} {R : UInt64 → Prop} {m : SolanaM α}
    (hw : WritesWithin R m) (he : ErrPure m) : Frame R m := by
  intro s s' hout
  rcases hout with ⟨a, h⟩ | ⟨c, h⟩
  · exact hw s a s' h
  · rw [he s c s' h]
    exact memEqOutside_refl _ _

theorem cond {α : Type} {R : UInt64 → Prop} (b : Bool) {t e : SolanaM α}
    (ht : Frame R t) (he : Frame R e) : Frame R (if b then t else e) := by
  cases b with
  | false => simpa using he
  | true => simpa using ht

theorem pure {α : Type} {R : UInt64 → Prop} (a : α) :
    Frame R (Pure.pure a : SolanaM α) :=
  of_pure_errPure (PureM.pure a) (ErrPure.pure a)

theorem fail {α : Type} {R : UInt64 → Prop} (code : UInt64) :
    Frame R (SolanaM.fail code : SolanaM α) :=
  of_pure_errPure (PureM.fail code) (ErrPure.fail code)

theorem require {R : UInt64 → Prop} (cond : Bool) (code : UInt64) :
    Frame R (SolanaM.require cond code) :=
  of_pure_errPure (PureM.require cond code) (ErrPure.require cond code)

end Frame

/-- A single 8-byte data write at an offset inside the 72-byte quota span. -/
private theorem frame_writeDataU64 (quota : AccountView) (off v : UInt64)
    (hoff : off.toNat + 8 ≤ 72)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    Frame (inSpan (AccountView.dataPtr quota) 72)
      (AccountView.writeDataU64 quota off v) := by
  have hptr : (quota + (ABI.accDataOffset + off)).toNat =
      (AccountView.dataPtr quota).toNat + off.toNat := by
    have hassoc : quota + (ABI.accDataOffset + off) =
        AccountView.dataPtr quota + off := by
      unfold AccountView.dataPtr
      rw [UInt64.add_assoc]
    rw [hassoc, u64_add_toNat_noWrap (by omega)]
  refine Frame.weaken (R1 := inSpan (quota + (ABI.accDataOffset + off)) 8) ?_ ?_
  · intro x hx
    unfold inSpan at hx ⊢
    rw [hptr] at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h72 : (72 : UInt64).toNat = 72 := rfl
    omega
  · exact Frame.of_writesWithin_errPure
      (WritesWithin.writeDataU64 quota off v (by rw [hptr]; omega))
      (ErrPure.of_neverErr (NeverErr.writeDataU64 quota off v))

/-- Copying the authority key into bytes 8..40 of the quota span. -/
private theorem frame_pubkeyCopy (quota authority : AccountView)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    Frame (inSpan (AccountView.dataPtr quota) 72)
      (pubkeyCopy (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset)
        (AccountView.keyPtr authority)) := by
  have hdst : (AccountView.dataPtr quota +
      Foundra.SpendQuota.authorityOffset).toNat =
      (AccountView.dataPtr quota).toNat + 8 := by
    have h8 : (Foundra.SpendQuota.authorityOffset).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
  refine Frame.weaken
    (R1 := inSpan (AccountView.dataPtr quota +
      Foundra.SpendQuota.authorityOffset) 32) ?_ ?_
  · intro x hx
    unfold inSpan at hx ⊢
    rw [hdst] at hx
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h72 : (72 : UInt64).toNat = 72 := rfl
    omega
  · exact Frame.of_writesWithin_errPure
      (WritesWithin.pubkeyCopy _ _ (by rw [hdst]; omega))
      (ErrPure.of_neverErr (NeverErr.pubkeyCopy _ _))

private theorem pureM_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    PureM (Foundra.SpendQuota.reserve budget perRequest reserved expected
      sequence amount) := by
  intro s a s' h
  unfold Foundra.SpendQuota.reserve at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  rfl

private theorem errPure_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    ErrPure (Foundra.SpendQuota.reserve budget perRequest reserved expected
      sequence amount) := by
  intro s code s' h
  unfold Foundra.SpendQuota.reserve at h
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  cases h

private theorem frame_initializeQuota (quota authority : AccountView)
    (budget perRequest : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    Frame (inSpan (AccountView.dataPtr quota) 72)
      (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine Frame.bind
    (Frame.of_pure_errPure (PureM.requireSigner quota _)
      (ErrPure.requireSigner quota _)) fun _ =>
    Frame.bind
      (Frame.of_pure_errPure (PureM.readDataU64 quota 0)
        (ErrPure.readDataU64 quota 0)) fun _ =>
    Frame.bind (Frame.require _ _) fun _ =>
    Frame.bind (Frame.require _ _) fun _ =>
    Frame.bind (frame_pubkeyCopy quota authority fits) fun _ =>
    Frame.bind (frame_writeDataU64 quota _ _ (by decide) fits) fun _ =>
    Frame.bind (frame_writeDataU64 quota _ _ (by decide) fits) fun _ =>
    Frame.bind (frame_writeDataU64 quota _ _ (by decide) fits) fun _ =>
    Frame.bind (frame_writeDataU64 quota _ _ (by decide) fits) fun _ =>
    frame_writeDataU64 quota _ _ (by decide) fits

private theorem frame_reserveQuota (quota authority : AccountView)
    (sequence amount : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    Frame (inSpan (AccountView.dataPtr quota) 72)
      (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine Frame.bind
    (Frame.of_pure_errPure (PureM.readDataU64 quota 0)
      (ErrPure.readDataU64 quota 0)) fun _ =>
    Frame.bind (Frame.require _ _) fun _ =>
    Frame.bind
      (Frame.of_pure_errPure (PureM.requireKeyEq _ _ _)
        (ErrPure.requireKeyEq _ _ _)) fun _ =>
    Frame.bind
      (Frame.of_pure_errPure (PureM.readDataU64 quota _)
        (ErrPure.readDataU64 quota _)) fun _ =>
    Frame.bind
      (Frame.of_pure_errPure (PureM.readDataU64 quota _)
        (ErrPure.readDataU64 quota _)) fun _ =>
    Frame.bind
      (Frame.of_pure_errPure (PureM.readDataU64 quota _)
        (ErrPure.readDataU64 quota _)) fun _ =>
    Frame.bind
      (Frame.of_pure_errPure (PureM.readDataU64 quota _)
        (ErrPure.readDataU64 quota _)) fun _ =>
    Frame.bind
      (Frame.of_pure_errPure (pureM_reserve _ _ _ _ _ _)
        (errPure_reserve _ _ _ _ _ _)) fun ⟨total, following⟩ =>
    Frame.bind (frame_writeDataU64 quota _ total (by decide) fits) fun _ =>
    frame_writeDataU64 quota _ following (by decide) fits

/-- The part of the entrypoint after `parse2`, with the quota account fixed. -/
private theorem frame_entrypoint_rest (quota authority : AccountView)
    (ix : ByteSlice) (programId : Ptr)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    Frame (inSpan (AccountView.dataPtr quota) 72) (do
      SolanaM.require (ix.len == 24) Err.invalidInstructionData
      AccountView.requireNonDup quota
      AccountView.requireNonDup authority
      AccountView.requireWritable quota
      AccountView.requireSigner authority
      requireKeyEq (AccountView.ownerPtr quota) programId Err.illegalOwner
      let size ← AccountView.dataLen quota
      SolanaM.require (size == Foundra.SpendQuota.quotaSize) Err.invalidAccountData
      let operation ← loadU64 ix.ptr 0
      let first ← loadU64 ix.ptr 8
      let second ← loadU64 ix.ptr 16
      if operation == 1 then
        Foundra.SpendQuota.initializeQuota quota authority first second
      else if operation == 2 then
        Foundra.SpendQuota.reserveQuota quota authority first second
      else SolanaM.fail Err.invalidInstructionData) := by
  refine Frame.bind (Frame.require _ _) fun _ =>
    Frame.bind
      (Frame.of_pure_errPure (PureM.requireNonDup quota _)
        (ErrPure.requireNonDup quota _)) fun _ =>
    Frame.bind
      (Frame.of_pure_errPure (PureM.requireNonDup authority _)
        (ErrPure.requireNonDup authority _)) fun _ =>
    Frame.bind
      (Frame.of_pure_errPure (PureM.requireWritable quota _)
        (ErrPure.requireWritable quota _)) fun _ =>
    Frame.bind
      (Frame.of_pure_errPure (PureM.requireSigner authority _)
        (ErrPure.requireSigner authority _)) fun _ =>
    Frame.bind
      (Frame.of_pure_errPure (PureM.requireKeyEq _ _ _)
        (ErrPure.requireKeyEq _ _ _)) fun _ =>
    Frame.bind
      (Frame.of_pure_errPure (PureM.dataLen quota)
        (ErrPure.dataLen quota)) fun _ =>
    Frame.bind (Frame.require _ _) fun _ =>
    Frame.bind
      (Frame.of_pure_errPure (PureM.loadU64 _ _)
        (ErrPure.of_neverErr (NeverErr.loadU64 _ _))) fun _ =>
    Frame.bind
      (Frame.of_pure_errPure (PureM.loadU64 _ _)
        (ErrPure.of_neverErr (NeverErr.loadU64 _ _))) fun _ =>
    Frame.bind
      (Frame.of_pure_errPure (PureM.loadU64 _ _)
        (ErrPure.of_neverErr (NeverErr.loadU64 _ _))) fun _ =>
    Frame.cond _ (frame_initializeQuota quota authority _ _ fits)
      (Frame.cond _ (frame_reserveQuota quota authority _ _ fits)
        (Frame.fail _))

/-- `parse2` always returns the first account as its first component. -/
private theorem parse2_fst (input : Ptr) (s s' : SvmState)
    (tuple : AccountView × AccountView × ByteSlice × Ptr)
    (h : Input.parse2 input s = .ok tuple s') :
    tuple.1 = Input.firstAccount input := by
  unfold Input.parse2 at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨n, s1, -, h⟩
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨-, s2, -, h⟩
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨acc1, s3, -, h⟩
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨after1, s4, -, h⟩
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨after, s5, -, h⟩
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨ixLen, s6, -, h⟩
  cases h
  rfl

/-- Peel a pure prefix step off an outcome, keeping its success equation. -/
private theorem peel_pure {α : Type} {m : SolanaM α} {f : α → SolanaM Unit}
    {s s' : SvmState} (hp : PureM m) (he : ErrPure m)
    (hout : (∃ a, (m >>= f) s = .ok a s') ∨ ∃ code, (m >>= f) s = .err code s') :
    s' = s ∨ ∃ a, m s = .ok a s ∧
      ((∃ b, f a s = .ok b s') ∨ ∃ code, f a s = .err code s') := by
  have hcases : (∃ a s1, m s = .ok a s1) ∨ ∃ code st, m s = .err code st := by
    cases m s with
    | ok a s1 => exact Or.inl ⟨a, s1, rfl⟩
    | err code st => exact Or.inr ⟨code, st, rfl⟩
  rcases hcases with ⟨a, s1, hm⟩ | ⟨code, st, hm⟩
  · have hs1 : s1 = s := hp s a s1 hm
    refine Or.inr ⟨a, by rw [hm, hs1], ?_⟩
    rcases hout with ⟨b, hb⟩ | ⟨c, hc⟩
    · refine Or.inl ⟨b, ?_⟩
      change SolanaM.bind m f s = .ok b s' at hb
      unfold SolanaM.bind at hb
      rw [hm, hs1] at hb
      exact hb
    · refine Or.inr ⟨c, ?_⟩
      change SolanaM.bind m f s = .err c s' at hc
      unfold SolanaM.bind at hc
      rw [hm, hs1] at hc
      exact hc
  · have hst : st = s' := by
      rcases hout with ⟨b, hb⟩ | ⟨c, hc⟩
      · change SolanaM.bind m f s = .ok b s' at hb
        unfold SolanaM.bind at hb
        rw [hm] at hb
        cases hb
      · change SolanaM.bind m f s = .err c s' at hc
        unfold SolanaM.bind at hc
        rw [hm] at hc
        cases hc
        rfl
    exact Or.inl (hst.symm.trans (he s code st hm))

private theorem frame_entrypoint (input : Ptr)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64) :
    Frame (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72)
      (Foundra.SpendQuota.entrypoint input) := by
  intro s s' hout
  unfold Foundra.SpendQuota.entrypoint at hout
  rcases peel_pure (PureM.numAccounts input) (ErrPure.numAccounts input) hout with
    rfl | ⟨count, -, hout⟩
  · exact memEqOutside_refl _ _
  dsimp only at hout
  rcases peel_pure (PureM.require _ _) (ErrPure.require _ _) hout with
    rfl | ⟨-, -, hout⟩
  · exact memEqOutside_refl _ _
  rcases peel_pure (PureM.parse2 input) (ErrPure.parse2 input) hout with
    rfl | ⟨tuple, hparse, hout⟩
  · exact memEqOutside_refl _ _
  have hquota := parse2_fst input s s tuple hparse
  obtain ⟨quota, authority, ix, programId⟩ := tuple
  change quota = Input.firstAccount input at hquota
  subst hquota
  dsimp only at hout
  exact frame_entrypoint_rest _ authority ix programId fits s s' hout

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hout : (∃ a, Foundra.SpendQuota.entrypoint input state = .ok a result) ∨
      ∃ code, Foundra.SpendQuota.entrypoint input state = .err code result := by
    have hcases : (∃ a s', Foundra.SpendQuota.entrypoint input state = .ok a s') ∨
        ∃ code s', Foundra.SpendQuota.entrypoint input state = .err code s' := by
      cases Foundra.SpendQuota.entrypoint input state with
      | ok a s' => exact Or.inl ⟨a, s', rfl⟩
      | err code s' => exact Or.inr ⟨code, s', rfl⟩
    unfold SolanaM.runEntry at accepted
    rcases hcases with ⟨a, s', h⟩ | ⟨code, s', h⟩
    · rw [h] at accepted
      cases accepted
      exact Or.inl ⟨a, h⟩
    · rw [h] at accepted
      cases accepted
      exact Or.inr ⟨_, h⟩
  have hframe := frame_entrypoint input fits state result hout
  apply hframe
  intro hin
  unfold inSpan at hin
  have h72 : (72 : UInt64).toNat = 72 := rfl
  omega
