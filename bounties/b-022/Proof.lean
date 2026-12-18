import Geppetto

private theorem toNat_add_lt {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

private theorem rd_disj {s : LeanSVM.SvmState} {a b v : UInt64}
    (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 8 < 2 ^ 64)
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (s.writeU64 a v).readU64 b = s.readU64 b := by
  have hc8 : (8 : UInt64).toNat = 8 := rfl
  have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
  apply LeanSVM.SvmState.readU64_writeU64_disjoint
  · rcases h with h | h
    · left
      apply UInt64.le_iff_toNat_le.mpr
      rw [toNat_add_lt (by omega)]
      omega
    · right
      apply UInt64.le_iff_toNat_le.mpr
      rw [toNat_add_lt (by omega)]
      omega
  · apply UInt64.le_iff_toNat_le.mpr
    omega
  · apply UInt64.le_iff_toNat_le.mpr
    omega

private theorem mem_out {s : LeanSVM.SvmState} {a x v : UInt64}
    (ha : a.toNat + 8 < 2 ^ 64)
    (h : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) :
    (s.writeU64 a v).mem x = s.mem x := by
  have hc8 : (8 : UInt64).toNat = 8 := rfl
  have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
  apply LeanSVM.SvmState.mem_writeU64_outside
  · apply UInt64.le_iff_toNat_le.mpr
    omega
  · rcases h with h | h
    · left
      exact UInt64.lt_iff_toNat_lt.mpr h
    · right
      apply UInt64.le_iff_toNat_le.mpr
      rw [toNat_add_lt (by omega)]
      omega

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  -- Numeric bounds in Nat.
  have hc8 : (8 : UInt64).toNat = 8 := rfl
  have hc16 : (16 : UInt64).toNat = 16 := rfl
  have hc24 : (24 : UInt64).toNat = 24 := rfl
  have ho40 : (ABI.accOwnerOffset).toNat = 40 := rfl
  have hl72 : (ABI.accLamportsOffset).toNat = 72 := rfl
  have hd80 : (ABI.accDataLenOffset).toNat = 80 := rfl
  have hdata88 : (ABI.accDataOffset).toNat = 88 := rfl
  have hT : target.toNat ≤ 2 ^ 64 - 256 := by
    have h1 := UInt64.le_iff_toNat_le.mp htgt
    have hmax : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hRL : (recipient + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 := by
    have h1 := UInt64.le_iff_toNat_le.mp hrec
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have t40 : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := by
    rw [toNat_add_lt (by omega)]; omega
  have t48 : ((target + ABI.accOwnerOffset) + 8).toNat = target.toNat + 48 := by
    rw [toNat_add_lt (by omega)]; omega
  have t56 : ((target + ABI.accOwnerOffset) + 16).toNat = target.toNat + 56 := by
    rw [toNat_add_lt (by omega)]; omega
  have t64 : ((target + ABI.accOwnerOffset) + 24).toNat = target.toNat + 64 := by
    rw [toNat_add_lt (by omega)]; omega
  have t72 : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := by
    rw [toNat_add_lt (by omega)]; omega
  have t80 : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 := by
    rw [toNat_add_lt (by omega)]; omega
  have t88 : (target + ABI.accDataOffset).toNat = target.toNat + 88 := by
    rw [toNat_add_lt (by omega)]; omega
  have hdisjNat : (recipient + ABI.accLamportsOffset).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + ABI.accLamportsOffset).toNat := by
    rcases hdisj with hd | hd
    · left
      have h1 := UInt64.le_iff_toNat_le.mp hd
      rw [toNat_add_lt (by omega)] at h1
      omega
    · right
      have h1 := UInt64.le_iff_toNat_le.mp hd
      rw [toNat_add_lt (by omega)] at h1
      omega
  -- Bounds for every written word.
  have b40 : (target + ABI.accOwnerOffset).toNat + 8 < 2 ^ 64 := by omega
  have b48 : ((target + ABI.accOwnerOffset) + 8).toNat + 8 < 2 ^ 64 := by omega
  have b56 : ((target + ABI.accOwnerOffset) + 16).toNat + 8 < 2 ^ 64 := by omega
  have b64 : ((target + ABI.accOwnerOffset) + 24).toNat + 8 < 2 ^ 64 := by omega
  have b72 : (target + ABI.accLamportsOffset).toNat + 8 < 2 ^ 64 := by omega
  have b80 : (target + ABI.accDataLenOffset).toNat + 8 < 2 ^ 64 := by omega
  have b88 : (target + ABI.accDataOffset).toNat + 8 < 2 ^ 64 := by omega
  have br72 : (recipient + ABI.accLamportsOffset).toNat + 8 < 2 ^ 64 := by omega
  -- Disjointness of every written word from each read word (except itself).
  have d40_72 : (target + ABI.accOwnerOffset).toNat + 8 ≤
      (target + ABI.accLamportsOffset).toNat ∨
      (target + ABI.accLamportsOffset).toNat + 8 ≤ (target + ABI.accOwnerOffset).toNat := by omega
  have d48_72 : ((target + ABI.accOwnerOffset) + 8).toNat + 8 ≤
      (target + ABI.accLamportsOffset).toNat ∨
      (target + ABI.accLamportsOffset).toNat + 8 ≤ ((target + ABI.accOwnerOffset) + 8).toNat := by omega
  have d56_72 : ((target + ABI.accOwnerOffset) + 16).toNat + 8 ≤
      (target + ABI.accLamportsOffset).toNat ∨
      (target + ABI.accLamportsOffset).toNat + 8 ≤ ((target + ABI.accOwnerOffset) + 16).toNat := by omega
  have d64_72 : ((target + ABI.accOwnerOffset) + 24).toNat + 8 ≤
      (target + ABI.accLamportsOffset).toNat ∨
      (target + ABI.accLamportsOffset).toNat + 8 ≤ ((target + ABI.accOwnerOffset) + 24).toNat := by omega
  have d80_72 : (target + ABI.accDataLenOffset).toNat + 8 ≤
      (target + ABI.accLamportsOffset).toNat ∨
      (target + ABI.accLamportsOffset).toNat + 8 ≤ (target + ABI.accDataLenOffset).toNat := by omega
  have d88_72 : (target + ABI.accDataOffset).toNat + 8 ≤
      (target + ABI.accLamportsOffset).toNat ∨
      (target + ABI.accLamportsOffset).toNat + 8 ≤ (target + ABI.accDataOffset).toNat := by omega
  have dr72_72 : (recipient + ABI.accLamportsOffset).toNat + 8 ≤
      (target + ABI.accLamportsOffset).toNat ∨
      (target + ABI.accLamportsOffset).toNat + 8 ≤ (recipient + ABI.accLamportsOffset).toNat := by omega
  have d40_r72 : (target + ABI.accOwnerOffset).toNat + 8 ≤
      (recipient + ABI.accLamportsOffset).toNat ∨
      (recipient + ABI.accLamportsOffset).toNat + 8 ≤ (target + ABI.accOwnerOffset).toNat := by omega
  have d48_r72 : ((target + ABI.accOwnerOffset) + 8).toNat + 8 ≤
      (recipient + ABI.accLamportsOffset).toNat ∨
      (recipient + ABI.accLamportsOffset).toNat + 8 ≤ ((target + ABI.accOwnerOffset) + 8).toNat := by omega
  have d56_r72 : ((target + ABI.accOwnerOffset) + 16).toNat + 8 ≤
      (recipient + ABI.accLamportsOffset).toNat ∨
      (recipient + ABI.accLamportsOffset).toNat + 8 ≤ ((target + ABI.accOwnerOffset) + 16).toNat := by omega
  have d64_r72 : ((target + ABI.accOwnerOffset) + 24).toNat + 8 ≤
      (recipient + ABI.accLamportsOffset).toNat ∨
      (recipient + ABI.accLamportsOffset).toNat + 8 ≤ ((target + ABI.accOwnerOffset) + 24).toNat := by omega
  have d80_r72 : (target + ABI.accDataLenOffset).toNat + 8 ≤
      (recipient + ABI.accLamportsOffset).toNat ∨
      (recipient + ABI.accLamportsOffset).toNat + 8 ≤ (target + ABI.accDataLenOffset).toNat := by omega
  have d88_r72 : (target + ABI.accDataOffset).toNat + 8 ≤
      (recipient + ABI.accLamportsOffset).toNat ∨
      (recipient + ABI.accLamportsOffset).toNat + 8 ≤ (target + ABI.accDataOffset).toNat := by omega
  have d40_80 : (target + ABI.accOwnerOffset).toNat + 8 ≤
      (target + ABI.accDataLenOffset).toNat ∨
      (target + ABI.accDataLenOffset).toNat + 8 ≤ (target + ABI.accOwnerOffset).toNat := by omega
  have d48_80 : ((target + ABI.accOwnerOffset) + 8).toNat + 8 ≤
      (target + ABI.accDataLenOffset).toNat ∨
      (target + ABI.accDataLenOffset).toNat + 8 ≤ ((target + ABI.accOwnerOffset) + 8).toNat := by omega
  have d56_80 : ((target + ABI.accOwnerOffset) + 16).toNat + 8 ≤
      (target + ABI.accDataLenOffset).toNat ∨
      (target + ABI.accDataLenOffset).toNat + 8 ≤ ((target + ABI.accOwnerOffset) + 16).toNat := by omega
  have d64_80 : ((target + ABI.accOwnerOffset) + 24).toNat + 8 ≤
      (target + ABI.accDataLenOffset).toNat ∨
      (target + ABI.accDataLenOffset).toNat + 8 ≤ ((target + ABI.accOwnerOffset) + 24).toNat := by omega
  -- The final five stores (data_len, then the four owner words) over any base state.
  have fin72 : ∀ u : SvmState,
      (((((u.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
          (target + ABI.accOwnerOffset) 0).writeU64
          ((target + ABI.accOwnerOffset) + 8) 0).writeU64
          ((target + ABI.accOwnerOffset) + 16) 0).writeU64
          ((target + ABI.accOwnerOffset) + 24) 0).readU64
        (target + ABI.accLamportsOffset) = u.readU64 (target + ABI.accLamportsOffset) := by
    intro u
    simp only [rd_disj, b40, b48, b56, b64, b72, b80,
      d40_72, d48_72, d56_72, d64_72, d80_72]
  have finr72 : ∀ u : SvmState,
      (((((u.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
          (target + ABI.accOwnerOffset) 0).writeU64
          ((target + ABI.accOwnerOffset) + 8) 0).writeU64
          ((target + ABI.accOwnerOffset) + 16) 0).writeU64
          ((target + ABI.accOwnerOffset) + 24) 0).readU64
        (recipient + ABI.accLamportsOffset) = u.readU64 (recipient + ABI.accLamportsOffset) := by
    intro u
    simp only [rd_disj, b40, b48, b56, b64, b80, br72,
      d40_r72, d48_r72, d56_r72, d64_r72, d80_r72]
  have fin80 : ∀ u : SvmState,
      (((((u.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
          (target + ABI.accOwnerOffset) 0).writeU64
          ((target + ABI.accOwnerOffset) + 8) 0).writeU64
          ((target + ABI.accOwnerOffset) + 16) 0).writeU64
          ((target + ABI.accOwnerOffset) + 24) 0).readU64
        (target + ABI.accDataLenOffset) = 0 := by
    intro u
    simp only [rd_disj, LeanSVM.SvmState.readU64_writeU64_same,
      b40, b48, b56, b64, b80, d40_80, d48_80, d56_80, d64_80]
  have finmem : ∀ (u : SvmState) (k : UInt64), k < 32 →
      (((((u.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
          (target + ABI.accOwnerOffset) 0).writeU64
          ((target + ABI.accOwnerOffset) + 8) 0).writeU64
          ((target + ABI.accOwnerOffset) + 16) 0).writeU64
          ((target + ABI.accOwnerOffset) + 24) 0).mem
        (target + ABI.accOwnerOffset + k) = 0 := by
    intro u k hk
    have hc32 : (32 : UInt64).toNat = 32 := rfl
    have hkNat : k.toNat < 32 := by
      have h1 := UInt64.lt_iff_toNat_lt.mp hk
      omega
    have hx : (target + ABI.accOwnerOffset + k).toNat =
        target.toNat + 40 + k.toNat := by
      rw [toNat_add_lt (by omega)]; omega
    by_cases hk8 : k.toNat < 8
    · have o48 : (target + ABI.accOwnerOffset + k).toNat <
          ((target + ABI.accOwnerOffset) + 8).toNat ∨
          ((target + ABI.accOwnerOffset) + 8).toNat + 8 ≤
          (target + ABI.accOwnerOffset + k).toNat := by omega
      have o56 : (target + ABI.accOwnerOffset + k).toNat <
          ((target + ABI.accOwnerOffset) + 16).toNat ∨
          ((target + ABI.accOwnerOffset) + 16).toNat + 8 ≤
          (target + ABI.accOwnerOffset + k).toNat := by omega
      have o64 : (target + ABI.accOwnerOffset + k).toNat <
          ((target + ABI.accOwnerOffset) + 24).toNat ∨
          ((target + ABI.accOwnerOffset) + 24).toNat + 8 ≤
          (target + ABI.accOwnerOffset + k).toNat := by omega
      simp only [mem_out, b48, b56, b64, o48, o56, o64]
      exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
    · by_cases hk16 : k.toNat < 16
      · have o56 : (target + ABI.accOwnerOffset + k).toNat <
            ((target + ABI.accOwnerOffset) + 16).toNat ∨
            ((target + ABI.accOwnerOffset) + 16).toNat + 8 ≤
            (target + ABI.accOwnerOffset + k).toNat := by omega
        have o64 : (target + ABI.accOwnerOffset + k).toNat <
            ((target + ABI.accOwnerOffset) + 24).toNat ∨
            ((target + ABI.accOwnerOffset) + 24).toNat + 8 ≤
            (target + ABI.accOwnerOffset + k).toNat := by omega
        simp only [mem_out, b56, b64, o56, o64]
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
      · by_cases hk24 : k.toNat < 24
        · have o64 : (target + ABI.accOwnerOffset + k).toNat <
              ((target + ABI.accOwnerOffset) + 24).toNat ∨
              ((target + ABI.accOwnerOffset) + 24).toNat + 8 ≤
              (target + ABI.accOwnerOffset + k).toNat := by omega
          simp only [mem_out, b64, o64]
          exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
        · exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
  -- Peel the guards exactly as in `close_requires_writable_and_no_overflow`.
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target
      Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, _⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient
        Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, _⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target)
          (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h
            rcases (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd with
              ⟨_, rfl, _, rfl⟩
            dsimp only at h
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.AccountView.dataPtr LeanSVM.AccountView.ownerPtr
              LeanSVM.rawLoadU64 LeanSVM.rawStoreU64 at h
            dsimp only [bind, SolanaM.bind, SolanaM.pure, Pure.pure] at h
            by_cases hdlen : 8 ≤ ((sadd.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                (recipient + ABI.accLamportsOffset)
                (sadd.readU64 (recipient + ABI.accLamportsOffset) +
                  sadd.readU64 (target + ABI.accLamportsOffset))).readU64
                (target + ABI.accDataLenOffset) <;>
              simp only [hdlen, ↓reduceIte] at h <;>
              dsimp only [bind, SolanaM.bind, SolanaM.pure, Pure.pure] at h <;>
              cases h <;>
              refine ⟨?_, ?_, ?_, ?_⟩
            · rw [fin72]
              simp only [rd_disj, LeanSVM.SvmState.readU64_writeU64_same,
                b72, b88, br72, d88_72, dr72_72]
            · rw [finr72]
              simp only [rd_disj, LeanSVM.SvmState.readU64_writeU64_same,
                b88, br72, d88_r72]
            · exact fin80 _
            · intro k hk
              exact finmem _ k hk
            · rw [fin72]
              simp only [rd_disj, LeanSVM.SvmState.readU64_writeU64_same,
                b72, br72, dr72_72]
            · rw [finr72]
              simp only [LeanSVM.SvmState.readU64_writeU64_same]
            · exact fin80 _
            · intro k hk
              exact finmem _ k hk
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
