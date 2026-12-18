import LeanBunker.Model.Trace

open LeanBunker.Model

/-- While a proposal is pending, the bunker is finalized and every approval bit is backed by a
    signature the oracle accepts for that slot's key over `(nonce, pendingHash)` at the current
    nonce. -/
private def Backed {T : Sorts} (o : Oracle T) (s : State T) : Prop :=
  (s.pending = true → s.finalized = true) ∧
  (s.pending = true → ∀ i : Slot, s.approvals i = true →
    ∃ σ : T.Sig, o.valid (s.keys i) s.nonce s.pendingHash σ = .ok true)

private theorem backed_step {T : Sorts} (o : Oracle T) (s s' : State T) (i : Instr T)
    (hs : Backed o s) (h : step o s i = .ok s') : Backed o s' := by
  cases i with
  | addKey c sg idx raw =>
    obtain ⟨-, -, hfin, -, -, -, -, -, rfl⟩ := step_addKey_ok h
    constructor <;> intro hp
    · have h2 := hs.1 hp
      rw [hfin] at h2
      cases h2
    · have h2 := hs.1 hp
      rw [hfin] at h2
      cases h2
  | finalize c sg =>
    obtain ⟨-, -, -, -, -, rfl⟩ := step_finalize_ok h
    exact ⟨fun _ => rfl, hs.2⟩
  | propose hash idx σ =>
    obtain ⟨hfin, hi, -, -, hval, hcase⟩ := step_propose_ok h
    rcases hcase with ⟨hp, hh, -, rfl⟩ | ⟨-, rfl⟩
    · refine ⟨fun _ => hfin, fun _ i hai => ?_⟩
      by_cases hie : i = ⟨idx, hi⟩
      · subst hie
        exact ⟨σ, by rw [hh]; exact hval⟩
      · have hai' : s.approvals i = true := by simpa [setBit, hie] using hai
        exact hs.2 hp i hai'
    · refine ⟨fun _ => hfin, fun _ i hai => ?_⟩
      have hie : i = ⟨idx, hi⟩ := by simpa [onlyBit] using hai
      subst hie
      exact ⟨σ, hval⟩
  | approve idx σ =>
    obtain ⟨hfin, hp, hi, -, -, -, hval, rfl⟩ := step_approve_ok h
    refine ⟨fun _ => hfin, fun _ i hai => ?_⟩
    by_cases hie : i = ⟨idx, hi⟩
    · subst hie
      exact ⟨σ, hval⟩
    · have hai' : s.approvals i = true := by simpa [setBit, hie] using hai
      exact hs.2 hp i hai'
  | execute b c =>
    obtain ⟨-, -, -, -, -, hra⟩ := step_execute_ok h
    obtain ⟨-, -, -, rfl⟩ := runAction_ok hra
    constructor <;> intro hp <;> cases hp
  | executeWithSigs es b c =>
    obtain ⟨-, -, -, -, -, hra⟩ := step_executeWithSigs_ok h
    obtain ⟨-, -, -, rfl⟩ := runAction_ok hra
    constructor <;> intro hp <;> cases hp

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  obtain ⟨-, hp, hh, q, hnd, hq, hall⟩ := I1_execute_needs_quorum o s s' action ctx h
  obtain ⟨a, t, n, zk, zh, s0, tr, hi, rfl⟩ := hr
  have hb : Backed o (runs o s0 tr) :=
    runs_preserves (Backed o) o (fun s s' i hs h => backed_step o s s' i hs h) tr s0 (by
      unfold init at hi
      split at hi
      · cases hi
        unfold Backed
        exact ⟨(fun hp => by cases hp), (fun hp => by cases hp)⟩
      · cases hi)
  refine ⟨q, hnd, hq, fun i hiq => ?_⟩
  obtain ⟨ha, hpr, hk⟩ := hall i hiq
  obtain ⟨σ, hσ⟩ := hb.2 hp i ha
  exact ⟨hpr, hk, σ, by rw [hh]; exact hσ⟩
