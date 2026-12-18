import LeanMultisig.Model.StateMachine

open LeanMultisig.Model

private theorem spendingLimitUse_step_spec
    (sl sl' : SpendingLimit) (useAmount now : Nat)
    (h : spendingLimitUse sl useAmount now = .ok sl') :
    sl.lastReset ≤ sl'.lastReset ∧
    (sl'.lastReset = sl.lastReset →
      useAmount ≤ sl.remainingAmount ∧
      sl'.remainingAmount + useAmount = sl.remainingAmount) := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset :
      (sl.periodSeconds > 0 && now > sl.lastReset &&
        now - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧
        now - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    by_cases hgt : useAmount > sl.amount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      have hper : 0 < (now - sl.lastReset) / sl.periodSeconds :=
        Nat.div_pos (by omega) hc.1
      have hprod : 0 < (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds :=
        Nat.mul_pos hper hc.1
      constructor
      · dsimp only
        omega
      · intro hsame
        dsimp only at hsame
        omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : useAmount > sl.remainingAmount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      constructor
      · exact Nat.le_refl _
      · intro _
        dsimp only
        omega

private theorem spendingLimitUse_fold_lastReset_mono :
    ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl.lastReset ≤ sl'.lastReset := by
  intro uses
  induction uses with
  | nil =>
      intro sl sl' h
      simp only [List.foldlM_nil] at h
      cases h
      exact Nat.le_refl _
  | cons u uses ih =>
      intro sl sl' h
      rw [List.foldlM_cons] at h
      cases hstep : spendingLimitUse sl u.1 u.2 with
      | error e =>
          rw [hstep] at h
          cases h
      | ok sl₁ =>
          rw [hstep] at h
          dsimp only [bind, Except.bind] at h
          have h₁ := (spendingLimitUse_step_spec sl sl₁ u.1 u.2 hstep).1
          have h₂ := ih sl₁ sl' h
          omega

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  have key : ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl'.lastReset = sl.lastReset →
      (uses.map Prod.fst).sum + sl'.remainingAmount = sl.remainingAmount := by
    intro uses
    induction uses with
    | nil =>
        intro sl sl' h _
        simp only [List.foldlM_nil] at h
        cases h
        simp
    | cons u uses ih =>
        intro sl sl' h hsame
        rw [List.foldlM_cons] at h
        cases hstep : spendingLimitUse sl u.1 u.2 with
        | error e =>
            rw [hstep] at h
            cases h
        | ok sl₁ =>
            rw [hstep] at h
            dsimp only [bind, Except.bind] at h
            have hstep_spec := spendingLimitUse_step_spec sl sl₁ u.1 u.2 hstep
            have hmono := spendingLimitUse_fold_lastReset_mono uses sl₁ sl' h
            have h₁same : sl₁.lastReset = sl.lastReset := by omega
            have huse := (hstep_spec.2 h₁same).2
            have htail := ih sl₁ sl' h (by omega)
            simp only [List.map_cons, List.sum_cons]
            omega
  have htotal := key uses sl sl' h hsame
  omega
