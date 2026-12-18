import Postbasis.Policy

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  have amount_le : ∀ (t : State) (a : Action) (f : Facts),
      check t a f = 0 → a.op = 1 → a.amount.toNat ≤ t.balance.toNat := by
    intro t a f hc hop
    have hop6 : a.op ≠ 6 := by rw [hop]; decide
    have hca : checkAuthorized t a f = 0 := by
      simp only [check, hop6, beq_iff_eq, ↓reduceIte] at hc
      split at hc
      · simp at hc
      · split at hc
        · simp at hc
        · split at hc
          · simp at hc
          · exact hc
    simp only [checkAuthorized, hop, beq_self_eq_true, ↓reduceIte] at hca
    split at hca
    · simp at hca
    · split at hca
      · simp at hca
      · split at hca
        · simp at hca
        · split at hca
          · simp at hca
          · split at hca
            · simp at hca
            · split at hca
              · simp at hca
              · split at hca
                · simp at hca
                · split at hca
                  · simp at hca
                  · split at hca
                    · simp at hca
                    · rename_i hamt
                      have hle : ¬ t.balance < a.amount := by
                        intro hlt
                        apply hamt
                        simp [hlt]
                      have hnot := mt UInt64.lt_iff_toNat_lt.mpr hle
                      omega
  have pending_only : ∀ (t : State) (a : Action) (f : Facts),
      t.pending = 1 → check t a f = 0 → a.op = 4 ∨ a.op = 6 := by
    intro t a f hp hc
    by_cases hop6 : a.op = 6
    · exact Or.inr hop6
    · left
      have hca : checkAuthorized t a f = 0 := by
        simp only [check, hop6, beq_iff_eq, ↓reduceIte] at hc
        split at hc
        · simp at hc
        · split at hc
          · simp at hc
          · split at hc
            · simp at hc
            · exact hc
      by_cases hop4 : a.op = 4
      · exact hop4
      have hcond : (t.pending == 1 && a.op != 4) = true := by
        simp [hp, hop4]
      simp only [checkAuthorized, hcond, ↓reduceIte] at hca
      split at hca
      · simp at hca
      · split at hca
        · simp at hca
        · split at hca
          · simp at hca
          · split at hca
            · simp at hca
            · split at hca
              · simp at hca
              · simp at hca
  have step_bal : ∀ (t : State) (a : Action) (f : Facts),
      (step t a f).state.balance.toNat +
        (if (step t a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0)
      = t.balance.toNat := by
    intro t a f
    by_cases hc : check t a f = 0
    · have hcode : (step t a f).code = 0 := by simp [step, hc, commit]
      by_cases hop : a.op = 1
      · have hbal : (step t a f).state.balance = t.balance - a.amount := by
          simp [step, hc, commit, hop]
        rw [ite_eq_left ⟨hcode, hop⟩, hbal, UInt64.toNat_sub]
        have hle := amount_le t a f hc hop
        have hb := t.balance.toNat_lt
        have ha := a.amount.toNat_lt
        omega
      · have hbal : (step t a f).state.balance = t.balance := by
          simp [step, hc, commit, hop]
        rw [ite_eq_right (fun h => hop h.2), hbal]
        simp
    · have hstate : (step t a f).state = t := by simp [step, hc]
      have hcode : (step t a f).code ≠ 0 := by simp [step, hc]
      rw [ite_eq_right (fun h => hcode h.1), hstate]
      simp
  have fold_bal : ∀ (tr : List (Action × Facts)) (s : State) (acc : Nat),
      let r := tr.foldl (fun (acc : State × Nat) af =>
        let res := step acc.1 af.1 af.2
        (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, acc)
      r.1.balance.toNat + r.2 = s.balance.toNat + acc := by
    intro tr
    induction tr with
    | nil =>
      intro s acc
      simp
    | cons af tr ih =>
      intro s acc
      have h := ih (step s af.1 af.2).state
        (acc + (if (step s af.1 af.2).code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))
      have hb := step_bal s af.1 af.2
      simp only [List.foldl_cons] at *
      omega
  refine ⟨?_, ?_⟩
  · have h := fold_bal tr s 0
    simpa using h
  · intro t a f hp hcode
    apply pending_only t a f hp
    by_cases hc : check t a f = 0
    · exact hc
    · exfalso
      have : (step t a f).code ≠ 0 := by simp [step, hc]
      exact this hcode

