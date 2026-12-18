import TokenSwap

open TokenSwap

private theorem mul_le_mul_sq {a b a' b' t t' : Nat}
    (ha : a * t' ≤ a' * t) (hb : b * t' ≤ b' * t) :
    a * b * t' ^ 2 ≤ a' * b' * t ^ 2 := by
  have h := Nat.mul_le_mul ha hb
  have e1 : a * b * t' ^ 2 = (a * t') * (b * t') := by rw [Nat.pow_two]; ac_rfl
  have e2 : a' * b' * t ^ 2 = (a' * t) * (b' * t) := by rw [Nat.pow_two]; ac_rfl
  rw [e1, e2]; exact h

private theorem deposit_aux {A B T useA useB L : Nat} (hA : 0 < A) (hB : 0 < B)
    (hL1 : L ≤ useA * T / A) (hL2 : L ≤ useB * T / B) :
    A * B * (T + L) ^ 2 ≤ (A + useA) * (B + useB) * T ^ 2 := by
  apply mul_le_mul_sq
  · have h1 : L * A ≤ useA * T := (Nat.le_div_iff_mul_le hA).1 hL1
    have e1 : A * (T + L) = A * T + L * A := by rw [Nat.mul_add]; ac_rfl
    have e2 : (A + useA) * T = A * T + useA * T := Nat.add_mul A useA T
    omega
  · have h1 : L * B ≤ useB * T := (Nat.le_div_iff_mul_le hB).1 hL2
    have e1 : B * (T + L) = B * T + L * B := by rw [Nat.mul_add]; ac_rfl
    have e2 : (B + useB) * T = B * T + useB * T := Nat.add_mul B useB T
    omega

private theorem withdraw_aux {A B T amount outA outB : Nat}
    (hA : outA * T ≤ amount * A) (hB : outB * T ≤ amount * B) :
    A * B * (T - amount) ^ 2 ≤ (A - outA) * (B - outB) * T ^ 2 := by
  apply mul_le_mul_sq
  · have e1 : A * (T - amount) = A * T - amount * A := by
      rw [Nat.mul_sub, Nat.mul_comm A amount]
    have e2 : (A - outA) * T = A * T - outA * T := Nat.sub_mul A outA T
    omega
  · have e1 : B * (T - amount) = B * T - amount * B := by
      rw [Nat.mul_sub, Nat.mul_comm B amount]
    have e2 : (B - outB) * T = B * T - outB * T := Nat.sub_mul B outB T
    omega

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | deposit w w' amountA amountB minimumLpOut h =>
    have oA := hp.owedA_le; have oB := hp.owedB_le
    have eA := hp.effectiveA_pos; have eB := hp.effectiveB_pos
    simp only [Pool.effectiveA, Pool.effectiveB] at *
    unfold depositLiquidity depositAndMint at h
    ok_facts h
    all_goals try subst pool'
    all_goals dsimp only
    all_goals
      generalize hAdef : pool.vaultA - pool.owedA = A
      generalize hBdef : pool.vaultB - pool.owedB = B
      generalize hTdef : pool.lpSupply + MINIMUM_LIQUIDITY = T
    · generalize huseB : amountA * B / A = useB
      generalize hL : min (amountA * T / A) (useB * T / B) = L
      have hT' : pool.lpSupply + L + MINIMUM_LIQUIDITY = T + L := by omega
      have hA' : pool.vaultA + amountA - pool.owedA = A + amountA := by omega
      have hB' : pool.vaultB + useB - pool.owedB = B + useB := by omega
      rw [hT', hA', hB']
      have hL1 : L ≤ amountA * T / A := by rw [← hL]; exact Nat.min_le_left _ _
      have hL2 : L ≤ useB * T / B := by rw [← hL]; exact Nat.min_le_right _ _
      exact deposit_aux (by omega) (by omega) hL1 hL2
    · generalize huseA : amountB * A / B = useA
      generalize hL : min (useA * T / A) (amountB * T / B) = L
      have hT' : pool.lpSupply + L + MINIMUM_LIQUIDITY = T + L := by omega
      have hA' : pool.vaultA + useA - pool.owedA = A + useA := by omega
      have hB' : pool.vaultB + amountB - pool.owedB = B + amountB := by omega
      rw [hT', hA', hB']
      have hL1 : L ≤ useA * T / A := by rw [← hL]; exact Nat.min_le_left _ _
      have hL2 : L ≤ amountB * T / B := by rw [← hL]; exact Nat.min_le_right _ _
      exact deposit_aux (by omega) (by omega) hL1 hL2
  | withdraw w w' amount minimumAOut minimumBOut h =>
    have oA := hp.owedA_le; have oB := hp.owedB_le
    have eA := hp.effectiveA_pos; have eB := hp.effectiveB_pos
    simp only [Pool.effectiveA, Pool.effectiveB] at *
    unfold withdrawLiquidity at h
    ok_facts h
    try subst pool'
    dsimp only
    generalize hAdef : pool.vaultA - pool.owedA = A
    generalize hBdef : pool.vaultB - pool.owedB = B
    generalize hTdef : pool.lpSupply + MINIMUM_LIQUIDITY = T
    generalize houtA : amount * A / T = outA
    generalize houtB : amount * B / T = outB
    have hT' : pool.lpSupply - amount + MINIMUM_LIQUIDITY = T - amount := by omega
    have hA' : pool.vaultA - outA - pool.owedA = A - outA := by omega
    have hB' : pool.vaultB - outB - pool.owedB = B - outB := by omega
    rw [hT', hA', hB']
    have h1 : outA * T ≤ amount * A := by rw [← houtA]; exact Nat.div_mul_le_self _ _
    have h2 : outB * T ≤ amount * B := by rw [← houtB]; exact Nat.div_mul_le_self _ _
    exact withdraw_aux h1 h2
  | swap w w' inputIsA input minimumOutput h =>
    simp only [Pool.effectiveA, Pool.effectiveB] at *
    unfold swapTokens feeSplit swapOutput at h
    ok_facts h
    all_goals try subst pool'
    all_goals dsimp only
    all_goals exact Nat.mul_le_mul (by assumption) (Nat.le_refl _)
  | claim w w' h =>
    have oA := hp.owedA_le; have oB := hp.owedB_le
    simp only [Pool.effectiveA, Pool.effectiveB] at *
    unfold claimAdminFees at h
    simp only [debit, credit] at h
    repeat' (first | (split at h) | (split at *))
    all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
    all_goals
      obtain ⟨rfl, -⟩ := h
      dsimp only
      apply Nat.mul_le_mul _ (Nat.le_refl _)
      apply Nat.mul_le_mul <;> omega
