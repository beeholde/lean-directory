import AmmMath.TickMath

namespace B036Aux

open AmmMath.TickMath

/-- One factor step, same as `mulShift`. -/
def stepF (r c : Nat) : Nat := r * c / Q64

/-- Ratio contribution of the low 10 bits (seed plus bits 1..9), unrolled. -/
def fastU (a : Nat) : Nat :=
  let r := if a.testBit 0 then BIT0_FACTOR else Q64
  let r := if a.testBit 1 then stepF r 0xfff97272373d4000 else r
  let r := if a.testBit 2 then stepF r 0xfff2e50f5f657000 else r
  let r := if a.testBit 3 then stepF r 0xffe5caca7e10f000 else r
  let r := if a.testBit 4 then stepF r 0xffcb9843d60f7000 else r
  let r := if a.testBit 5 then stepF r 0xff973b41fa98e800 else r
  let r := if a.testBit 6 then stepF r 0xff2ea16466c9b000 else r
  let r := if a.testBit 7 then stepF r 0xfe5dee046a9a3800 else r
  let r := if a.testBit 8 then stepF r 0xfcbe86c7900bb000 else r
  let r := if a.testBit 9 then stepF r 0xf987a7253ac65800 else r
  r

/-- High factor steps (bits 10..18, indexed here by `h = a / 1024`), unrolled. -/
def fastH (h r : Nat) : Nat :=
  let r := if h.testBit 0 then stepF r 0xf3392b0822bb6000 else r
  let r := if h.testBit 1 then stepF r 0xe7159475a2caf000 else r
  let r := if h.testBit 2 then stepF r 0xd097f3bdfd2f2000 else r
  let r := if h.testBit 3 then stepF r 0xa9f746462d9f8000 else r
  let r := if h.testBit 4 then stepF r 0x70d869a156f31c00 else r
  let r := if h.testBit 5 then stepF r 0x31be135f97ed3200 else r
  let r := if h.testBit 6 then stepF r 0x9aa508b5b85a500 else r
  let r := if h.testBit 7 then stepF r 0x5d6af8dedc582c else r
  let r := if h.testBit 8 then stepF r 0x2216e584f5fa else r
  r

def lowFactors : List (Nat × Nat) :=
  [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
   (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
   (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800)]

def highFactors : List (Nat × Nat) :=
  [(10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000),
   (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200),
   (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]

theorem factors_le_Q : ∀ p ∈ FACTORS, p.2 ≤ Q64 := by decide

theorem lowFactors_le_Q : ∀ p ∈ lowFactors, p.2 ≤ Q64 := by decide

theorem highFactors_le_Q : ∀ p ∈ highFactors, p.2 ≤ Q64 := by decide

theorem applyBits_append (a : Nat) (l₁ l₂ : List (Nat × Nat)) (r : Nat) :
    applyBits a (l₁ ++ l₂) r = applyBits a l₂ (applyBits a l₁ r) := by
  induction l₁ generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [List.cons_append, applyBits]
    exact ih _

theorem applyBits_congr {a a' : Nat} (l : List (Nat × Nat))
    (h : ∀ p ∈ l, a.testBit p.1 = a'.testBit p.1) (r : Nat) :
    applyBits a l r = applyBits a' l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = a'.testBit i := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = a'.testBit q.1 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, hi]
    exact ih hrest _

/-- Product of the selected factors in a list. -/
def prodSel (a : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (i, c) :: rest => (if a.testBit i then c else 1) * prodSel a rest

/-- Number of selected factors in a list. -/
def countSel (a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, _) :: rest => countSel a rest + (if a.testBit i then 1 else 0)

theorem prodSel_le_pow (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.2 ≤ Q64) (a : Nat) :
    prodSel a l ≤ Q64 ^ countSel a l := by
  induction l with
  | nil => simp [prodSel, countSel]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have ih' := ih hrest
    simp only [prodSel, countSel]
    by_cases hb : a.testBit i = true
    · simp only [hb, ite_true]
      calc c * prodSel a rest ≤ Q64 * Q64 ^ countSel a rest :=
            Nat.mul_le_mul hc ih'
        _ = Q64 ^ (countSel a rest + 1) := by
            rw [Nat.pow_succ']
    · have hb' : a.testBit i = false := by
        cases h : a.testBit i with
        | false => rfl
        | true => exact absurd h hb
      simp only [hb', Bool.false_eq_true, ite_false, Nat.one_mul, Nat.add_zero]
      exact ih'

theorem countSel_le_length (a : Nat) (l : List (Nat × Nat)) :
    countSel a l ≤ l.length := by
  induction l with
  | nil => simp [countSel]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [countSel, List.length_cons]
    by_cases hb : a.testBit i = true
    · simp only [hb, ite_true]; omega
    · have hb' : a.testBit i = false := by
        cases h : a.testBit i with
        | false => rfl
        | true => exact absurd h hb
      simp only [hb', Bool.false_eq_true, ite_false, Nat.add_zero]; omega

/-- Quantitative two-sided bound for `applyBits`: the result is
`r * (selected product) / Q64 ^ (selected count)`, up to an additive error
of at most the selected count (one truncation per step). -/
theorem applyBits_bounds (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.2 ≤ Q64)
    (a r : Nat) :
    Q64 ^ countSel a l * applyBits a l r ≤ r * prodSel a l ∧
    r * prodSel a l ≤ Q64 ^ countSel a l * (applyBits a l r + countSel a l) := by
  induction l generalizing r with
  | nil => simp [prodSel, countSel, applyBits]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases hb : a.testBit i = true
    · obtain ⟨ihU, ihL⟩ := ih hrest (mulShift r c)
      have hprod : prodSel a rest ≤ Q64 ^ countSel a rest := prodSel_le_pow rest hrest a
      have hrc : r * c ≤ Q64 * (mulShift r c + 1) := by
        unfold mulShift
        have h := Nat.div_add_mod (r * c) Q64
        have hm := Nat.mod_lt (r * c) (show 0 < Q64 by decide)
        have hexp : Q64 * ((r * c) / Q64 + 1) = Q64 * ((r * c) / Q64) + Q64 := by
          rw [Nat.mul_add, Nat.mul_one]
        omega
      simp only [applyBits, prodSel, countSel, hb, ite_true]
      constructor
      · calc Q64 ^ (countSel a rest + 1) * applyBits a rest (mulShift r c)
            = Q64 * (Q64 ^ countSel a rest * applyBits a rest (mulShift r c)) := by
              simp [Nat.pow_succ', Nat.mul_assoc]
          _ ≤ Q64 * (mulShift r c * prodSel a rest) := Nat.mul_le_mul_left _ ihU
          _ = (Q64 * mulShift r c) * prodSel a rest := by rw [Nat.mul_assoc]
          _ ≤ (r * c) * prodSel a rest :=
              Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
          _ = r * (c * prodSel a rest) := by rw [Nat.mul_assoc]
      · calc r * (c * prodSel a rest) = (r * c) * prodSel a rest := by
              rw [Nat.mul_assoc]
          _ ≤ (Q64 * (mulShift r c + 1)) * prodSel a rest :=
              Nat.mul_le_mul_right _ hrc
          _ = Q64 * (mulShift r c * prodSel a rest) + Q64 * prodSel a rest := by
              simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
          _ ≤ Q64 * (Q64 ^ countSel a rest *
                (applyBits a rest (mulShift r c) + countSel a rest)) +
              Q64 * Q64 ^ countSel a rest :=
              Nat.add_le_add (Nat.mul_le_mul_left _ ihL) (Nat.mul_le_mul_left _ hprod)
          _ = Q64 ^ (countSel a rest + 1) *
                (applyBits a rest (mulShift r c) + (countSel a rest + 1)) := by
              simp [Nat.pow_succ', Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    · have hb' : a.testBit i = false := by
        cases h : a.testBit i with
        | false => rfl
        | true => exact absurd h hb
      simp only [applyBits, prodSel, countSel, hb', Bool.false_eq_true, ite_false, Nat.one_mul, Nat.add_zero]
      exact ih hrest r

theorem mulShift_le_self (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

theorem applyBits_le_self (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (r : Nat) : applyBits a l r ≤ r := by
  induction l generalizing r with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyBits]
    refine Nat.le_trans (ih hrest _) ?_
    split
    · exact mulShift_le_self _ _ hc
    · exact Nat.le_refl _

/-- Every factor applied, the smallest ratio any set of bits can reach. -/
def applyAll' : List (Nat × Nat) → Nat → Nat
  | [], r => r
  | (_, c) :: rest, r => applyAll' rest (mulShift r c)

theorem applyAll'_le_applyBits (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (r r' : Nat) (h : r' ≤ r) :
    applyAll' l r' ≤ applyBits a l r := by
  induction l generalizing r r' with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hmono : mulShift r' c ≤ mulShift r c :=
      Nat.div_le_div_right (Nat.mul_le_mul_right c h)
    simp only [applyAll', applyBits]
    apply ih hrest
    split
    · exact hmono
    · exact Nat.le_trans (mulShift_le_self _ _ hc) h

theorem ratio_ge (a : Nat) : 76162531 ≤ ratioAtAbsTick a := by
  have hseed : BIT0_FACTOR ≤ (if a.testBit 0 then BIT0_FACTOR else Q64) := by
    split
    · exact Nat.le_refl _
    · unfold BIT0_FACTOR Q64; omega
  have hall : applyAll' FACTORS BIT0_FACTOR = 76162531 := rfl
  unfold ratioAtAbsTick
  rw [← hall]
  exact applyAll'_le_applyBits a FACTORS factors_le_Q _ _ hseed

theorem ratio_le_Q (a : Nat) : ratioAtAbsTick a ≤ Q64 := by
  have h := (sqrt_price_at_tick_well_defined (a : Int)).2.1
  simpa using h

theorem ratio_pos (a : Nat) : 0 < ratioAtAbsTick a := by
  have h := (sqrt_price_at_tick_well_defined (a : Int)).1
  simpa using h

theorem fastU_eq (a : Nat) :
    fastU a = applyBits a lowFactors (if a.testBit 0 then BIT0_FACTOR else Q64) :=
  rfl

theorem fastU_le_Q (a : Nat) : fastU a ≤ Q64 := by
  rw [fastU_eq]
  refine Nat.le_trans (applyBits_le_self a lowFactors lowFactors_le_Q _) ?_
  split
  · unfold BIT0_FACTOR Q64; omega
  · exact Nat.le_refl _

theorem bit_low (h low i : Nat) (hl : low < 1024) (hi : i < 10) :
    (1024 * h + low).testBit i = low.testBit i := by
  have h1 := Nat.testBit_two_pow_mul_add h (show low < 2 ^ 10 from hl) i
  simp only [hi, ite_true] at h1
  exact h1

theorem bit_high (h low i : Nat) (hl : low < 1024) (hi : 10 ≤ i) :
    (1024 * h + low).testBit i = h.testBit (i - 10) := by
  have h1 := Nat.testBit_two_pow_mul_add h (show low < 2 ^ 10 from hl) i
  simp only [Nat.not_lt_of_le hi, ite_false] at h1
  exact h1

theorem bit_high0 (h i : Nat) (hi : 10 ≤ i) :
    (1024 * h).testBit i = h.testBit (i - 10) := by
  have h1 := Nat.testBit_two_pow_mul_add h (show (0 : Nat) < 2 ^ 10 by decide) i
  simp only [Nat.not_lt_of_le hi, ite_false] at h1
  exact h1

theorem fastH_eq (h r : Nat) : fastH h r = applyBits (1024 * h) highFactors r := by
  have hb10 : (1024 * h).testBit 10 = h.testBit 0 := bit_high0 h 10 (by omega)
  have hb11 : (1024 * h).testBit 11 = h.testBit 1 := bit_high0 h 11 (by omega)
  have hb12 : (1024 * h).testBit 12 = h.testBit 2 := bit_high0 h 12 (by omega)
  have hb13 : (1024 * h).testBit 13 = h.testBit 3 := bit_high0 h 13 (by omega)
  have hb14 : (1024 * h).testBit 14 = h.testBit 4 := bit_high0 h 14 (by omega)
  have hb15 : (1024 * h).testBit 15 = h.testBit 5 := bit_high0 h 15 (by omega)
  have hb16 : (1024 * h).testBit 16 = h.testBit 6 := bit_high0 h 16 (by omega)
  have hb17 : (1024 * h).testBit 17 = h.testBit 7 := bit_high0 h 17 (by omega)
  have hb18 : (1024 * h).testBit 18 = h.testBit 8 := bit_high0 h 18 (by omega)
  simp only [fastH, stepF, highFactors, applyBits, mulShift,
    hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18]

theorem ratio_eq_block (h low : Nat) (hl : low < 1024) :
    ratioAtAbsTick (1024 * h + low) = fastH h (fastU low) := by
  have hFACT : FACTORS = lowFactors ++ highFactors := rfl
  have hlowbits : ∀ p ∈ lowFactors, (1024 * h + low).testBit p.1 = low.testBit p.1 := by
    intro p hp
    have hi : p.1 < 10 := (by decide : ∀ p ∈ lowFactors, p.1 < 10) p hp
    exact bit_low h low p.1 hl hi
  have hhighbits : ∀ p ∈ highFactors,
      (1024 * h + low).testBit p.1 = (1024 * h).testBit p.1 := by
    intro p hp
    have hi : 10 ≤ p.1 := (by decide : ∀ p ∈ highFactors, 10 ≤ p.1) p hp
    rw [bit_high h low p.1 hl hi, bit_high0 h p.1 hi]
  have hseed : (1024 * h + low).testBit 0 = low.testBit 0 :=
    bit_low h low 0 hl (by omega)
  calc ratioAtAbsTick (1024 * h + low)
      = applyBits (1024 * h + low) FACTORS
          (if (1024 * h + low).testBit 0 then BIT0_FACTOR else Q64) := rfl
    _ = applyBits (1024 * h + low) highFactors
          (applyBits (1024 * h + low) lowFactors
            (if low.testBit 0 then BIT0_FACTOR else Q64)) := by
        rw [hFACT, applyBits_append, hseed]
    _ = applyBits (1024 * h) highFactors (fastU low) := by
        rw [applyBits_congr lowFactors hlowbits, ← fastU_eq,
          applyBits_congr highFactors hhighbits]
    _ = fastH h (fastU low) := (fastH_eq h _).symm

/-- Finite check: low-block steps drop by at least `2^49`. -/
def goLow : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | low, prev, n + 1 =>
    let nxt := fastU (low + 1)
    decide (nxt + 562949953421312 ≤ prev) && goLow (low + 1) nxt n

theorem goLow_spec : ∀ (n low : Nat), goLow low (fastU low) n = true →
    ∀ i < n, fastU (low + i + 1) + 562949953421312 ≤ fastU (low + i) := by
  intro n
  induction n with
  | zero => intro low _ i hi; omega
  | succ n ih =>
    intro low hcheck i hi
    simp only [goLow, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨hhead, htail⟩ := hcheck
    cases i with
    | zero => simpa using hhead
    | succ i =>
      have h := ih (low + 1) htail i (by omega)
      have e1 : low + (i + 1) + 1 = low + 1 + i + 1 := by omega
      have e2 : low + (i + 1) = low + 1 + i := by omega
      rw [e1, e2]
      exact h

theorem low_gap (low : Nat) (hl : low < 1023) :
    fastU (low + 1) + 562949953421312 ≤ fastU low := by
  have hcheck : goLow 0 (fastU 0) 1023 = true := by
    set_option maxRecDepth 100000 in
    set_option maxHeartbeats 0 in
    decide
  have h := goLow_spec 1023 0 hcheck low hl
  simpa using h

/-- Finite check: block-boundary steps strictly drop.
`fastU 1023 = 17526963021261866635`. -/
def goB : Nat → Nat → Bool
  | _, 0 => true
  | h, n + 1 =>
    decide (fastH (h + 1) Q64 < fastH h 17526963021261866635) && goB (h + 1) n

theorem goB_spec : ∀ (n h : Nat), goB h n = true →
    ∀ i < n, fastH (h + i + 1) Q64 < fastH (h + i) 17526963021261866635 := by
  intro n
  induction n with
  | zero => intro h _ i hi; omega
  | succ n ih =>
    intro h hcheck i hi
    simp only [goB, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨hhead, htail⟩ := hcheck
    cases i with
    | zero => simpa using hhead
    | succ i =>
      have h' := ih (h + 1) htail i (by omega)
      have e1 : h + (i + 1) + 1 = h + 1 + i + 1 := by omega
      have e2 : h + (i + 1) = h + 1 + i := by omega
      rw [e1, e2]
      exact h'

theorem boundary_gap (h : Nat) (hh : h < 433) :
    fastH (h + 1) Q64 < fastH h (fastU 1023) := by
  have hcheck : goB 0 433 = true := by
    set_option maxRecDepth 100000 in
    set_option maxHeartbeats 0 in
    decide
  have h' := goB_spec 433 0 hcheck h hh
  have hu : fastU 1023 = 17526963021261866635 := rfl
  rw [hu]
  simpa using h'

/-- A large enough gap before the high factors survives them: the selected
high product is at least `76162531 / Q64` (since the final ratio is at
least `76162531` and the input is at most `Q64`), so a gap of `2^49`
still beats the at most 9 truncation errors. -/
theorem fastH_strict_of_gap (h x y : Nat) (hx : x ≤ Q64)
    (hgap : y + 562949953421312 ≤ x) (hge : 76162531 ≤ fastH h x) :
    fastH h y < fastH h x := by
  rw [fastH_eq] at hge
  rw [fastH_eq, fastH_eq]
  obtain ⟨hUx, hLx⟩ := applyBits_bounds highFactors highFactors_le_Q (1024 * h) x
  obtain ⟨hUy, _⟩ := applyBits_bounds highFactors highFactors_le_Q (1024 * h) y
  generalize hCdef : prodSel (1024 * h) highFactors = C
  generalize hmdef : countSel (1024 * h) highFactors = m
  rw [hCdef, hmdef] at hUx hLx hUy
  have hm : m ≤ 9 := by
    have h1 := countSel_le_length (1024 * h) highFactors
    have h2 : highFactors.length = 9 := rfl
    omega
  have hPpos : 0 < Q64 ^ m := Nat.pow_pos (by decide)
  have hQC : 76162531 * Q64 ^ m ≤ Q64 * C := by
    calc 76162531 * Q64 ^ m = Q64 ^ m * 76162531 := by rw [Nat.mul_comm]
      _ ≤ Q64 ^ m * applyBits (1024 * h) highFactors x := Nat.mul_le_mul_left _ hge
      _ ≤ x * C := hUx
      _ ≤ Q64 * C := Nat.mul_le_mul_right _ hx
  have hgapC : (m + 1) * Q64 ^ m ≤ 562949953421312 * C := by
    apply Nat.le_of_mul_le_mul_left (c := Q64) _ (by decide)
    calc Q64 * ((m + 1) * Q64 ^ m) ≤ Q64 * (10 * Q64 ^ m) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = (10 * Q64) * Q64 ^ m := by
          simp [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (562949953421312 * 76162531) * Q64 ^ m :=
          Nat.mul_le_mul_right _ (by decide)
      _ = 562949953421312 * (76162531 * Q64 ^ m) := by rw [Nat.mul_assoc]
      _ ≤ 562949953421312 * (Q64 * C) := Nat.mul_le_mul_left _ hQC
      _ = Q64 * (562949953421312 * C) := by
          simp [Nat.mul_left_comm]
  have key : Q64 ^ m * (applyBits (1024 * h) highFactors y + (m + 1)) ≤
      Q64 ^ m * (applyBits (1024 * h) highFactors x + m) := by
    calc Q64 ^ m * (applyBits (1024 * h) highFactors y + (m + 1))
        = Q64 ^ m * applyBits (1024 * h) highFactors y + (m + 1) * Q64 ^ m := by
          rw [Nat.mul_add, Nat.mul_comm (Q64 ^ m) (m + 1)]
      _ ≤ y * C + 562949953421312 * C := Nat.add_le_add hUy hgapC
      _ = (y + 562949953421312) * C := by rw [Nat.add_mul]
      _ ≤ x * C := Nat.mul_le_mul_right _ hgap
      _ ≤ Q64 ^ m * (applyBits (1024 * h) highFactors x + m) := hLx
  have hle := Nat.le_of_mul_le_mul_left key hPpos
  omega

theorem ratio_step (a : Nat) (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  obtain ⟨h, low, ha_eq, hlow⟩ :
      ∃ h low, a = 1024 * h + low ∧ low < 1024 :=
    ⟨a / 1024, a % 1024, by omega, Nat.mod_lt _ (by decide)⟩
  rw [ha_eq] at ha ⊢
  by_cases hlow2 : low < 1023
  · have e1 : 1024 * h + low + 1 = 1024 * h + (low + 1) := by omega
    rw [e1, ratio_eq_block h (low + 1) (by omega), ratio_eq_block h low hlow]
    apply fastH_strict_of_gap h (fastU low) (fastU (low + 1)) (fastU_le_Q low)
      (low_gap low hlow2)
    rw [← ratio_eq_block h low hlow]
    exact ratio_ge _
  · have hlow_eq : low = 1023 := by omega
    have hh : h < 433 := by omega
    have e1 : 1024 * h + low + 1 = 1024 * (h + 1) + 0 := by omega
    rw [e1, ratio_eq_block (h + 1) 0 (by omega), ratio_eq_block h low hlow, hlow_eq,
      show fastU 0 = Q64 from rfl]
    exact boundary_gap h hh

theorem ratio_antitone (a b : Nat) (hab : a < b) (hb : b ≤ 443636) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  have aux : ∀ d a : Nat, 0 < d → a + d ≤ 443636 →
      ratioAtAbsTick (a + d) < ratioAtAbsTick a := by
    intro d
    induction d with
    | zero => intro a hd _; omega
    | succ d ih =>
      intro a _ hle
      cases d with
      | zero =>
        have h1 := ratio_step a (by omega)
        simpa using h1
      | succ d =>
        have h1 := ratio_step (a + (d + 1)) (by omega)
        have h2 := ih a (by omega) (by omega)
        have e : a + (d + 1 + 1) = a + (d + 1) + 1 := by omega
        rw [e]
        exact Nat.lt_trans h1 h2
  have h := aux (b - a) a (by omega) (by omega)
  rwa [Nat.add_sub_cancel' (Nat.le_of_lt hab)] at h

theorem ratio_le_of_le (a b : Nat) (hab : a ≤ b) (hb : b ≤ 443636) :
    ratioAtAbsTick b ≤ ratioAtAbsTick a := by
  by_cases h : a = b
  · subst h; exact Nat.le_refl _
  · exact Nat.le_of_lt (ratio_antitone a b (by omega) hb)

theorem div_strict (x y : Nat) (hy : 0 < y) (hyx : y < x) (hxQ : x ≤ Q64) :
    U128_MAX / x < U128_MAX / y := by
  have hxpos : 0 < x := by omega
  generalize hqdef : U128_MAX / x = q
  have hqge : Q64 - 1 ≤ q := by
    rw [← hqdef, Nat.le_div_iff_mul_le hxpos]
    calc (Q64 - 1) * x ≤ (Q64 - 1) * Q64 := Nat.mul_le_mul_left _ hxQ
      _ ≤ U128_MAX := by decide
  have hmod : x * q + U128_MAX % x = U128_MAX := by
    have h := Nat.div_add_mod U128_MAX x
    rwa [hqdef] at h
  have hyq : y ≤ q := by omega
  have key : (q + 1) * y ≤ U128_MAX := by
    calc (q + 1) * y = q * y + y := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ q * y + q * (x - y) :=
          Nat.add_le_add_left
            (Nat.le_trans hyq (Nat.le_mul_of_pos_right q (by omega))) _
      _ = x * q := by
          rw [← Nat.mul_add, Nat.add_sub_cancel' (Nat.le_of_lt hyx), Nat.mul_comm]
      _ ≤ x * q + U128_MAX % x := Nat.le_add_right _ _
      _ = U128_MAX := hmod
  have hle : q + 1 ≤ U128_MAX / y := (Nat.le_div_iff_mul_le hy).2 key
  omega

end B036Aux

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  have hlo' : -443636 ≤ t := hlo
  have hhi' : t' ≤ 443636 := hhi
  by_cases ht' : t' ≤ 0
  · have h1 : sqrtPriceAtTick t = ratioAtAbsTick t.natAbs := by
      unfold sqrtPriceAtTick
      rw [ite_eq_right (by omega : ¬ 0 < t)]
    have h2 : sqrtPriceAtTick t' = ratioAtAbsTick t'.natAbs := by
      unfold sqrtPriceAtTick
      rw [ite_eq_right (by omega : ¬ 0 < t')]
    rw [h1, h2]
    exact B036Aux.ratio_antitone t'.natAbs t.natAbs (by omega) (by omega)
  · by_cases ht : 0 < t
    · have h1 : sqrtPriceAtTick t = U128_MAX / ratioAtAbsTick t.natAbs := by
        unfold sqrtPriceAtTick
        rw [ite_eq_left ht]
      have h2 : sqrtPriceAtTick t' = U128_MAX / ratioAtAbsTick t'.natAbs := by
        unfold sqrtPriceAtTick
        rw [ite_eq_left (by omega : 0 < t')]
      rw [h1, h2]
      exact B036Aux.div_strict _ _ (B036Aux.ratio_pos _)
        (B036Aux.ratio_antitone t.natAbs t'.natAbs (by omega) (by omega))
        (B036Aux.ratio_le_Q _)
    · have hsqrt_t : sqrtPriceAtTick t ≤ Q64 :=
        (sqrt_price_at_tick_well_defined t).2.2.2.1 (by omega)
      have hsqrt_t' : Q64 < sqrtPriceAtTick t' := by
        unfold sqrtPriceAtTick
        rw [ite_eq_left (by omega : 0 < t')]
        calc Q64 < U128_MAX / BIT0_FACTOR := by decide
          _ ≤ U128_MAX / ratioAtAbsTick t'.natAbs := by
              apply Nat.div_le_div_left _ (B036Aux.ratio_pos _)
              have h := B036Aux.ratio_le_of_le 1 t'.natAbs (by omega) (by omega)
              have h1 : ratioAtAbsTick 1 = BIT0_FACTOR := rfl
              omega
      omega
