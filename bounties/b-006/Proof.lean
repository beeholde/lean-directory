import ProtectedTransfer

open LeanSVM ProtectedTransfer ProtectedTransfer.Verify

/-!
Proof for b-006: a successful `cancel` (op = opCancel or op = opReclaim) implies the
sender account signed and its key equals the sender key stored in the vault.

`cancel` delegates to the private helpers `checkVault`, `settle`, `readUnixTime` and
`credit` in `ProtectedTransfer/Program.lean`. Those helpers are not nameable outside
that module, so below they are copied verbatim as `checkVaultModel`, `settleModel`,
`readUnixTimeModel`, `creditModel` (and `cancelModel` for `cancel` itself). The copies
are definitionally equal to the originals, so a hypothesis about `cancel` can be used
where the corresponding statement about `cancelModel` is expected, and the copies can
then be unfolded step by step. Every step before `settleModel` is a pure read, so the
state in which `isSender`/`signed` are computed is the initial state `s`; inside
`settleModel`, `payoutStep` (via `ProtectedTransfer.Verify.payoutStep_ok`) forces
`isSender && signed = true` for both opCancel and opReclaim.
-/

private theorem rawLoadU8_ok {p : Ptr} {s s' : SvmState} {a : UInt8}
    (h : rawLoadU8 p s = .ok a s') : a = s.readU8 p ∧ s = s' := by
  unfold rawLoadU8 at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem rawLoadU64_ok {p : Ptr} {s s' : SvmState} {a : UInt64}
    (h : rawLoadU64 p s = .ok a s') : a = s.readU64 p ∧ s = s' := by
  unfold rawLoadU64 at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem requireNonDup_state {acc : AccountView} {s s' : SvmState} {u : Unit}
    (h : (AccountView.requireNonDup acc) s = .ok u s') : s = s' := by
  unfold AccountView.requireNonDup at h
  obtain ⟨b, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU8_ok h1
  exact (require_ok h2).2.symm

private theorem isWritable_state {acc : AccountView} {s s' : SvmState} {b : Bool}
    (h : AccountView.isWritable acc s = .ok b s') : s = s' := by
  unfold AccountView.isWritable at h
  obtain ⟨x, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU8_ok h1
  exact (pure_ok h2).2.symm

private theorem isSigner_ok {acc : AccountView} {s s' : SvmState} {b : Bool}
    (h : AccountView.isSigner acc s = .ok b s') :
    b = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) ∧ s = s' := by
  unfold AccountView.isSigner at h
  obtain ⟨x, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU8_ok h1
  obtain ⟨hb, hs⟩ := pure_ok h2
  exact ⟨hb.symm, hs.symm⟩

private theorem nextCursor_state {acc : AccountView} {s s' : SvmState} {v : Ptr}
    (h : AccountView.nextCursor acc s = .ok v s') : s = s' := by
  unfold AccountView.nextCursor at h
  obtain ⟨dup, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU8_ok h1
  by_cases hc : (s.readU8 acc == ABI.nonDupMarker) = true
  · rw [ite_eq_left hc] at h
    obtain ⟨dlen, s2, h2, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h2
    exact (pure_ok h).2.symm
  · rw [ite_eq_right hc] at h
    exact (pure_ok h).2.symm

private theorem dataLen_state {acc : AccountView} {s s' : SvmState} {a : UInt64}
    (h : AccountView.dataLen acc s = .ok a s') : s = s' := by
  unfold AccountView.dataLen at h
  exact (rawLoadU64_ok h).2

private theorem readDataU64_state {acc : AccountView} {off : UInt64} {s s' : SvmState}
    {a : UInt64} (h : AccountView.readDataU64 acc off s = .ok a s') : s = s' := by
  unfold AccountView.readDataU64 at h
  exact (rawLoadU64_ok h).2

/-- A successful `pubkeyEq` does not change the state, and if it returns `true` the
four 8-byte chunks of the two keys agree. -/
private theorem pubkeyEq_ok {p1 p2 : Ptr} {s s' : SvmState} {b : Bool}
    (h : pubkeyEq p1 p2 s = .ok b s') :
    s = s' ∧ (b = true →
      s.readU64 p1 = s.readU64 p2 ∧
      s.readU64 (p1 + 8) = s.readU64 (p2 + 8) ∧
      s.readU64 (p1 + 16) = s.readU64 (p2 + 16) ∧
      s.readU64 (p1 + 24) = s.readU64 (p2 + 24)) := by
  unfold pubkeyEq at h
  obtain ⟨a0, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h1
  obtain ⟨b0, s2, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h2
  by_cases hc0 : (s.readU64 p1 != s.readU64 p2) = true
  · rw [ite_eq_left hc0] at h
    obtain ⟨rfl, hs⟩ := pure_ok h
    exact ⟨hs.symm, fun hb => by cases hb⟩
  · rw [ite_eq_right hc0] at h
    have e0 : s.readU64 p1 = s.readU64 p2 := by simpa using hc0
    obtain ⟨a1, s3, h3, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h3
    obtain ⟨b1, s4, h4, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h4
    by_cases hc1 : (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = true
    · rw [ite_eq_left hc1] at h
      obtain ⟨rfl, rfl⟩ := pure_ok h
      exact ⟨rfl, fun hb => by cases hb⟩
    · rw [ite_eq_right hc1] at h
      have e1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8) := by simpa using hc1
      obtain ⟨a2, s5, h5, h⟩ := bind_ok h
      obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h5
      obtain ⟨b2, s6, h6, h⟩ := bind_ok h
      obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h6
      by_cases hc2 : (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = true
      · rw [ite_eq_left hc2] at h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact ⟨rfl, fun hb => by cases hb⟩
      · rw [ite_eq_right hc2] at h
        have e2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16) := by simpa using hc2
        obtain ⟨a3, s7, h7, h⟩ := bind_ok h
        obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h7
        obtain ⟨b3, s8, h8, h⟩ := bind_ok h
        obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h8
        obtain ⟨hb, hs⟩ := pure_ok h
        refine ⟨hs.symm, fun hbt => ⟨e0, e1, e2, ?_⟩⟩
        rw [hbt] at hb
        simpa using hb

private theorem uint64_cases_8 {j : UInt64} (hj : j < 8) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
  have hj' : j.toNat < 8 := by
    have h := UInt64.lt_iff_toNat_lt.mp hj
    simpa using h
  have h1 : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by omega
  rcases h1 with hc | hc | hc | hc | hc | hc | hc | hc <;>
    first
      | exact (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))
      | exact (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))
      | exact (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))))

private theorem uint64_cases_32 {j : UInt64} (hj : j < 32) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 := by
  have hj' : j.toNat < 32 := by
    have h := UInt64.lt_iff_toNat_lt.mp hj
    simpa using h
  have h1 : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 ∨ j.toNat = 8 ∨ j.toNat = 9 ∨ j.toNat = 10 ∨ j.toNat = 11 ∨ j.toNat = 12 ∨ j.toNat = 13 ∨ j.toNat = 14 ∨ j.toNat = 15 ∨ j.toNat = 16 ∨ j.toNat = 17 ∨ j.toNat = 18 ∨ j.toNat = 19 ∨ j.toNat = 20 ∨ j.toNat = 21 ∨ j.toNat = 22 ∨ j.toNat = 23 ∨ j.toNat = 24 ∨ j.toNat = 25 ∨ j.toNat = 26 ∨ j.toNat = 27 ∨ j.toNat = 28 ∨ j.toNat = 29 ∨ j.toNat = 30 ∨ j.toNat = 31 := by omega
  rcases h1 with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;>
    first
      | exact (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))
      | exact (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))
      | exact (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))))))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))))))))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))))))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))))))))))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))))))))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))))))))))))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))))))))))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))))))))))))))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))))))))))))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide))))))))))))))))))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))))))))))))))))))))))))))))
      | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp (by rw [hc]; decide)))))))))))))))))))))))))))))))))

/-- Disjoint bitwise-or is addition: `x ||| y <<< i = x + 2^i * y` when `x < 2^i`. -/
private theorem nat_or_shift_add {x y i : Nat} (hx : x < 2 ^ i) :
    x ||| y <<< i = x + 2 ^ i * y := by
  rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm y (2 ^ i),
    ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]

/-- The natural-number value of a 4-byte little-endian read. -/
private theorem readU32_toNat (s : SvmState) (a : UInt64) :
    (s.readU32 a).toNat = (s.mem a).toNat + 256 * (s.mem (a + 1)).toNat +
      65536 * (s.mem (a + 2)).toNat + 16777216 * (s.mem (a + 3)).toNat := by
  unfold SvmState.readU32
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft,
    show ((8 : UInt32).toNat % 32) = 8 from rfl,
    show ((16 : UInt32).toNat % 32) = 16 from rfl,
    show ((24 : UInt32).toNat % 32) = 24 from rfl]
  have hb0 : (s.mem a).toUInt32.toNat < 256 := by
    have h := (s.mem a).toNat_lt
    simpa using h
  have hb1 : (s.mem (a + 1)).toUInt32.toNat < 256 := by
    have h := (s.mem (a + 1)).toNat_lt
    simpa using h
  have hb2 : (s.mem (a + 2)).toUInt32.toNat < 256 := by
    have h := (s.mem (a + 2)).toNat_lt
    simpa using h
  have hb3 : (s.mem (a + 3)).toUInt32.toNat < 256 := by
    have h := (s.mem (a + 3)).toNat_lt
    simpa using h
  rw [Nat.mod_eq_of_lt (show (s.mem (a + 1)).toUInt32.toNat <<< 8 < 2 ^ 32 by
        rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show (s.mem (a + 2)).toUInt32.toNat <<< 16 < 2 ^ 32 by
        rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show (s.mem (a + 3)).toUInt32.toNat <<< 24 < 2 ^ 32 by
        rw [Nat.shiftLeft_eq]; omega),
    nat_or_shift_add (show (s.mem a).toUInt32.toNat < 2 ^ 8 by omega),
    nat_or_shift_add (show (s.mem a).toUInt32.toNat +
        2 ^ 8 * (s.mem (a + 1)).toUInt32.toNat < 2 ^ 16 by omega),
    nat_or_shift_add (show (s.mem a).toUInt32.toNat +
        2 ^ 8 * (s.mem (a + 1)).toUInt32.toNat +
        2 ^ 16 * (s.mem (a + 2)).toUInt32.toNat < 2 ^ 24 by omega)]
  simp only [show ∀ x : UInt8, x.toUInt32.toNat = x.toNat from fun x => by simp]

/-- The natural-number value of an 8-byte little-endian read. -/
private theorem readU64_toNat (s : SvmState) (a : UInt64) :
    (s.readU64 a).toNat = (s.mem a).toNat + 256 * (s.mem (a + 1)).toNat +
      65536 * (s.mem (a + 2)).toNat + 16777216 * (s.mem (a + 3)).toNat +
      4294967296 * (s.mem (a + 4)).toNat + 1099511627776 * (s.mem (a + 5)).toNat +
      281474976710656 * (s.mem (a + 6)).toNat +
      72057594037927936 * (s.mem (a + 7)).toNat := by
  unfold SvmState.readU64
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
    show ((32 : UInt64).toNat % 64) = 32 from rfl]
  have hlo : (s.readU32 a).toNat < 2 ^ 32 := by
    have h := (s.readU32 a).toNat_lt
    simpa using h
  have hhi : (s.readU32 (a + 4)).toNat < 2 ^ 32 := by
    have h := (s.readU32 (a + 4)).toNat_lt
    simpa using h
  rw [Nat.mod_eq_of_lt (show (s.readU32 (a + 4)).toNat <<< 32 < 2 ^ 64 by
        rw [Nat.shiftLeft_eq]; omega),
    nat_or_shift_add hlo, readU32_toNat, readU32_toNat,
    show a + 4 + 1 = a + 5 from UInt64.add_assoc a 4 1,
    show a + 4 + 2 = a + 6 from UInt64.add_assoc a 4 2,
    show a + 4 + 3 = a + 7 from UInt64.add_assoc a 4 3]
  omega

/-- Equal 8-byte chunks have equal bytes: the chunk values are sums of bytes times
powers of 256, so byte equality follows by linear arithmetic. -/
private theorem byte_eq_of_readU64_eq {s : SvmState} {a b : UInt64}
    (h : s.readU64 a = s.readU64 b) (j : UInt64) (hj : j < 8) :
    s.readU8 (a + j) = s.readU8 (b + j) := by
  have hnat : (s.readU64 a).toNat = (s.readU64 b).toNat := congrArg UInt64.toNat h
  rw [readU64_toNat, readU64_toNat] at hnat
  have bound : ∀ x : UInt8, x.toNat < 256 := fun x => by
    have h := x.toNat_lt
    simpa using h
  have hba0 : (s.mem (a)).toNat < 256 := bound _
  have hba1 : (s.mem (a + 1)).toNat < 256 := bound _
  have hba2 : (s.mem (a + 2)).toNat < 256 := bound _
  have hba3 : (s.mem (a + 3)).toNat < 256 := bound _
  have hba4 : (s.mem (a + 4)).toNat < 256 := bound _
  have hba5 : (s.mem (a + 5)).toNat < 256 := bound _
  have hba6 : (s.mem (a + 6)).toNat < 256 := bound _
  have hba7 : (s.mem (a + 7)).toNat < 256 := bound _
  have hbb0 : (s.mem (b)).toNat < 256 := bound _
  have hbb1 : (s.mem (b + 1)).toNat < 256 := bound _
  have hbb2 : (s.mem (b + 2)).toNat < 256 := bound _
  have hbb3 : (s.mem (b + 3)).toNat < 256 := bound _
  have hbb4 : (s.mem (b + 4)).toNat < 256 := bound _
  have hbb5 : (s.mem (b + 5)).toNat < 256 := bound _
  have hbb6 : (s.mem (b + 6)).toNat < 256 := bound _
  have hbb7 : (s.mem (b + 7)).toNat < 256 := bound _
  rcases uint64_cases_8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · apply UInt8.toNat_inj.mp
      show (s.mem _).toNat = (s.mem _).toNat
      first
        | omega
        | (rw [UInt64.add_zero, UInt64.add_zero]; omega)

private theorem byte_eq_of_chunk {s : SvmState} {p1 p2 c : UInt64}
    (h : s.readU64 (p1 + c) = s.readU64 (p2 + c)) (j : UInt64) (hj : j < 8) :
    s.readU8 (p1 + (c + j)) = s.readU8 (p2 + (c + j)) := by
  rw [show p1 + (c + j) = (p1 + c) + j from (UInt64.add_assoc p1 c j).symm,
    show p2 + (c + j) = (p2 + c) + j from (UInt64.add_assoc p2 c j).symm]
  exact byte_eq_of_readU64_eq h j hj

/-- Four equal 8-byte chunks give bytewise equality of the two 32-byte keys. -/
private theorem pubkey_bytes {s : SvmState} {p1 p2 : UInt64}
    (h0 : s.readU64 p1 = s.readU64 p2)
    (h1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8))
    (h2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16))
    (h3 : s.readU64 (p1 + 24) = s.readU64 (p2 + 24))
    (k : UInt64) (hk : k < 32) : s.readU8 (p1 + k) = s.readU8 (p2 + k) := by
  rcases uint64_cases_32 hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact byte_eq_of_readU64_eq h0 0 (by decide)
      | exact byte_eq_of_readU64_eq h0 1 (by decide)
      | exact byte_eq_of_readU64_eq h0 2 (by decide)
      | exact byte_eq_of_readU64_eq h0 3 (by decide)
      | exact byte_eq_of_readU64_eq h0 4 (by decide)
      | exact byte_eq_of_readU64_eq h0 5 (by decide)
      | exact byte_eq_of_readU64_eq h0 6 (by decide)
      | exact byte_eq_of_readU64_eq h0 7 (by decide)
      | exact byte_eq_of_chunk h1 0 (by decide)
      | exact byte_eq_of_chunk h1 1 (by decide)
      | exact byte_eq_of_chunk h1 2 (by decide)
      | exact byte_eq_of_chunk h1 3 (by decide)
      | exact byte_eq_of_chunk h1 4 (by decide)
      | exact byte_eq_of_chunk h1 5 (by decide)
      | exact byte_eq_of_chunk h1 6 (by decide)
      | exact byte_eq_of_chunk h1 7 (by decide)
      | exact byte_eq_of_chunk h2 0 (by decide)
      | exact byte_eq_of_chunk h2 1 (by decide)
      | exact byte_eq_of_chunk h2 2 (by decide)
      | exact byte_eq_of_chunk h2 3 (by decide)
      | exact byte_eq_of_chunk h2 4 (by decide)
      | exact byte_eq_of_chunk h2 5 (by decide)
      | exact byte_eq_of_chunk h2 6 (by decide)
      | exact byte_eq_of_chunk h2 7 (by decide)
      | exact byte_eq_of_chunk h3 0 (by decide)
      | exact byte_eq_of_chunk h3 1 (by decide)
      | exact byte_eq_of_chunk h3 2 (by decide)
      | exact byte_eq_of_chunk h3 3 (by decide)
      | exact byte_eq_of_chunk h3 4 (by decide)
      | exact byte_eq_of_chunk h3 5 (by decide)
      | exact byte_eq_of_chunk h3 6 (by decide)
      | exact byte_eq_of_chunk h3 7 (by decide)

/-- Verbatim copy of the private `checkVault` in `ProtectedTransfer/Program.lean`. -/
private def checkVaultModel (vault : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup vault
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == vSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic)
    Err.uninitializedAccount

private theorem checkVaultModel_state {vault : AccountView} {progId : Ptr}
    {s s' : SvmState} {u : Unit} (h : checkVaultModel vault progId s = .ok u s') :
    s = s' := by
  unfold checkVaultModel at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain rfl : s = s1 := requireNonDup_state h1
  obtain ⟨w, s2, h2, h⟩ := bind_ok h
  obtain rfl : s = s2 := isWritable_state h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  obtain ⟨-, hs3⟩ := require_ok h3
  obtain rfl : s = s3 := hs3.symm
  obtain ⟨eq1, s4, h4, h⟩ := bind_ok h
  obtain rfl : s = s4 := (pubkeyEq_ok h4).1
  obtain ⟨_, s5, h5, h⟩ := bind_ok h
  obtain ⟨-, hs5⟩ := require_ok h5
  obtain rfl : s = s5 := hs5.symm
  obtain ⟨dl, s6, h6, h⟩ := bind_ok h
  obtain rfl : s = s6 := dataLen_state h6
  obtain ⟨_, s7, h7, h⟩ := bind_ok h
  obtain ⟨-, hs7⟩ := require_ok h7
  obtain rfl : s = s7 := hs7.symm
  obtain ⟨mg, s8, h8, h⟩ := bind_ok h
  obtain rfl : s = s8 := readDataU64_state h8
  exact (require_ok h).2.symm

/-- Verbatim copy of the private `readUnixTime` in `ProtectedTransfer/Program.lean`. -/
private def readUnixTimeModel : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  loadU64 buf 32

/-- Verbatim copy of the private `credit` in `ProtectedTransfer/Program.lean`. -/
private def creditModel (acc : AccountView) (amt : UInt64) : SolanaM Unit := do
  let bal ← AccountView.lamports acc
  let nb ← checkedAdd64 bal amt
  AccountView.setLamports acc nb

/-- Verbatim copy of the private `settle` in `ProtectedTransfer/Program.lean`
(the payout's second component is renamed from `s` to `sd`). -/
private def settleModel (vault toRecip toSender : AccountView) (op : UInt8)
    (senderOk : Bool) : SolanaM Unit := do
  let now ← readUnixTimeModel
  let releaseAt ← AccountView.readDataU64 vault offRelAt
  let amount ← AccountView.readDataU64 vault offAmount
  let lam ← AccountView.lamports vault
  let (r, sd) ← payoutStep op senderOk now releaseAt amount lam
  AccountView.writeDataU64 vault offMagic 0
  AccountView.setLamports vault 0
  creditModel toRecip r
  creditModel toSender sd

/-- Verbatim copy of `cancel` in `ProtectedTransfer/Program.lean`, with the private
helpers replaced by the copies above; definitionally equal to `cancel`. -/
private def cancelModel (sender : AccountView) (progId : Ptr) (op : UInt8) :
    SolanaM Unit := do
  let vault ← AccountView.nextCursor sender
  AccountView.requireNonDup sender
  checkVaultModel vault progId
  SolanaM.require (← AccountView.isWritable sender) Err.invalidAccountData
  let isSender ← pubkeyEq (AccountView.dataPtr vault + offSender)
    (AccountView.keyPtr sender)
  let signed ← AccountView.isSigner sender
  settleModel vault sender sender op (isSender && signed)

open LeanSVM in
theorem ProtectedTransfer.cancel_ok_only_if_stored_sender_signed (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) := by
  -- `cancelModel` is definitionally `cancel`, so the hypothesis transfers.
  have h2 : cancelModel sender progId op s = .ok () s' := h
  unfold cancelModel at h2
  obtain ⟨vault, s1, hv, h2⟩ := bind_ok h2
  obtain rfl : s = s1 := nextCursor_state hv
  obtain ⟨_, s2, hnd, h2⟩ := bind_ok h2
  obtain rfl : s = s2 := requireNonDup_state hnd
  obtain ⟨_, s3, hcv, h2⟩ := bind_ok h2
  obtain rfl : s = s3 := checkVaultModel_state hcv
  obtain ⟨w, s4, hw, h2⟩ := bind_ok h2
  obtain rfl : s = s4 := isWritable_state hw
  obtain ⟨_, s5, hreq, h2⟩ := bind_ok h2
  obtain ⟨-, hs5⟩ := require_ok hreq
  obtain rfl : s = s5 := hs5.symm
  obtain ⟨isSender, s6, his, h2⟩ := bind_ok h2
  obtain rfl : s = s6 := (pubkeyEq_ok his).1
  obtain ⟨signed, s7, hsign, h2⟩ := bind_ok h2
  obtain ⟨hsign_val, hs7⟩ := isSigner_ok hsign
  obtain rfl : s = s7 := hs7
  -- Now `h2 : settleModel vault sender sender op (isSender && signed) s = .ok () s'`,
  -- with `isSender`/`signed` computed in the initial state `s`.
  unfold settleModel at h2
  obtain ⟨now, s8, -, h2⟩ := bind_ok h2
  obtain ⟨releaseAt, s9, -, h2⟩ := bind_ok h2
  obtain ⟨amount, s10, -, h2⟩ := bind_ok h2
  obtain ⟨lam, s11, -, h2⟩ := bind_ok h2
  obtain ⟨p, s12, hpayout, -⟩ := bind_ok h2
  obtain ⟨r, sd⟩ := p
  obtain ⟨-, -, hcase⟩ := payoutStep_ok hpayout
  have hok : (isSender && signed) = true := by
    rcases hcase with hc | hc | hc
    · exact hc.2.1
    · rcases hop with hop | hop
      · exact absurd hop hc.1
      · rw [hop] at hc
        exact absurd hc.2.1 (by decide)
    · exact hc.2.2.2.1
  obtain ⟨his_true, hsign_true⟩ := Bool.and_eq_true_iff.mp hok
  have hsign_byte : s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 := by
    rw [hsign_val] at hsign_true
    simpa using hsign_true
  obtain ⟨hc0, hc1, hc2, hc3⟩ := (pubkeyEq_ok his).2 his_true
  exact ⟨hsign_byte, vault, hv, fun k hk => pubkey_bytes hc0 hc1 hc2 hc3 k hk⟩
