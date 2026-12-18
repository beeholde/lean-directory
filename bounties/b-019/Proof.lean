import LeanBunker.Action
open LeanSVM
theorem takeOpt_spec (p len off size : UInt64) (s s' : SvmState)
    (b : Bool) (vo no : UInt64)
    (h : LeanBunker.Action.takeOpt p len off size s = .ok (b, vo, no) s') :
    s.readU8 (p + off) = (if b then 1 else 0) ∧
    no = off + 1 + (if b then size else 0) ∧ s' = s := by
  unfold LeanBunker.Action.takeOpt at h
  dsimp only [SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, loadU8, rawLoadU8, Bind.bind, Functor.map] at h
  repeat' split at *
  all_goals simp_all [SolanaM.pure, SolanaM.fail, SolanaM.bind, beq_iff_eq]

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  unfold LeanBunker.Action.decode at h
  dsimp only [SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
    loadU8, loadU64, rawLoadU8, rawLoadU64, Bind.bind, Functor.map] at h
  repeat' split at h
  all_goals
    simp_all [SolanaM.pure, SolanaM.fail, SolanaM.bind, beq_iff_eq,
      LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN,
      LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN,
      LeanBunker.RAW_PUBKEY_LEN, rawLoadU8, rawLoadU64, Pure.pure]
  all_goals try (obtain ⟨rfl, -⟩ := h)
  all_goals try simp [LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
    LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
    LeanBunker.Action.TAG_SET_THRESHOLD]
  repeat' split at h
  all_goals simp_all [SolanaM.pure, SolanaM.fail, SolanaM.bind, rawLoadU64, Pure.pure,
    LeanBunker.Action.TAG_SET_LOCKUP]
  all_goals
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq4 _ _ _ heq3 heq2 heq1 heq _ _ _
  all_goals
    have spec1 := takeOpt_spec p len 33 8 _ _ _ _ _ (by simpa using heq3)
    have spec2 := takeOpt_spec p len _ 8 _ _ _ _ _ (by simpa using heq2)
    have spec3 := takeOpt_spec p len _ 32 _ _ _ _ _ (by simpa using heq1)
    split at heq
    · obtain ⟨rfl, -⟩ := h
      first
        | (simp_all [SolanaM.pure, SolanaM.fail]; done)
        | (simp_all [SolanaM.pure, SolanaM.fail]
           have t2 := takeOpt_spec p _ _ 8 _ _ _ _ _ (by simpa using heq2)
           have t3 := takeOpt_spec p _ _ 32 _ _ _ _ _ (by simpa using heq1)
           simp_all [UInt64.add_assoc])
    · simp_all [SolanaM.pure, SolanaM.fail]
