import LeanMultisig.Model.Proofs

open LeanMultisig.Model

private theorem approve_mem_approved
    (m : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalApprove m p member now = .ok p') :
    ∀ k ∈ p'.approved, k = member ∨ k ∈ p.approved := by
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro k hk
      exact (LeanMultisig.Model.Proofs.mem_insertKeySorted member k p.approved).mp hk
  | _ => rw [hst] at h; cases h

private theorem reject_mem_approved
    (m : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalReject m p member now = .ok p') :
    ∀ k ∈ p'.approved, k ∈ p.approved := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro k hk
      exact LeanMultisig.Model.Proofs.mem_removeKey_imp member k p.approved hk
  | _ => rw [hst] at h; cases h

private theorem reject_not_approved
    (m : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalReject m p member now = .ok p') :
    ∀ ts : Int, p'.status ≠ .approved ts := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro ts happ
      dsimp only at happ
      split at happ
      · cases happ
      · cases happ
  | _ => rw [hst] at h; cases h

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  -- Invariant maintained by every successful vote step.
  have key : ∀ (vs : List (Bool × Pubkey × Int)) (q r : Proposal),
      q.approved.Nodup ∧ q.rejected.Nodup ∧
        (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
        (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t : Int, q.status = .approved t → ms.threshold ≤ q.approved.length) →
      vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
          if v.1 then proposalApprove ms q v.2.1 v.2.2
          else proposalReject ms q v.2.1 v.2.2) q = .ok r →
      ∀ t : Int, r.status = .approved t →
      r.approved.Nodup ∧ (∀ k ∈ r.approved, ms.memberHasPermission k .vote = true) ∧
        ms.threshold ≤ r.approved.length := by
    intro vs
    induction vs with
    | nil =>
        intro q r hinv hrun t happ
        simp only [List.foldlM_nil] at hrun
        cases hrun
        exact ⟨hinv.1, hinv.2.2.2.1, hinv.2.2.2.2 t happ⟩
    | cons v vs ih =>
        intro q r hinv hrun t happ
        obtain ⟨hndA, hndR, hdisj, hperm, hthr⟩ := hinv
        rw [List.foldlM_cons] at hrun
        by_cases hv : v.1 = true
        · have hstep_if : (if v.1 then proposalApprove ms q v.2.1 v.2.2
              else proposalReject ms q v.2.1 v.2.2)
              = proposalApprove ms q v.2.1 v.2.2 := by simp [hv]
          rw [hstep_if] at hrun
          cases hstep : proposalApprove ms q v.2.1 v.2.2 with
          | error e =>
              rw [hstep] at hrun
              cases hrun
          | ok q' =>
              rw [hstep] at hrun
              dsimp only [bind, Except.bind] at hrun
              obtain ⟨hndA', hndR', hdisj'⟩ :=
                LeanMultisig.Model.Proofs.proposalApprove_preserves_disjoint_and_nodup
                  ms q q' v.2.1 v.2.2 hndA hndR hdisj hstep
              have hmem_perm : ms.memberHasPermission v.2.1 .vote = true :=
                (LeanMultisig.Model.Proofs.proposalApprove_requires_vote
                  ms q q' v.2.1 v.2.2 hstep).2
              refine ih q' r ⟨hndA', hndR', hdisj', ?_, ?_⟩ hrun t happ
              · intro k hk
                rcases approve_mem_approved ms q q' v.2.1 v.2.2 hstep k hk with rfl | hkq
                · exact hmem_perm
                · exact hperm k hkq
              · intro t' happ'
                exact LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold
                  ms q q' v.2.1 v.2.2 t' hstep happ'
        · have hvf : v.1 = false := by cases h : v.1 <;> simp_all
          have hstep_if : (if v.1 then proposalApprove ms q v.2.1 v.2.2
              else proposalReject ms q v.2.1 v.2.2)
              = proposalReject ms q v.2.1 v.2.2 := by simp [hvf]
          rw [hstep_if] at hrun
          cases hstep : proposalReject ms q v.2.1 v.2.2 with
          | error e =>
              rw [hstep] at hrun
              cases hrun
          | ok q' =>
              rw [hstep] at hrun
              dsimp only [bind, Except.bind] at hrun
              obtain ⟨hndA', hndR', hdisj'⟩ :=
                LeanMultisig.Model.Proofs.proposalReject_preserves_disjoint_and_nodup
                  ms q q' v.2.1 v.2.2 hndA hndR hdisj hstep
              refine ih q' r ⟨hndA', hndR', hdisj', ?_, ?_⟩ hrun t happ
              · intro k hk
                exact hperm k (reject_mem_approved ms q q' v.2.1 v.2.2 hstep k hk)
              · intro t' happ'
                exact absurd happ' (reject_not_approved ms q q' v.2.1 v.2.2 hstep t')
  -- The freshly created (non-draft) proposal satisfies the invariant.
  have hinv0 : p0.approved.Nodup ∧ p0.rejected.Nodup ∧
      (∀ k, k ∈ p0.approved → k ∉ p0.rejected) ∧
      (∀ k ∈ p0.approved, ms.memberHasPermission k .vote = true) ∧
      (∀ t : Int, p0.status = .approved t → ms.threshold ≤ p0.approved.length) := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro t happ0
    simp at happ0
  exact key votes p0 p hinv0 hrun ts happ
