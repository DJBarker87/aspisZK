import AspisCheckpointRunPlan59

/-! Round 59, part 2e. What the emitted plan stores in the checkpoint value and in the next master, field by field.

`plan_value59`: from `plan_pool_v1_pair_forest_checkpoint_v1 mv lanes G bump = .ok (.Ok plan)` (the master `mv`, the eight decoded lane states `lanes`, the global root `G`): the stored checkpoint value is
`bump, mv.identity.pool, mv.identity.deployment_domain, mv.next_checkpoint_sequence, G, laneSeq` where `laneSeq[i]` is the `tree.next_leaf_index` of lane `i` (`lane_seq_val59`: the value returned by
`checkpoint_lane_sequence_v1`), and the next master is `mv` with `has_checkpoint := true`, `last_checkpoint_lane_sequences := laneSeq` and `next_checkpoint_sequence` the successor. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash59
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash57

theorem read59 {α : Type} (a : Array α 8#usize) (i : Nat) (bound : i < 8) :
    Array.index_usize a (UScalar.ofNat i (by scalar_tac)) = .ok (a.val[i]'(by simp; omega)) := by
  obtain ⟨_, he, rfl⟩ := spec_result (Array.index_usize_spec a (UScalar.ofNat i (by scalar_tac)) (by
    simp only [Array.length, Array.length_eq]; simp; omega))
  simpa using he

theorem lane_seq_val59 (lane : LaneState59) (j : Usize) (pool : Array U8 32#usize) (s : U64)
    (h : aspis_statement.pool_v1.pair_forest_accounts.checkpoint_lane_sequence_v1 lane j pool = .ok (.Ok s)) :
    s = lane.tree.next_leaf_index := by
  unfold aspis_statement.pool_v1.pair_forest_accounts.checkpoint_lane_sequence_v1 at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  · simp at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  · simp at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  · simp at h
  have := Result.ok_injective h
  injection this with this
  exact this.symm


theorem plan_value59
    (mv : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1) (lanes : Array LaneState59 8#usize)
    (G : Digest12) (bump : U8)
    (plan : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointPlanV1)
    (h : aspis_statement.pool_v1.pair_forest_accounts.plan_pool_v1_pair_forest_checkpoint_v1 mv lanes G bump = .ok (.Ok plan)) :
    ∃ laneSeq : Array U64 8#usize,
      plan.checkpoint = ⟨bump, mv.identity.pool, mv.identity.deployment_domain, mv.next_checkpoint_sequence, G, laneSeq⟩ ∧
      (∀ i : Fin 8, laneSeq.val[i.val]'(by simp) = (lanes.val[i.val]'(by simp)).tree.next_leaf_index) ∧
      plan.next_master.has_checkpoint = true ∧ plan.next_master.last_checkpoint_lane_sequences = laneSeq ∧
      plan.next_master.identity = mv.identity := by
  unfold aspis_statement.pool_v1.pair_forest_accounts.plan_pool_v1_pair_forest_checkpoint_v1 at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  swap
  · exact absurd h (from_residual_not_ok57 _ _ _)
  split at h
  · simp at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  swap
  · simp at h
  obtain ⟨l0, hl0, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨q0, hq0, h⟩ := bind_ok_inv59 _ _ _ h
  cases q0 with
  | Err err => simp at h
  | Ok s0 =>
  obtain ⟨l1, hl1, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨q1, hq1, h⟩ := bind_ok_inv59 _ _ _ h
  cases q1 with
  | Err err => simp at h
  | Ok s1 =>
  obtain ⟨l2, hl2, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨q2, hq2, h⟩ := bind_ok_inv59 _ _ _ h
  cases q2 with
  | Err err => simp at h
  | Ok s2 =>
  obtain ⟨l3, hl3, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨q3, hq3, h⟩ := bind_ok_inv59 _ _ _ h
  cases q3 with
  | Err err => simp at h
  | Ok s3 =>
  obtain ⟨l4, hl4, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨q4, hq4, h⟩ := bind_ok_inv59 _ _ _ h
  cases q4 with
  | Err err => simp at h
  | Ok s4 =>
  obtain ⟨l5, hl5, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨q5, hq5, h⟩ := bind_ok_inv59 _ _ _ h
  cases q5 with
  | Err err => simp at h
  | Ok s5 =>
  obtain ⟨l6, hl6, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨q6, hq6, h⟩ := bind_ok_inv59 _ _ _ h
  cases q6 with
  | Err err => simp at h
  | Ok s6 =>
  obtain ⟨l7, hl7, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨q7, hq7, h⟩ := bind_ok_inv59 _ _ _ h
  cases q7 with
  | Err err => simp at h
  | Ok s7 =>
  have e0 : l0 = lanes.val[0]'(by simp) := by
    have r := read59 lanes 0 (by omega)
    simp only [UScalar.ofNat] at r
    rw [r] at hl0
    exact (Result.ok_injective hl0).symm
  have v0 := lane_seq_val59 _ _ _ _ hq0
  rw [e0] at v0
  have e1 : l1 = lanes.val[1]'(by simp) := by
    have r := read59 lanes 1 (by omega)
    simp only [UScalar.ofNat] at r
    rw [r] at hl1
    exact (Result.ok_injective hl1).symm
  have v1 := lane_seq_val59 _ _ _ _ hq1
  rw [e1] at v1
  have e2 : l2 = lanes.val[2]'(by simp) := by
    have r := read59 lanes 2 (by omega)
    simp only [UScalar.ofNat] at r
    rw [r] at hl2
    exact (Result.ok_injective hl2).symm
  have v2 := lane_seq_val59 _ _ _ _ hq2
  rw [e2] at v2
  have e3 : l3 = lanes.val[3]'(by simp) := by
    have r := read59 lanes 3 (by omega)
    simp only [UScalar.ofNat] at r
    rw [r] at hl3
    exact (Result.ok_injective hl3).symm
  have v3 := lane_seq_val59 _ _ _ _ hq3
  rw [e3] at v3
  have e4 : l4 = lanes.val[4]'(by simp) := by
    have r := read59 lanes 4 (by omega)
    simp only [UScalar.ofNat] at r
    rw [r] at hl4
    exact (Result.ok_injective hl4).symm
  have v4 := lane_seq_val59 _ _ _ _ hq4
  rw [e4] at v4
  have e5 : l5 = lanes.val[5]'(by simp) := by
    have r := read59 lanes 5 (by omega)
    simp only [UScalar.ofNat] at r
    rw [r] at hl5
    exact (Result.ok_injective hl5).symm
  have v5 := lane_seq_val59 _ _ _ _ hq5
  rw [e5] at v5
  have e6 : l6 = lanes.val[6]'(by simp) := by
    have r := read59 lanes 6 (by omega)
    simp only [UScalar.ofNat] at r
    rw [r] at hl6
    exact (Result.ok_injective hl6).symm
  have v6 := lane_seq_val59 _ _ _ _ hq6
  rw [e6] at v6
  have e7 : l7 = lanes.val[7]'(by simp) := by
    have r := read59 lanes 7 (by omega)
    simp only [UScalar.ofNat] at r
    rw [r] at hl7
    exact (Result.ok_injective hl7).symm
  have v7 := lane_seq_val59 _ _ _ _ hq7
  rw [e7] at v7
  have key : ∀ i : Fin 8, (Array.make 8#usize [s0, s1, s2, s3, s4, s5, s6, s7]).val[i.val]'(by simp) =
      (lanes.val[i.val]'(by simp)).tree.next_leaf_index := by
    intro i
    fin_cases i
    · simpa [Array.make] using v0
    · simpa [Array.make] using v1
    · simpa [Array.make] using v2
    · simpa [Array.make] using v3
    · simpa [Array.make] using v4
    · simpa [Array.make] using v5
    · simpa [Array.make] using v6
    · simpa [Array.make] using v7
  change (if mv.has_checkpoint = true then _ else _) = _ at h
  split at h
  · rename_i hc
    obtain ⟨progress, hprog, h⟩ := bind_ok_inv59 _ _ _ h
    split at h
    · simp at h
    split at h
    · simp at h
    obtain ⟨o, ho, h⟩ := bind_ok_inv59 _ _ _ h
    cases o with
    | none => simp at h
    | some value =>
    obtain ⟨r9, hr9, h⟩ := bind_ok_inv59 _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv59 _ _ _ h
    split at h
    swap
    · exact absurd h (from_residual_not_ok57 _ _ _)
    have he := Result.ok_injective h
    injection he with he
    subst he
    exact ⟨_, rfl, key, hc, rfl, rfl⟩
  · obtain ⟨o, ho, h⟩ := bind_ok_inv59 _ _ _ h
    cases o with
    | none => simp at h
    | some value =>
    obtain ⟨r9, hr9, h⟩ := bind_ok_inv59 _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv59 _ _ _ h
    split at h
    swap
    · exact absurd h (from_residual_not_ok57 _ _ _)
    have he := Result.ok_injective h
    injection he with he
    subst he
    exact ⟨_, rfl, key, rfl, rfl, rfl⟩

#print axioms plan_value59

#print axioms lane_seq_val59
end AspisRefine.PoolHash59
end
