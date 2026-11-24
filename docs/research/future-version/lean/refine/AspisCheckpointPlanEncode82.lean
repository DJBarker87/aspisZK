import AspisCheckpointPlanConcrete82
import AspisMasterImage64
import AspisPoolHashCheckpointEncode4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix82
open Aeneas Aeneas.Std AspisX2 AspisRefine.PoolHash59 AspisRefine.PoolHash60
open AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash4
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18
open AspisRefine.BorrowFix60 AspisRefine.BorrowFix64
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_plan_encode82
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (lanes : Array LaneState59 8#usize) (root : Array aspis_core.field.M31 8#usize) (cbump : U8)
    (nonzero : ∀ bytes ∈ [id.pool,id.asset_mint,id.token_program,id.deployment_domain,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (canonical : CanonicalWords11 root)
    (lane_master : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).master = id.pool)
    (lane_order : ∀ i : Fin 8, core.convert.num.FromUsizeU8.from (lanes.val[i.val]'(by simp)).lane_id =
      UScalar.ofNat i.val (by scalar_tac))
    (lane_bound : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).tree.next_leaf_index ≤ 1048576#u64) :
    ∃ plan mi ci,
      plan_pool_v1_pair_forest_checkpoint_v1 (masterValue3 id registry authority binding bump) lanes root cbump = .ok (.Ok plan) ∧
      encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi) ∧
      encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok ci) := by
  obtain ⟨plan, hp⟩ := checkpoint_plan_concrete82 id registry authority binding bump lanes root cbump nonzero
    (canonical_check root canonical) lane_master lane_order lane_bound
  obtain ⟨seq, hc, hl, _, _, _, nx, hn, hm⟩ := plan_value60 _ lanes root cbump plan hp
  have seqeq : seq = laneSequences82 lanes := by
    apply Aeneas.Std.Array.ext
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hi8 : i < 8 := by simpa using hi
      interval_cases i <;> simpa [laneSequences82, Array.make] using hl ⟨_, by omega⟩
  rw [seqeq] at hc hm
  have bounds : ∀ n ∈ (laneSequences82 lanes).val, n.val ≤ 1048576 := by
    intro n hn
    change n ∈ [(lanes.val[0]'(by simp)).tree.next_leaf_index, (lanes.val[1]'(by simp)).tree.next_leaf_index, (lanes.val[2]'(by simp)).tree.next_leaf_index, (lanes.val[3]'(by simp)).tree.next_leaf_index, (lanes.val[4]'(by simp)).tree.next_leaf_index, (lanes.val[5]'(by simp)).tree.next_leaf_index, (lanes.val[6]'(by simp)).tree.next_leaf_index, (lanes.val[7]'(by simp)).tree.next_leaf_index] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
    · subst n; have h := lane_bound ⟨0, by omega⟩; scalar_tac
    · subst n; have h := lane_bound ⟨1, by omega⟩; scalar_tac
    · subst n; have h := lane_bound ⟨2, by omega⟩; scalar_tac
    · subst n; have h := lane_bound ⟨3, by omega⟩; scalar_tac
    · subst n; have h := lane_bound ⟨4, by omega⟩; scalar_tac
    · subst n; have h := lane_bound ⟨5, by omega⟩; scalar_tac
    · subst n; have h := lane_bound ⟨6, by omega⟩; scalar_tac
    · subst n; have h := lane_bound ⟨7, by omega⟩; scalar_tac
  have add : U64.checked_add (0#u64) (1#u64) = some (1#u64) := by decide
  have nxone : nx = 1#u64 := by
    simp only [masterValue3, add, Option.some.injEq] at hn
    exact hn.symm
  subst nx
  have me := master_encode64 id.pool id.asset_mint id.token_program id.deployment_domain registry authority binding id.asset_id bump 1#u64 (laneSequences82 lanes) nonzero (by decide) bounds
  have ce := checkpoint_encode4 plan.checkpoint (by simpa [hc, masterValue3, NonzeroBytes18] using nonzero id.pool (by simp))
    (by simpa [hc, masterValue3, NonzeroBytes18] using nonzero id.deployment_domain (by simp)) (by simpa [hc] using canonical)
    (by simpa [hc] using bounds)
  have meplan : ∃ mi, encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi) := by
    refine ⟨masterImage64 (masterHead64 bindingBytes3 (identityBytes3 ⟨id.pool,id.asset_mint,id.token_program,id.asset_id,id.deployment_domain⟩) (policyBytes3 registry authority binding) bump 1#u64 true) (master_head_length64 _ _ _ _ _ _) (laneSequences82 lanes), ?_⟩
    simpa [hm, masterValue3, MasterValue60, policy3] using me
  obtain ⟨mi, hmi⟩ := meplan
  exact ⟨plan, mi, _, hp, hmi, ce⟩

#print axioms checkpoint_plan_encode82
end AspisRefine.BorrowFix82
end
