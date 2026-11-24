import AspisWithdrawOwner60
import AspisPoolHashMasterShape3

/-! Validation of the checkpointed master at the withdrawal's parameter values. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix61
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix60 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_master_valid61
    (pool mint token deployment registry authority binding : Array U8 32#usize)
    (asset : U32) (bump : U8) (nx : U64) (last : Array U64 8#usize)
    (nonzero : ∀ bytes ∈ [pool,mint,token,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (nxNZ : nx ≠ 0#u64) (bounded : ∀ n ∈ last.val, n.val ≤ 1048576) :
    validate_master (MasterValue60 pool mint token deployment registry authority binding asset bump nx last) = .ok (.Ok ()) := by
  have hp := nonzero pool (by simp)
  have hm := nonzero mint (by simp)
  have ht := nonzero token (by simp)
  have hd := nonzero deployment (by simp)
  have hr := nonzero registry (by simp)
  have ha := nonzero authority (by simp)
  have hb := nonzero binding (by simp)
  have policy := policy_valid3 registry authority binding hr ha hb
  unfold policy3 at policy
  obtain ⟨_, scan, rfl⟩ := spec_result (sequences_loop3 last bounded 0#usize (by scalar_tac))
  have hscan : any_lane_sequence_above_capacity last = .ok false := scan
  unfold validate_master MasterValue60
  simp only [nonzero_compare3 _ hp,nonzero_compare3 _ hm,nonzero_compare3 _ ht,
    nonzero_compare3 _ hd,policy,bind_ok,Bool.false_eq_true,ite_false,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,hscan,nxNZ,ite_true,ite_false]

#print axioms checkpoint_master_valid61
end AspisRefine.BorrowFix61
end
