import AspisMasterCodec64
import AspisCheckpointEncodeChecks62

/-! Validator's false-checkpoint branch excludes a nonzero next sequence. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix64
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.BorrowFix60 AspisRefine.BorrowFix62
open AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts

theorem false_checkpoint_reject64
    (pool mint token deployment registry authority binding : Array U8 32#usize)
    (asset : U32) (bump : U8)
    (nonzero : ∀ bytes ∈ [pool,mint,token,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8)) :
    validate_master
      { MasterValue60 pool mint token deployment registry authority binding asset bump 1#u64
          (Array.repeat 8#usize 0#u64) with has_checkpoint := false } =
      .ok (.Err .InvalidMasterState) := by
  have hp := nonzero pool (by simp)
  have hm := nonzero mint (by simp)
  have ht := nonzero token (by simp)
  have hd := nonzero deployment (by simp)
  have hr := nonzero registry (by simp)
  have ha := nonzero authority (by simp)
  have hb := nonzero binding (by simp)
  have pol := policy_valid3 registry authority binding hr ha hb
  unfold policy3 at pol
  unfold validate_master MasterValue60
  simp only [nonzero_compare3 _ hp,nonzero_compare3 _ hm,nonzero_compare3 _ ht,
    nonzero_compare3 _ hd,pol,bind_ok,Bool.false_eq_true,ite_false,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,sequences_zero3]
  rfl

theorem false_checkpoint_no_encode64
    (pool mint token deployment registry authority binding : Array U8 32#usize)
    (asset : U32) (bump : U8)
    (nonzero : ∀ bytes ∈ [pool,mint,token,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8)) :
    ¬ ∃ image, encode_pool_v1_pair_forest_master_v1
      { MasterValue60 pool mint token deployment registry authority binding asset bump 1#u64
          (Array.repeat 8#usize 0#u64) with has_checkpoint := false } = .ok (.Ok image) := by
  rintro ⟨image,h⟩
  have hv := master_encode_valid62 _ image h
  rw [false_checkpoint_reject64 pool mint token deployment registry authority binding asset bump nonzero] at hv
  cases Result.ok_injective hv

theorem false_checkpoint_counterexample64 :
    ¬ ∃ image, encode_pool_v1_pair_forest_master_v1
      { MasterValue60 (Array.repeat 32#usize 1#u8) (Array.repeat 32#usize 1#u8)
          (Array.repeat 32#usize 1#u8) (Array.repeat 32#usize 1#u8)
          (Array.repeat 32#usize 1#u8) (Array.repeat 32#usize 1#u8)
          (Array.repeat 32#usize 1#u8) 1#u32 0#u8 1#u64
          (Array.repeat 8#usize 0#u64) with has_checkpoint := false } = .ok (.Ok image) := by
  apply false_checkpoint_no_encode64
  simp [Array.repeat]

#print axioms false_checkpoint_counterexample64
#print axioms false_checkpoint_reject64
#print axioms false_checkpoint_no_encode64
end AspisRefine.BorrowFix64
end
