import AspisCheckpointEight73
import AspisCheckpointBox66

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix73
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix66
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_tail73
    (boxRow : AspisContracts.AllocatorABICompilerSourceToELF.boxTryFrom66)
    (vecRow : AspisContracts.AllocatorABICompilerSourceToELF.intoBoxedSlice66)
    (v : alloc.vec.Vec PoolV1PairForestLaneStateV1) (s : Slice PoolV1PairForestLaneStateV1)
    (length8 : v.val.length = (8#usize).val)
    (boxed : alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = .ok s) :
    ∃ a : Array PoolV1PairForestLaneStateV1 8#usize, a.val = v.val ∧
      (do
        let s ← alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v
        let r ← BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 8#usize s
        core.result.Result.map_err
          pair_forest.decode_checkpoint_lanes_box_v1.closure.Insts.CoreOpsFunctionFnOnceTupleBoxSlicePoolV1PairForestLaneStateV1ProgramError r ()) = .ok (.Ok a) := by
  obtain ⟨a, ha, hv⟩ := checkpoint_box66 boxRow vecRow v s length8 boxed
  refine ⟨a, hv, ?_⟩
  simp only [bind_tc_eq, boxed, bind_ok, ha, core.result.Result.map_err]

#print axioms checkpoint_tail73
end AspisRefine.BorrowFix73
end
