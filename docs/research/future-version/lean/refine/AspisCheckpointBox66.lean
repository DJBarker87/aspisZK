import contracts.AllocatorABICompilerSourceToELF_boxTryFrom66
import contracts.AllocatorABICompilerSourceToELF_intoBoxedSlice66

/-! The final boxed conversion used by the checkpoint lane decoder. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix66
open Aeneas Aeneas.Std AspisX2

theorem checkpoint_box66
    (boxRow : AspisContracts.AllocatorABICompilerSourceToELF.boxTryFrom66)
    (vecRow : AspisContracts.AllocatorABICompilerSourceToELF.intoBoxedSlice66)
    {T : Type} (v : alloc.vec.Vec T) (s : Slice T)
    (length8 : v.val.length = (8#usize).val)
    (boxed : alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = .ok s) :
    ∃ a : Array T 8#usize,
      BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 8#usize s = .ok (.Ok a) ∧
      a.val = v.val := by
  have hs := vecRow alloc.alloc.Global v s boxed
  obtain ⟨a, ha, hv⟩ := (boxRow 8#usize s).1 ((congrArg List.length hs).trans length8)
  exact ⟨a, ha, hv.trans hs⟩

#print axioms checkpoint_box66
end AspisRefine.BorrowFix66
end
