import R2LMaterialWord

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- The signed range used by the emitted rejection loop has no overflow or
external callback on its invariant 0 <= start <= 16. -/
theorem range16_next (it : core.ops.range.Range I32)
    (hlo : 0 ≤ it.start.val) (hhi : it.start.val ≤ 16) (hend : it.end = 16#i32) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 it =
      if h : it.start.val < 16 then
        ok (some it.start, ⟨IScalar.ofIntCore (it.start.val + 1)
          (by change -2147483648 ≤ _ ∧ _ < 2147483648; omega), 16#i32⟩)
      else ok (none, it) := by
  have hmax : it.start.val < I32.max := by scalar_tac
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepI32,
    core.iter.range.IScalarStep, core.iter.range.IScalarStep.forward_checked,
    hend, hmax, core.cmp.PartialOrdI32, core.cmp.impls.PartialOrdI32.lt, core.clone.CloneI32, IScalar.lt_equiv]
  split_ifs <;> rfl

#print axioms range16_next
end PTOP.R2L.Material
end
