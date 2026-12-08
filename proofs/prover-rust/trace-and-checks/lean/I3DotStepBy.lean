import I3DotIterator
namespace I3
open Aeneas Aeneas.Std Result ProverAspis

def dotStepIter (start : Usize) : core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize) :=
  { iter := { start, «end» := 7#usize }, step_by := 4#usize }

theorem dot_step_init : core.iter.traits.iterator.Iterator.step_by.trait_default
    (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
    { start := 0#usize, «end» := 7#usize } 4#usize=ok (dotStepIter 0#usize) := rfl

theorem dot_step_zero (platform : I1.PlatformWord64) : core.iter.adapters.step_by.IteratorStepBy.next
    (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
    (dotStepIter 0#usize)=ok (some 0#usize,dotStepIter 4#usize) := by
  rcases platform with hbits | hbits <;>
    simp [core.iter.adapters.step_by.IteratorStepBy.next,core.iter.adapters.step_by.skipN,
      core.iter.range.IteratorRange.next,core.iter.range.StepUsize,core.iter.range.UScalarStep,
      core.iter.range.UScalarStep.forward_checked,core.cmp.impls.PartialOrdUsize.lt,dotStepIter,UScalar.max,UScalarTy.Usize_numBits_eq,hbits]

theorem dot_step_four (platform : I1.PlatformWord64) : core.iter.adapters.step_by.IteratorStepBy.next
    (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
    (dotStepIter 4#usize)=ok (some 4#usize,dotStepIter 7#usize) := by
  rcases platform with hbits | hbits <;>
    simp [core.iter.adapters.step_by.IteratorStepBy.next,core.iter.adapters.step_by.skipN,
      core.iter.range.IteratorRange.next,core.iter.range.StepUsize,core.iter.range.UScalarStep,
      core.iter.range.UScalarStep.forward_checked,core.cmp.impls.PartialOrdUsize.lt,dotStepIter,UScalar.max,UScalarTy.Usize_numBits_eq,hbits]

theorem dot_step_seven (platform : I1.PlatformWord64) : core.iter.adapters.step_by.IteratorStepBy.next
    (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
    (dotStepIter 7#usize)=ok (none,dotStepIter 7#usize) := by
  rcases platform with hbits | hbits <;>
    simp [core.iter.adapters.step_by.IteratorStepBy.next,core.iter.range.IteratorRange.next,
      core.iter.range.StepUsize,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,dotStepIter,UScalar.max,UScalarTy.Usize_numBits_eq,hbits]

#print axioms dot_step_zero
#print axioms dot_step_four
end I3
