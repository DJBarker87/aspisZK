import SourceBase

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result

/-- Native range iteration on the five-digit row-permutation loop. -/
theorem range_next_small (word64 : PlatformWord64) (k stop : Usize)
    (hk : k.val < stop.val) (hs : stop.val ≤ 5) :
    ∃ next, next.val = k.val+1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize
        { start := k, «end» := stop } =
          ok (some k,{ start := next, «end» := stop }) := by
  have hbound : k.val+1 ≤ UScalar.max .Usize := by scalar_tac
  let next := Usize.ofNatCore (k.val+1) (by scalar_tac)
  refine ⟨next,by simp [next],?_⟩
  have hlt : k < stop := by scalar_tac
  have h1 : (1#usize).val = 1 := by scalar_tac
  have hmax : k.val < UScalar.max .Usize := by scalar_tac
  simp [core.iter.range.IteratorRange.next,core.iter.range.StepUsize,
    core.iter.range.UScalarStep,core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt,hk,h1,hbound,hmax,next]
  apply UScalar.eq_of_val_eq
  simp

theorem range_next_done (k stop : Usize) (hk : ¬ k < stop) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := k, «end» := stop } = ok (none,{ start := k, «end» := stop }) := by
  have hknat : ¬ k.val < stop.val := by simpa only [UScalar.lt_equiv] using hk
  simp [core.iter.range.IteratorRange.next,core.iter.range.StepUsize,
    core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,hknat]

#print axioms range_next_small
#print axioms range_next_done
end PVSim.SourceGuard
