import AspisGeometryNoWrap

namespace AspisRefine.Final
open Aeneas Aeneas.Std AspisX1

/-- A successful total WP exposes a returned value, not just its postcondition. -/
theorem result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a, rfl, by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

theorem range_next_some (r : core.ops.range.Range Usize)
    (h : r.start.val < r.end.val) :
    ∃ r', core.iter.range.IteratorRange.next core.iter.range.StepUsize r =
      .ok (some r.start, r') ∧ r'.start.val = r.start.val + 1 ∧ r'.end = r.end := by
  have hs := core.iter.range.IteratorRange.next_UScalar_some_spec
    (ty := UScalarTy.Usize)
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro x; rfl) (by intro a b; rfl) r h
  obtain ⟨⟨o,r'⟩,hr,ho,hstart,hend⟩ := result_of_spec _ _ hs
  subst o
  exact ⟨r',hr,hstart,hend⟩

theorem range_next_none (r : core.ops.range.Range Usize)
    (h : r.end.val ≤ r.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize r = .ok (none,r) := by
  have hs := core.iter.range.IteratorRange.next_UScalar_none_spec
    (ty := UScalarTy.Usize)
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro a b; rfl) r h
  obtain ⟨⟨o,r'⟩,hr,ho,he⟩ := result_of_spec _ _ hs
  subst o
  subst r'
  exact hr


#print axioms range_next_some
#print axioms range_next_none
end AspisRefine.Final
