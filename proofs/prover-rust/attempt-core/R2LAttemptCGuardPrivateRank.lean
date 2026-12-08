import R2LAttemptCGuardTraversal
import GuardSufficiencySearch

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Ordered native rows, before identification with the issued model record. -/
def guardTraversalColumns (n limit : Usize) (vectors : Usize → Fin n.val → M31Exact) :
    Nat → Usize → List (Fin n.val → M31Exact)
  | 0,_ => []
  | fuel+1,row => if row < limit then
      vectors row :: guardTraversalColumns n limit vectors fuel (Usize.wrapping_add row 1#usize)
    else []

theorem guard_traversal_span_columns (n limit : Usize)
    (vectors : Usize → Fin n.val → M31Exact) (fuel : Nat) (row : Usize) :
    guardTraversalSpan n limit vectors fuel row =
      Submodule.span M31Exact {v | v ∈ guardTraversalColumns n limit vectors fuel row} := by
  induction fuel generalizing row with
  | zero => simp only [guardTraversalSpan,guardTraversalColumns,List.not_mem_nil,Set.setOf_false,
      Submodule.span_empty]
  | succ fuel ih =>
    by_cases inside : row < limit
    · rw [guardTraversalSpan,guardTraversalColumns,if_pos inside,if_pos inside,ih]
      have members : {v | v ∈ vectors row ::
          guardTraversalColumns n limit vectors fuel (Usize.wrapping_add row 1#usize)} =
          insert (vectors row) {v | v ∈ guardTraversalColumns n limit vectors fuel
            (Usize.wrapping_add row 1#usize)} := by ext v; simp only [Set.mem_setOf_eq,List.mem_cons,Set.mem_insert_iff]
      rw [members,Submodule.span_insert]
    · simp only [guardTraversalSpan,guardTraversalColumns,inside,ite_false,List.not_mem_nil,
        Set.setOf_false,Submodule.span_empty]

/-- The full emitted private-rank call returns the mathematical search rank
of its native balanced rows. The remaining B_early16 obligation identifies
these rows with the issued record; this theorem does not assume that binding. -/
theorem guard_private_rank_search (platform : I1.PlatformWord64) (raw : GuardRaw) (n : Usize)
    (limit : n.val ≤ 112)
    (canonical : ∀ r,r < 1024 → ∀ j,j < 112 → CanonM31 (raw[r]!)[j]!) :
    ∃ rank, prover.guard_private_rank raw n=ok rank ∧
      rank.val=(PTOP.EndLink.searchColumns
        (guardTraversalColumns n 1023#usize (guardPrivateVector raw n) 1023 0#usize)).rank := by
  obtain ⟨cb,eb,counted,empty⟩ := guard_initial_basis_invariants n
  obtain ⟨basis,success,cb1,eb1,count1,span1⟩ :=
    guard_private_loop_span platform raw n 0#usize guardInitialBasis limit canonical cb eb counted
  have loop := success
  rw [guard_private_loop_spec] at loop
  simp only [show (0#usize).val=0 from rfl,Nat.sub_zero] at loop span1
  have native : prover.guard_private_rank raw n=ok basis.rank := by
    rw [guard_private_rank_spec,loop,bind_ok]
  refine ⟨basis.rank,native,?_⟩
  rw [guard_basis_count_eq_dimension n basis eb1 count1,span1,empty,bot_sup_eq,
    guard_traversal_span_columns,PTOP.GuardSufficiencySearch.searchColumns_rank_eq]

#print axioms guard_traversal_span_columns
#print axioms guard_private_rank_search
end PTOP.R2L.C
end
