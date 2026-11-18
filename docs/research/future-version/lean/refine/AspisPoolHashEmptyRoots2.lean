import AspisPoolHashTreeParent2

/-! The installed X21 constant is literal data, not a recurrence evaluation.
Canonicality follows the list constructors; pair-table reads use a generic
canonical-node specification. No digest or tree parent is evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash2
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1

def NodeListCanon : List Digest12 → Prop
  | [] => True
  | node :: rest => CanonicalWords11 node ∧ NodeListCanon rest

theorem nodeListCanon_mem {nodes : List Digest12} (h : NodeListCanon nodes) :
    ∀ node ∈ nodes, CanonicalWords11 node := by
  induction nodes with
  | nil => simp
  | cons first rest ih =>
    intro node hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact ih h.2 node hm

 theorem empty_data_canonical : CanonicalNodes12 empty_roots.POOL_V1_EMPTY_ROOTS := by
  have data : NodeListCanon empty_roots.POOL_V1_EMPTY_ROOTS.val := by
    unfold empty_roots.POOL_V1_EMPTY_ROOTS
    change NodeListCanon [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_]
    repeat' constructor
    all_goals intro x hx
    all_goals change x ∈ [_,_,_,_,_,_,_,_] at hx
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    all_goals rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | decide | (unfold aspis_core.field.M31.ZERO; decide)
  exact nodeListCanon_mem data

@[step] theorem node_index {N : Usize} (nodes : Array Digest12 N) (i : Usize)
    (hc : CanonicalNodes12 nodes) (hi : i.val < N.val) :
    Array.index_usize nodes i ⦃ CanonicalWords11 ⦄ := by
  apply spec_mono (Array.index_usize_spec nodes i (by simpa using hi))
  intro node he
  apply hc node
  rw [he]
  exact List.getElem_mem _

 theorem empty_roots_spec : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS ⦃ CanonicalNodes12 ⦄ := by
  have hc := empty_data_canonical
  unfold empty_roots.POOL_V1_PAIR_EMPTY_ROOTS
  step*
  intro node hn
  change node ∈ [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | assumption
    | (intro x hx
       change x ∈ [_,_,_,_,_,_,_,_] at hx
       simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
       rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

 theorem empty_roots_success : EmptyRootsGoal12 := spec_result empty_roots_spec

#print axioms empty_data_canonical
#print axioms node_index
#print axioms empty_roots_spec
#print axioms empty_roots_success
end AspisRefine.PoolHash2
end
