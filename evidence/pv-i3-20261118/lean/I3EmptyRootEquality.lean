import I3EmptyRootMap
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem array_eq_of_reads {T : Type} [Inhabited T] {n : Usize} (a b : Array T n)
    (h : ∀ i : Fin n.val, a[i.val]! =b[i.val]!) : a=b := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · rw [a.property,b.property]
  · intro i ha hb
    have e := h ⟨i,by rw [←a.property]; exact ha⟩
    simpa only [Array.getElem!_Nat_eq,getElem!_pos a.val i ha,getElem!_pos b.val i hb] using e

theorem empty_root_eq (row : StdArrayMapPointwise19) (level : Usize)
    (output : Array aspis_core.field.M31 8#usize)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root level=ok output) :
    output=publicEmptyTable[level.val]! :=
  array_eq_of_reads _ _ (empty_root_readback row level output success).2

#print axioms array_eq_of_reads
#print axioms empty_root_eq
end I3
