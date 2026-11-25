import CompilerRowInactive26f
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
set_option backward.isDefEq.respectTransparency false

/-- ADOPTED client std row (owner, 16 November 2026, same record and decision as the sort_unstable / dedup rows;
client-new-rows.md, section alloc::vec::{alloc::vec::Vec<T>}::as_slice): the slice of the vector's elements, same
order and length; total.  Stated at `QM31`, the only instantiation `build_with_helper_mode` uses. -/
def StdVecAsSliceQM31Adopted16Nov : Prop :=
  ∀ v : alloc.vec.Vec aspis_core.field.QM31, ∃ s, alloc.vec.Vec.as_slice alloc.alloc.Global v = ok s ∧ s.val = v.val

#check @alloc.vec.Vec.as_slice
#check @alloc.vec.Vec.deref_mut
#print alloc.vec.Vec
#check @host_semantic.build_with_helper_mode
#check @host_semantic.noncanonical_inputs
#print host_semantic.noncanonical_inputs
#print host_semantic.BuiltSemantics
#check @I1.bind_returns
#print lift
end I3
