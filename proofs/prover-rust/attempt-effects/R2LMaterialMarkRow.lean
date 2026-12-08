import R2LMaterialWalk

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A checked row read and checked write, including out-of-range row failure. -/
def markRow (rows : Slice U16) (active : Aeneas.Std.Array Bool 1024#usize)
    (index : Usize) : Result (Aeneas.Std.Array Bool 1024#usize) := do
  let row ← Slice.index_usize rows index
  Aeneas.Std.Array.update active (core.convert.num.FromUsizeU16.from row) true

theorem active_rows_body (rows : Slice U16)
    (active : Aeneas.Std.Array Bool 1024#usize) (index : Usize) :
    active_rows_loop.body rows active index = walkBody (markRow rows) (Slice.len rows) active index := by
  unfold active_rows_loop.body walkBody markRow
  by_cases h : index < Slice.len rows
  all_goals simp only [h, ite_true, ite_false, lift, bind_tc_eq, bind_ok, Aeneas.Std.bind_assoc]

#print axioms active_rows_body
end PTOP.R2L.Material
end
