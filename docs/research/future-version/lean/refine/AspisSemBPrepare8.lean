import AspisSemBPowers
import contracts.CoreArraySliceOps_arrayMap
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

theorem semB_array8_eta {α : Type} (a : Array α 8#usize) :
    a=Array.make 8#usize [arrayAt a ⟨0,by scalar_tac⟩,arrayAt a ⟨1,by scalar_tac⟩,arrayAt a ⟨2,by scalar_tac⟩,arrayAt a ⟨3,by scalar_tac⟩,arrayAt a ⟨4,by scalar_tac⟩,arrayAt a ⟨5,by scalar_tac⟩,arrayAt a ⟨6,by scalar_tac⟩,arrayAt a ⟨7,by scalar_tac⟩] := by
  apply Aeneas.Std.Array.ext _ _
  apply List.ext_getElem
  · simp only [Array.make,Array.from_val,List.length_cons,List.length_nil]
    exact a.property
  · intro i hi hj
    have hb : i<8 := by have hlen : a.val.length=8 := a.property; omega
    interval_cases i <;> rfl

/-- The actual external map prepares the ordered eight canonical powers. -/
theorem semB_prepare8 (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (a : Array aspis_core.field.QM31 8#usize) (ha : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ p, core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier
        a aspis_core.field.PreparedQm31Multiplier.new=.ok p ∧
      (∀ j, PreparedInv (arrayAt p j) (arrayAt a j)) := by
  letI : NeZero (8#usize).val := ⟨by decide⟩
  obtain ⟨p0,h0,c0⟩ := prepared_new_invariant (arrayAt a ⟨0,by scalar_tac⟩) (ha _)
  obtain ⟨p1,h1,c1⟩ := prepared_new_invariant (arrayAt a ⟨1,by scalar_tac⟩) (ha _)
  obtain ⟨p2,h2,c2⟩ := prepared_new_invariant (arrayAt a ⟨2,by scalar_tac⟩) (ha _)
  obtain ⟨p3,h3,c3⟩ := prepared_new_invariant (arrayAt a ⟨3,by scalar_tac⟩) (ha _)
  obtain ⟨p4,h4,c4⟩ := prepared_new_invariant (arrayAt a ⟨4,by scalar_tac⟩) (ha _)
  obtain ⟨p5,h5,c5⟩ := prepared_new_invariant (arrayAt a ⟨5,by scalar_tac⟩) (ha _)
  obtain ⟨p6,h6,c6⟩ := prepared_new_invariant (arrayAt a ⟨6,by scalar_tac⟩) (ha _)
  obtain ⟨p7,h7,c7⟩ := prepared_new_invariant (arrayAt a ⟨7,by scalar_tac⟩) (ha _)
  have h0' : aspis_core.field.PreparedQm31Multiplier.new (arrayAt a 0)=.ok p0 := h0
  have h1' : aspis_core.field.PreparedQm31Multiplier.new (arrayAt a 1)=.ok p1 := h1
  let p := Array.make 8#usize [p0,p1,p2,p3,p4,p5,p6,p7]
  have hm := contract P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier a
    aspis_core.field.PreparedQm31Multiplier.new
  have rhs : AspisContracts.CoreArraySliceOps.mapList
      P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier a.val
      aspis_core.field.PreparedQm31Multiplier.new=.ok ([p0,p1,p2,p3,p4,p5,p6,p7],aspis_core.field.PreparedQm31Multiplier.new) := by
    conv_lhs => arg 2; rw [semB_array8_eta a]
    simp [Array.make,Array.from_val,AspisContracts.CoreArraySliceOps.mapList,
      P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier,
      P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier.call_mut,
      h0',h1',h0,h1,h2,h3,h4,h5,h6,h7,bind_ok]
  rw [rhs] at hm
  simp only [uncurry,bind_ok] at hm
  have exec : core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier
      a aspis_core.field.PreparedQm31Multiplier.new=.ok p := by
    cases he : core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier
        a aspis_core.field.PreparedQm31Multiplier.new with
    | ret arr =>
      simp [he,bind_tc_eq] at hm
      congr 1; apply Aeneas.Std.Array.ext _ _; exact hm
    | vis e k => simp [he] at hm
    | div => simp [he] at hm
  refine ⟨p,exec,?_⟩
  intro j
  have hj : j.val<8 := j.isLt
  generalize hv : j.val=k at *
  interval_cases k <;> simp only [p,arrayAt,Array.make,Array.from_val,hv,
    List.getElem_cons_zero,List.getElem_cons_succ] <;>
    first | exact c0 | exact c1 | exact c2 | exact c3 | exact c4 | exact c5 | exact c6 | exact c7

#print axioms semB_array8_eta
#print axioms semB_prepare8
end AspisRefine.Semantic
