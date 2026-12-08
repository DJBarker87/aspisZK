import I3MapSpecializations
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem map_pointwise_internal (platform : I1.PlatformWord64) (row : StdArrayMapPointwise19) : StdArrayMapInternal19 := by
  refine ⟨?_,?_,?_⟩
  · intro input output success k
    have h := row _ aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS input
      (fun a => Array.index_usize input a) (by intro a; simp only [aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31, aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,lift,bind_ok]) output success k
    have e := I2.index_read _ _ _ h
    rcases platform with hbits | hbits <;> fin_cases k <;> simpa [aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS,Array.getElem!_Nat_eq,Array.make_val,Usize.size,Usize.numBits,hbits] using e
  · intro output success k
    have h := row _ aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS ()
      (fun a => Array.index_usize aspis_statement.poseidon2.INTERNAL
        (Usize.wrapping_mul 2#usize (Usize.wrapping_sub a 2#usize)))
      (by intro a; simp only [aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31, aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut,lift,bind_ok]) output success k
    have e := I2.index_read _ _ _ h
    rcases platform with hbits | hbits <;> fin_cases k <;> simpa [aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS,Array.getElem!_Nat_eq,Array.make_val,Usize.size,Usize.numBits,hbits] using e
  · intro output success k
    have h := row _ aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS ()
      (fun a => Array.index_usize aspis_statement.poseidon2.INTERNAL
        (Usize.wrapping_add (Usize.wrapping_mul 2#usize (Usize.wrapping_sub a 2#usize)) 1#usize))
      (by intro a; simp only [aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31, aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut,lift,bind_ok]) output success k
    have e := I2.index_read _ _ _ h
    rcases platform with hbits | hbits <;> fin_cases k <;> simpa [aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS,Array.getElem!_Nat_eq,Array.make_val,Usize.size,Usize.numBits,hbits] using e

#print axioms map_pointwise_internal
end I3
