import I3InternalSumArrays
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem u64_shift_small (x : U64) (s : U32) (hx : x.val<2^32) (hs : s.val≤16) :
    (U64.wrapping_shl x s).val=x.val*2^s.val := by
  have hmod : s.val%64=s.val := Nat.mod_eq_of_lt (by omega)
  have hp : 2^s.val≤65536 := by
    calc
      _ ≤ 2^16 := Nat.pow_le_pow_right (by decide) hs
      _ = _ := rfl
  have hb : x.val*2^s.val<2^64 := by nlinarith
  change (x.bv <<< (s.val%64)).toNat=x.val*2^s.val
  rw [hmod,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt hb

theorem internal_shift_table_bound (j : Fin 15) :
    aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[j.val]!.val≤16 := by
  fin_cases j <;> simp [aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS,Array.getElem!_Nat_eq]

theorem internal_shift_bound (lane : Nat) (hl : 1≤lane ∧ lane<16) :
    aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[lane-1]!.val≤16 := by
  exact internal_shift_table_bound ⟨lane-1,by omega⟩

#print axioms u64_shift_small
#print axioms internal_shift_bound
end I3
