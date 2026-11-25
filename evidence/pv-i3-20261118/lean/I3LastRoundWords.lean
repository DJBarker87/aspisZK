import I3FixedRoundDegree
import I3RoundShape
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem last_round_remaining : U32.wrapping_sub 9#u32 9#u32=0#u32 := by
  apply UScalar.eq_of_val_eq
  rw [round_remaining_value 9#u32 (by decide)]
  rfl

theorem last_round_assignments : Usize.wrapping_shl 1#usize 0#u32=1#usize := by
  apply UScalar.eq_of_val_eq
  change ((1#usize).bv <<< (0%UScalarTy.Usize.numBits)).toNat=1
  simp

#print axioms last_round_remaining
#print axioms last_round_assignments
end I3
