import SourceBase

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std

/-- The public ten-round counter cannot wrap. -/
theorem round_next_value (round : U32) (hr : round.val < 10) :
    (U32.wrapping_add round 1#u32).val = round.val + 1 := by
  rw [U32.wrapping_add_val_eq]
  have hs : UScalar.size .U32 = 2^32 := by
    simp [UScalar.size_def, UScalarTy.numBits]
  have h1 : (1#u32).val = 1 := by scalar_tac
  rw [hs,h1,Nat.mod_eq_of_lt (by omega)]

#print axioms round_next_value
end PVSim.SourceGuard
