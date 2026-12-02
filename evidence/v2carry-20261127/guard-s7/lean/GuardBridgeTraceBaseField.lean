import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.ZMod.Basic

/-! Prime-residue scalar inclusion is algebraic, not an added hypothesis.
Native M31/ZMod and quartic encodings must still be identified separately. -/
noncomputable section
namespace PTOP.GuardBridgeTraceBaseField
variable {K : Type*} [Field K] (p : Nat) [NeZero p] [Algebra (ZMod p) K]

/-- Every residue scalar embeds into every subfield: it is a natural cast.
No reverse implication from AddedBaseRead is used. -/
theorem scalar_mem (base : Subfield K) (x : ZMod p) : algebraMap (ZMod p) K x∈base := by
  rw [← ZMod.natCast_zmod_val x,map_natCast]
  exact natCast_mem base x.val

/-- Source draws can therefore be typed without an extra scalar-base premise. -/
def scalarLift (base : Subfield K) : ZMod p →+ base where
  toFun x := ⟨algebraMap (ZMod p) K x,scalar_mem p base x⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' x y := by apply Subtype.ext; exact map_add _ x y

/-- Exact coefficient value after forgetting the subtype. -/
theorem scalarLift_value (base : Subfield K) (x : ZMod p) :
    (scalarLift p base x : K) = algebraMap (ZMod p) K x := rfl

#print axioms scalar_mem
#print axioms scalarLift_value
end PTOP.GuardBridgeTraceBaseField
