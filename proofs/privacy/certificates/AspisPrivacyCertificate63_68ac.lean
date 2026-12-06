import AspisPrivacyCertificate63_68aa
import Mathlib.Data.ZMod.Basic

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Scalar arithmetic bridge for the circle sanity calculation. Only
symbolic modulo identities are reduced; no large exponent is unfolded. -/
abbrev Scalar68 := ZMod 2147483647

def scalar68 (a : F4) : Scalar68 := (a.val : Scalar68)

theorem scalar_injective68 : Function.Injective scalar68 := by
  intro a b equal_added
  apply Fin.ext
  have values_added := congrArg ZMod.val equal_added
  simpa only [scalar68,ZMod.val_natCast,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using values_added

theorem scalar_add68 (a b : F4) : scalar68 (fa4 a b) = scalar68 a + scalar68 b := by
  simp [scalar68,fa4,f4]

theorem scalar_mul68 (a b : F4) : scalar68 (fm4 a b) = scalar68 a * scalar68 b := by
  simp [scalar68,fm4,f4]

theorem scalar_neg68 (a : F4) : scalar68 (fn4 a) = - scalar68 a := by
  have bound_added : a.val ≤ 2147483647 := Nat.le_of_lt a.isLt
  simp [scalar68,fn4,f4,Nat.cast_sub bound_added]

theorem scalar_sub68 (a b : F4) : scalar68 (fs4 a b) = scalar68 a - scalar68 b := by
  rw [fs4,scalar_add68,scalar_neg68,sub_eq_add_neg]

#print axioms scalar_injective68
#print axioms scalar_add68
#print axioms scalar_mul68
#print axioms scalar_neg68
#print axioms scalar_sub68
end PTOP.AspisPrivacyCertificate62
