import I3PoseidonMatrixField
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem array_update_decode_i3 {n : Usize} (before after : Array aspis_core.field.QM31 n)
    (idx : Usize) (value : aspis_core.field.QM31) (hi : idx.val<n.val)
    (success : Array.update before idx value=ok after) (j : Nat) :
    absQM31 after[j]! =if j=idx.val then absQM31 value else absQM31 before[j]! := by
  by_cases he : j=idx.val
  · rw [ite_eq_left he,he,I2.update_read_written before after idx value
      (by simpa only [Array.length,Array.property] using hi) success]
  · rw [ite_eq_right he,I2.update_read_frame before after idx value j (Ne.symm he) success]

def matrixGroup {F : Type*} [CommRing F] (p : Nat → F) (g j : Nat) : F :=
  if j/4=g then externalMatrixRow (j%4) (p (4*g)) (p (4*g+1)) (p (4*g+2)) (p (4*g+3)) else p j

theorem matrixGroup_degree (p : Nat → Polynomial QM31Exact) (g j bound : Nat)
    (hg : g<4) (hj : j<16) (hp : ∀ i, i<16 → (p i).natDegree≤bound) :
    (matrixGroup p g j).natDegree≤bound := by
  unfold matrixGroup
  split
  · exact externalMatrixRow_degree _ _ _ _ _ bound (hp _ (by omega)) (hp _ (by omega))
      (hp _ (by omega)) (hp _ (by omega))
  · exact hp j hj

#print axioms array_update_decode_i3
#print axioms matrixGroup_degree
end I3
