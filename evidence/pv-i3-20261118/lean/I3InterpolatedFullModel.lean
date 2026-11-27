import I3PackedFullRoundModel
import I3PoseidonConstantColumns
import I3PoseidonFullRound
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def interpolatedColumnPolynomial (a b c : Array U32 16#usize) (low : Nat → Polynomial QM31Exact) (i : Nat) :=
  threeConstantPolynomial (low 1) (low 9) (low 10) (absM31 a[i]!) (absM31 b[i]!) (absM31 c[i]!)

def evenFullConstantPolynomial (low : Nat → Polynomial QM31Exact) :=
  interpolatedColumnPolynomial aspis_statement.poseidon2.EXTERNAL_INITIAL[2]!
    aspis_statement.poseidon2.EXTERNAL_FINAL[0]! aspis_statement.poseidon2.EXTERNAL_FINAL[2]! low

def oddFullConstantPolynomial (low : Nat → Polynomial QM31Exact) :=
  interpolatedColumnPolynomial aspis_statement.poseidon2.EXTERNAL_INITIAL[3]!
    aspis_statement.poseidon2.EXTERNAL_FINAL[1]! aspis_statement.poseidon2.EXTERNAL_FINAL[3]! low

def interpolatedFullPackedPolynomial (p low : Nat → Polynomial QM31Exact) (group : Nat) :=
  fullRoundPackedPolynomial (fullRoundPolynomial p (evenFullConstantPolynomial low)) (oddFullConstantPolynomial low) group

theorem interpolatedColumnPolynomial_degree (a b c : Array U32 16#usize) (low : Nat → Polynomial QM31Exact) (i d : Nat)
    (hl : ∀ j, j<16 → (low j).natDegree≤d) : (interpolatedColumnPolynomial a b c low i).natDegree≤d :=
  threeConstantPolynomial_degree _ _ _ _ _ _ d (hl 1 (by decide)) (hl 9 (by decide)) (hl 10 (by decide))

theorem interpolatedFullPackedPolynomial_degree (p low : Nat → Polynomial QM31Exact) (group : Nat) (hg : group<4)
    (hp : ∀ i, i<16 → (p i).natDegree≤1) (hl : ∀ i, i<16 → (low i).natDegree≤1) :
    (interpolatedFullPackedPolynomial p low group).natDegree≤25 := by
  apply fullRoundPackedPolynomial_degree _ _ group 5 hg
  · intro i hi
    exact fullRoundPolynomial_degree p _ i 1 hi hp (fun k _ => interpolatedColumnPolynomial_degree _ _ _ low k 1 hl)
  · intro i hi
    exact (interpolatedColumnPolynomial_degree _ _ _ low i 1 hl).trans (by decide)

#print axioms interpolatedColumnPolynomial_degree
#print axioms interpolatedFullPackedPolynomial_degree
end I3
