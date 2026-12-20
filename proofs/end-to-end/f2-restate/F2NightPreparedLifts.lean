import F2NightLiftFold
import F2NightNumeratorDistance

/-! Both fractional lifts in the prepared initial encoder use the same tables. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open CompPoly AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialForwardEncoderBaseV9
open AspisWide.GSInitialMessageCandidateFilter

variable {K : Type} [Field K] [BEq K] [LawfulBEq K]

attribute [local irreducible] liftPowerTable liftFoldWork basisFoldWork fractionalLiftC expandTwoC

/-- The same two arrays serve the degree-512 and degree-511 computations. -/
def initialLiftTables (K : Type) [Field K] [BEq K] [LawfulBEq K] :
    (Array (CPolynomial K) × Nat × Nat) × (Array (CPolynomial K) × Nat × Nat) :=
  (liftPowerTable (1 - CPolynomial.X) 512, liftPowerTable (1 + CPolynomial.X) 512)

theorem initialLiftTables_counts :
    let tables := initialLiftTables K
    tables.1.2.1 + tables.2.2.1 ≤ 525312 ∧
      tables.1.2.2 + tables.2.2.2 ≤ 527360 := by
  have hm := liftPowerTable_counts (1 - CPolynomial.X : CPolynomial K) liftMinus_width 512
  have hp := liftPowerTable_counts (1 + CPolynomial.X : CPolynomial K) liftPlus_width 512
  exact ⟨Nat.add_le_add hm.1 hp.1, Nat.add_le_add hm.2 hp.2⟩

theorem initialLiftFold_spec (p : CPolynomial K) (d : Nat) (hd : d ≤ 512) :
    let tables := initialLiftTables K
    let out := liftFoldWork tables.1.1 tables.2.1 p d (d + 1)
    out.1 = fractionalLiftC d p ∧ out.1.val.size ≤ d + 1 ∧
      out.2.1 ≤ (d + 1) * ((d + 1) + (d + 1) * (d + 1)) ∧
      out.2.2 ≤ (d + 1) * ((d + 1) + (d + 1) * (d + 1) + (d + 1)) := by
  refine ⟨?_, liftFoldWork_counts p d 512 (d + 1) hd (Nat.le_refl _)⟩
  simpa only [initialLiftTables, fractionalLiftC] using
    liftFoldWork_value p d 512 (d + 1) hd (Nat.le_refl _)

def preparedLiftPair (minus plus : Array (CPolynomial WideExact))
    (basis : Array (CPolynomial WideExact)) (m : InitialMessage WideExact) :
    (CPolynomial WideExact × Nat × Nat) × (CPolynomial WideExact × Nat × Nat) :=
  let even := basisFoldWork (fun i => basis.getD i 0) 511 (evenV m)
  let odd := basisFoldWork (fun i => basis.getD i 0) 511 (oddV m)
  (liftFoldWork minus plus even.1 512 513, liftFoldWork minus plus odd.1 511 512)

theorem preparedLiftPair_spec (basis : Array (CPolynomial WideExact))
    (m : InitialMessage WideExact) :
    let tables := initialLiftTables WideExact
    let out := preparedLiftPair tables.1.1 tables.2.1 basis m
    expandTwoC out.1.1 + (CPolynomial.C (2 : WideExact) * CPolynomial.X) * expandTwoC out.2.1 =
      (preparedNumerator basis m).1 ∧
      out.1.1.val.size ≤ 513 ∧ out.2.1.val.size ≤ 512 ∧
      out.1.2.1 + out.2.2.1 ≤ 269748738 ∧ out.1.2.2 + out.2.2.2 ≤ 270274051 := by
  let even := (basisFoldWork (fun i => basis.getD i 0) 511 (evenV m)).1
  let odd := (basisFoldWork (fun i => basis.getD i 0) 511 (oddV m)).1
  obtain ⟨he, hew, hem, hea⟩ := initialLiftFold_spec even 512 (by omega)
  obtain ⟨ho, how, hom, hoa⟩ := initialLiftFold_spec odd 511 (by omega)
  refine ⟨?_, hew, how, Nat.add_le_add hem hom, Nat.add_le_add hea hoa⟩
  simp only [preparedLiftPair, preparedNumerator]
  dsimp only [even] at he
  dsimp only [odd] at ho
  rw [he, ho]

#print axioms initialLiftTables_counts
#print axioms initialLiftFold_spec
#print axioms preparedLiftPair_spec

end AspisE2E.F2Night
