import F2NightSparseNumerator

/-! Assemble the basis folds, shared-table lifts and sparse final arithmetic. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open CompPoly AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialForwardEncoderBaseV9 AspisWide.GSInitialMessageCandidateFilter

attribute [local irreducible] basisFoldWork liftFoldWork finishNumeratorWork
  encodeInitialC expandTwoC fractionalLiftC encodeBasis initialBasisTable initialLiftTables

private def combineNumeratorWork
    (even odd le lo : CPolynomial WideExact × Nat × Nat) :
    CPolynomial WideExact × Nat × Nat :=
  let out := finishNumeratorWork le.1 lo.1
  (out.1, even.2.1 + odd.2.1 + (le.2.1 + lo.2.1) + out.2.1,
    even.2.2 + odd.2.2 + (le.2.2 + lo.2.2) + out.2.2)

/-- The input arrays are reused across messages. Each basis fold, lift and
final sum is evaluated once within a call. -/
def fullNumeratorWork (basis minus plus : Array (CPolynomial WideExact))
    (m : InitialMessage WideExact) : CPolynomial WideExact × Nat × Nat :=
  let even := basisFoldWork (fun i => basis.getD i 0) 511 (evenV m)
  let odd := basisFoldWork (fun i => basis.getD i 0) 511 (oddV m)
  let le := liftFoldWork minus plus even.1 512 513
  let lo := liftFoldWork minus plus odd.1 511 512
  combineNumeratorWork even odd le lo

private theorem combineNumeratorWork_spec
    (even odd le lo : CPolynomial WideExact × Nat × Nat)
    (hew : le.1.val.size ≤ 513) (how : lo.1.val.size ≤ 512)
    (hlm : le.2.1 + lo.2.1 ≤ 269748738) (hla : le.2.2 + lo.2.2 ≤ 270274051)
    (hem : even.2.1 ≤ 131328) (hom : odd.2.1 ≤ 131328)
    (hea : even.2.2 ≤ 262655) (hoa : odd.2.2 ≤ 262655) :
    let out := combineNumeratorWork even odd le lo
    out.1 = expandTwoC le.1 + (CPolynomial.C (2 : WideExact) * CPolynomial.X) * expandTwoC lo.1 ∧
      out.1.val.size ≤ 1025 ∧ out.2.1 ≤ 270011906 ∧ out.2.2 ≤ 270800386 := by
  let out := finishNumeratorWork le.1 lo.1
  obtain ⟨hfm, hfa, hfw⟩ := finishNumeratorWork_counts le.1 lo.1
  have hfinishMul : out.2.1 ≤ 512 := hfm.le.trans how
  have hfinishAdd : out.2.2 ≤ 1025 := by
    change out.2.2 = _ at hfa
    rw [hfa]
    exact max_le (by omega) (by omega)
  exact ⟨finishNumeratorWork_value _ _, hfw.trans hfinishAdd,
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hem hom) hlm) hfinishMul,
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hea hoa) hla) hfinishAdd⟩

theorem fullNumeratorWork_spec (m : InitialMessage WideExact) :
    let tables := initialLiftTables WideExact
    let out := fullNumeratorWork initialBasisTable tables.1.1 tables.2.1 m
    out.1 = encodeInitialC m ∧ out.1.val.size ≤ 1025 ∧
      out.2.1 ≤ 270011906 ∧ out.2.2 ≤ 270800386 := by
  let tables := initialLiftTables WideExact
  let even := basisFoldWork (fun i => initialBasisTable.getD i 0) 511 (evenV m)
  let odd := basisFoldWork (fun i => initialBasisTable.getD i 0) 511 (oddV m)
  let lifts := preparedLiftPair tables.1.1 tables.2.1 initialBasisTable m
  obtain ⟨hvalue, hew, how, hlm, hla⟩ := preparedLiftPair_spec initialBasisTable m
  obtain ⟨_, hem, hea⟩ := initialBasisFoldWork (evenV m)
  obtain ⟨_, hom, hoa⟩ := initialBasisFoldWork (oddV m)
  have h := combineNumeratorWork_spec even odd lifts.1 lifts.2 hew how hlm hla hem hom hea hoa
  change (combineNumeratorWork even odd lifts.1 lifts.2).1 = encodeInitialC m ∧ _
  exact ⟨(h.1.trans hvalue).trans (preparedNumerator_spec m).1, h.2⟩

#print axioms fullNumeratorWork_spec

end AspisE2E.F2Night
