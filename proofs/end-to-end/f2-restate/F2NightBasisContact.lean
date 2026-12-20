import F2NightBasisTable
import F2NightNumeratorContact

/-! Charge the shared basis table at the same journal prefix as the
message-dependent numerator folds. -/
set_option autoImplicit false
set_option maxHeartbeats 60000
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealSimSplit AspisRR.RealAssemble AspisWX
open AspisE2E.F2Count (Explicit Journal forget)
open AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisR1 AspisR1.SpendRelation
open AspisPool.AlgorithmicCircleDecoderV7 AspisWideTower CompPoly CompPoly.GuruswamiSudan
open AspisRRFastDec AspisWide.NaturalBasisComputable

attribute [local irreducible] initialBasisTableWork initialBasisTable numeratorCloseBank
  closeLane numeratorJoint SemanticPublicWire.parsePublic recoveredWords materializeRootBank

/-- Both passes read the same table. Parse and decoder-bank refusals do
not generate it. The second result records only the table-build costs. -/
def checkedSharedBasisWith (build : Unit → Array (CPolynomial WideExact) × Nat × Nat)
    (charge : BasisCharge) (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option RootBank) :
    SupportScan × (Nat × Nat) :=
  match parsed with
  | none => ((.ret none, 0, 0), 0, 0)
  | some decoded =>
    match bank () with
    | none => ((.ret none, 0, 0), 0, 0)
    | some roots =>
      let table := build ()
      let lanes := numeratorCloseBank table.1 charge W roots
      let joint := numeratorJoint table.1 charge W (fun lane => (closeLane lanes.1 lane).1)
      ((listExtractQ decoded (joint.1.map CandidateListWitnessExtract.rows), lanes.2, joint.2),
        table.2)

private theorem checkedSharedBasisWith_spec
    (build : Unit → Array (CPolynomial WideExact) × Nat × Nat) (ht : (build ()).1 = initialBasisTable)
    (charge : BasisCharge) (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option RootBank) :
    let out := checkedSharedBasisWith build charge parsed W bank
    out.1 = checkedNumerator charge parsed W bank ∧
      out.2 = match parsed with
        | none => (0, 0)
        | some _ => match bank () with
          | none => (0, 0)
          | some _ => (build ()).2 := by
  cases parsed with
  | none => exact ⟨rfl, rfl⟩
  | some decoded =>
    cases h : bank () <;>
      simp only [checkedSharedBasisWith, checkedNumerator, h, ht, and_self]

/-- Delay the concrete table so the scan can reject before preparing it. -/
def buildInitialBasis (_ : Unit) : Array (CPolynomial WideExact) × Nat × Nat :=
  initialBasisTableWork

theorem buildInitialBasis_value : (buildInitialBasis ()).1 = initialBasisTable :=
  initialBasisTableWork_value

theorem buildInitialBasis_counts :
    (buildInitialBasis ()).2.1 ≤ 268045328 ∧ (buildInitialBasis ()).2.2 ≤ 268179480 :=
  initialBasisTableWork_counts

attribute [local irreducible] buildInitialBasis

theorem checkedSharedBasis_spec (charge : BasisCharge) (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option RootBank) :
    let out := checkedSharedBasisWith buildInitialBasis charge parsed W bank
    out.1 = checkedNumerator charge parsed W bank ∧
      out.2 = match parsed with
        | none => (0, 0)
        | some _ => match bank () with
          | none => (0, 0)
          | some _ => (buildInitialBasis ()).2 :=
  checkedSharedBasisWith_spec buildInitialBasis buildInitialBasis_value charge parsed W bank

theorem checkedSharedBasis_counts (charge : BasisCharge) (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option RootBank) :
    let c := (checkedSharedBasisWith buildInitialBasis charge parsed W bank).2
    c.1 ≤ 268045328 ∧ c.2 ≤ 268179480 := by
  dsimp only
  rw [(checkedSharedBasis_spec charge parsed W bank).2]
  cases parsed with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | some decoded =>
    cases bank () with
    | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | some roots => exact buildInitialBasis_counts

#print axioms buildInitialBasis_value
#print axioms buildInitialBasis_counts
#print axioms checkedSharedBasis_spec
#print axioms checkedSharedBasis_counts

end AspisE2E.F2Night
