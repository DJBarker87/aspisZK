import F2NightJointCost
import F2NightMaterializedScan

/-! Use the charged joint merge in the materialized extractor, keeping both
the parser and bank gates and the original ordered permutation-query tree. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open AspisR1 AspisR1.SpendRelation AspisWideTower CompPoly CompPoly.GuruswamiSudan
open AspisPool.AlgorithmicCircleDecoderV7 AspisWide.GSInitialMessageCandidateFilter
open AspisWide.GSRuntimeInitialDistanceEncoderBridge (initialRuntimeCloseList)
open AspisE2E.F2CountExt AspisRRFastDec
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R15.ExactTowerBase (M31Exact)

attribute [local irreducible] SemanticPublicWire.parsePublic recoveredWords
  materializeRootBank materializeCloseBank Bank.run

private theorem initialRuntimeCloseList_length_le (W : InitialWord WideExact)
    (raw : List (List WideExact)) :
    (initialRuntimeCloseList W raw).length ≤ raw.length := by
  unfold initialRuntimeCloseList filterCandidates
  exact (List.length_filter_le _ _).trans (List.length_filterMap_le _ _)

private theorem materialized_decoded_le
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins)
    (lanes : CloseBank)
    (h : (materializeRootBank interp hok W coins).map (materializeCloseBank W) = some lanes) :
    ∀ lane, (closeLane lanes lane).1.length ≤ 112 := by
  obtain ⟨roots, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  intro lane
  rw [closeLane_eq, countClose_result]
  refine (initialRuntimeCloseList_length_le _ _).trans ?_
  simp only [materializeRootBank] at hr
  obtain ⟨tape, _, rfl⟩ := Option.map_eq_some_iff.mp hr
  simp only [rootLane, Array.getElem_ofFn]
  exact recoverLane_output_le _ _ _ _

abbrev JointScan := CheckedTree × ((Nat × Nat) × Nat)

def checkedJoint (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option CloseBank) : JointScan :=
  match parsed with
  | none => (.ret none, (0, 0), 0)
  | some decoded =>
    match bank () with
    | none => (.ret none, (0, 0), 0)
    | some lanes =>
      let joint := countJoint W (fun lane => (closeLane lanes lane).1)
      (listExtractQ decoded (joint.1.map CandidateListWitnessExtract.rows),
        closeBankTotals (some lanes), joint.2)

private theorem checkedJoint_result (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option CloseBank) :
    ((checkedJoint parsed W bank).1, (checkedJoint parsed W bank).2.1) =
      checkedClose parsed W bank := by
  cases parsed with
  | none => rfl
  | some decoded =>
    cases h : bank () with
    | none => simp only [checkedJoint, checkedClose, h, Option.map_none, Option.getD_none, closeBankTotals]
    | some lanes =>
      simp only [checkedJoint, checkedClose, h, Option.map_some, Option.getD_some, countJoint_result,
        literalExtractQ]

def materializedJoint {Publication : Type} (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State)) (pub : Publication) :
    JointScan :=
  let W := recoveredWords toIn D t pub
  checkedJoint (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes) W
    (fun _ => (materializeRootBank interp hok W coins).map (materializeCloseBank W))

theorem materializedJoint_tree {Publication : Type} (toIn : Publication → Input)
    (D : LiteralByteProtocol.Decoder) (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State)) (pub : Publication) :
    (materializedJoint toIn D interp hok coins t pub).1 = extFastQ toIn D interp hok coins t pub :=
  (congrArg Prod.fst (checkedJoint_result _ _ _)).trans
    (materializedExt_tree toIn D interp hok coins t pub)

attribute [local irreducible] countJoint closeLane

private theorem checkedJoint_work (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option CloseBank)
    (hcap : ∀ lanes, bank () = some lanes → ∀ lane, (closeLane lanes lane).1.length ≤ 112) :
    (checkedJoint parsed W bank).2.2 ≤ 313712 := by
  cases parsed with
  | none =>
    simp only [checkedJoint, Nat.zero_le]
  | some decoded =>
    cases h : bank () with
    | none => simp only [checkedJoint, h, Nat.zero_le]
    | some lanes =>
      simp only [checkedJoint, h]
      exact countJoint_work W _ 112 (hcap lanes h)

theorem materializedJoint_work {Publication : Type} (toIn : Publication → Input)
    (D : LiteralByteProtocol.Decoder) (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State)) (pub : Publication) :
    (materializedJoint toIn D interp hok coins t pub).2.2 ≤ 313712 :=
  checkedJoint_work (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes)
    (recoveredWords toIn D t pub)
    (fun _ => (materializeRootBank interp hok (recoveredWords toIn D t pub) coins).map
      (materializeCloseBank (recoveredWords toIn D t pub)))
    (materialized_decoded_le interp hok (recoveredWords toIn D t pub) coins)

#print axioms materializedJoint_tree
#print axioms materializedJoint_work

end AspisE2E.F2Night
