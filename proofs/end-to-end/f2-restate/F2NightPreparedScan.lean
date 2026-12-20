import F2NightPreparedBank
import F2NightPreparedJoint
import F2NightFullNumeratorScan
import F2NightFieldContact

/-! The prepared passes share tables after both scan gates succeed. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
noncomputable section
namespace AspisE2E.F2Night

open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisR1 AspisPool.AlgorithmicCircleDecoderV7 AspisWideTower CompPoly CompPoly.GuruswamiSudan
open AspisRRFastDec AspisE2E.F2CountExt
open AspisWide.InitialForwardEncoderBaseV9

structure PreparedScan where
  tree : CheckedTree
  distancePreparation : Nat
  supportPreparation : Nat
  setup : Nat
  distanceSymbols : Nat
  supportSymbols : Nat

def preparedTables (charge : BasisCharge) (_ : Unit) : NumeratorBuilder × Nat :=
  let basis := buildInitialBasis ()
  let lifts := initialLiftTables WideExact
  (fullNumeratorBuilder basis.1 lifts.1.1 lifts.2.1 charge,
    charge.pick basis.2 + charge.pick lifts.1.2 + charge.pick lifts.2.2)

attribute [local irreducible] initialBasisTable buildInitialBasis initialLiftTables
  fullNumeratorBuilder fullNumeratorBank fullNumeratorJoint materializeCloseBank closeLane
  packFieldCloseBank preparedCloseBank preparedJoint fieldJoint meterJoint countJoint
  materializeRootBank recoveredWords SemanticPublicWire.parsePublic

private theorem preparedTables_value (charge : BasisCharge) :
    (preparedTables charge ()).1 = sharedFullNumerator charge := by
  simp only [preparedTables, buildInitialBasis_value]
  unfold sharedFullNumerator
  rfl

private theorem setupCharge_le (charge : BasisCharge) (basis minus plus : Nat × Nat)
    (hb : basis.1 ≤ 268045328 ∧ basis.2 ≤ 268179480)
    (hl : minus.1 + plus.1 ≤ 525312 ∧ minus.2 + plus.2 ≤ 527360) :
    charge.pick basis + charge.pick minus + charge.pick plus ≤ charge.setupCap := by
  cases charge
  · exact (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add hb.1 hl.1)
  · exact (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add hb.2 hl.2)

private theorem preparedTables_cost (charge : BasisCharge) :
    (preparedTables charge ()).2 ≤ charge.setupCap := by
  let lifts := initialLiftTables WideExact
  exact setupCharge_le charge (buildInitialBasis ()).2 lifts.1.2 lifts.2.2 buildInitialBasis_counts
    (initialLiftTables_counts (K := WideExact))

attribute [local irreducible] preparedTables sharedFullNumerator

theorem preparedTables_spec (charge : BasisCharge) :
    (∀ m, ((preparedTables charge ()).1 m).1 = encodeInitialC m) ∧
    (∀ m, ((preparedTables charge ()).1 m).2 ≤ charge.fullCap) ∧
    (preparedTables charge ()).2 ≤ charge.setupCap := by
  refine ⟨fun m => ?_, fun m => ?_, preparedTables_cost charge⟩
  · rw [preparedTables_value]
    exact (sharedFullNumerator_spec charge m).1
  · rw [preparedTables_value]
    exact (sharedFullNumerator_spec charge m).2

def checkedPrepared (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact)
    (bank : Unit → Option RootBank) : PreparedScan :=
  match parsed with
  | none => ⟨.ret none, 0, 0, 0, 0, 0⟩
  | some decoded =>
    match bank () with
    | none => ⟨.ret none, 0, 0, 0, 0, 0⟩
    | some roots =>
      let tables := preparedTables charge ()
      let lanes := preparedCloseBank tables.1 sym W roots
      let joint := preparedJoint tables.1 sym W (fun lane => (closeLane lanes.1 lane).1)
      ⟨listExtractQ decoded (joint.1.map CandidateListWitnessExtract.rows),
        lanes.2.1, joint.2.1, tables.2, lanes.2.2, joint.2.2⟩

theorem checkedPrepared_spec (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact)
    (bank : Unit → Option RootBank) :
    let out := checkedPrepared charge sym parsed W bank
    let ref := checkedJoint parsed W (fun _ => (bank ()).map (materializeCloseBank W))
    out.tree = ref.1 ∧
      out.distancePreparation ≤ (closeBankTotals ((bank ()).map (materializeCloseBank W))).1 * charge.fullCap ∧
      out.supportPreparation ≤ ref.2.2 * (29 * charge.fullCap) ∧
      out.setup ≤ charge.setupCap ∧
      (out.tree, out.distanceSymbols, out.supportSymbols) = checkedFieldEncoder sym parsed W bank := by
  cases parsed with
  | none => exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, rfl⟩
  | some decoded =>
    cases h : bank () with
    | none => simp only [checkedPrepared, checkedJoint, checkedFieldEncoder, h, Option.map_none, and_self, Nat.zero_le]
    | some roots =>
      let build := (preparedTables charge ()).1
      obtain ⟨hv, hc, ht⟩ := preparedTables_spec charge
      obtain ⟨hp, hs⟩ := preparedCloseBank_projections build hv sym W roots
      obtain ⟨hl, hdc⟩ := fullNumeratorBank_spec build charge.fullCap hv hc W roots
      have hd := (congrArg Prod.fst hp).trans hl
      let lanes := fun lane => (closeLane (materializeCloseBank W roots) lane).1
      have hf := (preparedJoint_projections build hv sym W lanes).2
      have hjc := preparedJoint_preparation_le build charge.fullCap hv hc sym W lanes
      have hres := (congrArg Prod.fst hf).trans
        ((fieldJoint_scale sym W lanes).1.trans (meterJoint_result W lanes))
      have hsym := congrArg (fun row : List InitialTuple × Nat =>
        (listExtractQ decoded (row.1.map CandidateListWitnessExtract.rows),
          (packFieldCloseBank sym W roots).2, row.2)) hf
      simp only [checkedPrepared, checkedJoint, checkedFieldEncoder, h, Option.map_some]
      change (listExtractQ decoded
        ((preparedJoint build sym W (fun lane =>
          (closeLane (preparedCloseBank build sym W roots).1 lane).1)).1.map
          CandidateListWitnessExtract.rows)) = _ ∧ _ ∧ _ ∧ _ ∧ _
      rw [hd, packFieldCloseBank_result]
      exact ⟨congrArg (fun rows : List InitialTuple =>
          listExtractQ decoded (rows.map CandidateListWitnessExtract.rows)) hres,
        (congrArg Prod.snd hp).le.trans hdc,
        hjc, ht,
        by rw [congrArg Prod.snd hs]; exact hsym⟩

attribute [local irreducible] checkedPrepared checkedJoint checkedFieldEncoder

def materializedPrepared {Publication : Type} (charge : BasisCharge) (sym : EncoderCharge)
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State)) (pub : Publication) :
    PreparedScan :=
  let W := recoveredWords toIn D t pub
  checkedPrepared charge sym (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes) W
    (fun _ => materializeRootBank interp hok W coins)

theorem materializedPrepared_spec {Publication : Type} (charge : BasisCharge) (sym : EncoderCharge)
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State)) (pub : Publication) :
    let out := materializedPrepared charge sym toIn D interp hok coins t pub
    out.tree = (materializedJoint toIn D interp hok coins t pub).1 ∧
      out.distancePreparation ≤ 3248 * charge.fullCap ∧
      out.supportPreparation ≤ 313712 * (29 * charge.fullCap) ∧
      out.setup ≤ charge.setupCap ∧
      (out.tree, out.distanceSymbols, out.supportSymbols) =
        materializedFieldEncoder sym toIn D interp hok coins t pub := by
  let W := recoveredWords toIn D t pub
  obtain ⟨ht, hd, hs, hb, he⟩ := checkedPrepared_spec charge sym
    (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes) W
    (fun _ => materializeRootBank interp hok W coins)
  exact ⟨ht, hd.trans (Nat.mul_le_mul_right _ (materialized_close_work interp hok W coins).1),
    hs.trans (Nat.mul_le_mul_right _ (materializedJoint_work toIn D interp hok coins t pub)), hb, he⟩

#print axioms preparedTables_spec
#print axioms checkedPrepared_spec
#print axioms materializedPrepared_spec

end AspisE2E.F2Night
