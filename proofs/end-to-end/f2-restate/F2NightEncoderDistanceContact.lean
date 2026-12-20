import F2NightEncoderBank
import F2NightEncoderContact

/-! Carry the two encoder visit counts through the original first-contact scan. -/
set_option autoImplicit false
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
open AspisRRFastDec

attribute [local irreducible] SemanticPublicWire.parsePublic recoveredWords checkedEncoder
  materializeEncoderCloseBank materializeRootBank materializeCloseBank materializedEncoder

/-- Parse refusal bypasses bank construction. A failed bank makes no
distance-filter visits. The joint pass consumes the projected close bank. -/
def checkedDistanceEncoder (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option (CloseBank × Nat)) : EncoderScan :=
  match parsed with
  | none => (.ret none, 0, 0)
  | some decoded =>
    let lanes := bank ()
    let joint := checkedEncoder (some decoded) W (fun _ => lanes.map Prod.fst)
    (joint.1, distanceVisits lanes, joint.2.2)

private theorem checkedDistanceEncoder_result (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option (CloseBank × Nat)) :
    let a := checkedDistanceEncoder parsed W bank
    let b := checkedEncoder parsed W (fun _ => (bank ()).map Prod.fst)
    (a.1, a.2.2) = (b.1, b.2.2) := by
  cases parsed with
  | none => simp only [checkedDistanceEncoder, checkedEncoder]
  | some decoded => rfl

def materializedDistanceEncoder {Publication : Type} (toIn : Publication → Input)
    (D : LiteralByteProtocol.Decoder) (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State))
    (pub : Publication) : EncoderScan :=
  let W := recoveredWords toIn D t pub
  checkedDistanceEncoder (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes) W
    (fun _ => materializeEncoderCloseBank interp hok W coins)

theorem materializedDistanceEncoder_result {Publication : Type} (toIn : Publication → Input)
    (D : LiteralByteProtocol.Decoder) (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State)) (pub : Publication) :
    let a := materializedDistanceEncoder toIn D interp hok coins t pub
    let b := materializedEncoder toIn D interp hok coins t pub
    (a.1, a.2.2) = (b.1, b.2.2) := by
  simpa only [materializedDistanceEncoder, materializedEncoder, materializeEncoderCloseBank_result]
    using checkedDistanceEncoder_result (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes)
      (recoveredWords toIn D t pub)
      (fun _ => materializeEncoderCloseBank interp hok (recoveredWords toIn D t pub) coins)

theorem materializedDistanceEncoder_visits_le {Publication : Type} (toIn : Publication → Input)
    (D : LiteralByteProtocol.Decoder) (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State)) (pub : Publication) :
    (materializedDistanceEncoder toIn D interp hok coins t pub).2.1 ≤ 3490919219200 := by
  unfold materializedDistanceEncoder
  generalize SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes = parsed
  cases parsed with
  | none => exact Nat.zero_le _
  | some decoded => exact materializeEncoderCloseBank_visits_le interp hok _ coins

variable {Secrets Public Witness Request Publication Store SimStore Seed Sample SimSample Ctx : Type}
variable {Statement Nullifier : Type}

variable (V : PublicParser Public Statement Nullifier)
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : InterpOK interp) (coins : Bank.Coins)

attribute [local irreducible] materializedDistanceEncoder

def encoderDistanceContact
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    PermQ M31Exact (List (Public × Wspend)) × (Nat × Nat) :=
  countedContact RP.base V (materializedDistanceEncoder toIn D interp hok coins)
    (entries z.1.journal) (cTbl z.1.journal)

theorem encoderDistanceContact_result
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    let a := encoderDistanceContact V RP toIn D interp hok coins z
    let b := encoderContact V RP toIn D interp hok coins z
    (a.1, a.2.2) = (b.1, b.2.2) := by
  unfold encoderDistanceContact encoderContact countedContact
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => rfl
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx]
    exact congrArg (fun b : CheckedTree × Nat =>
      (b.1.map (fun result => match result with
        | some w => [(RP.base.publicationStatement pub, w)]
        | none => []), b.2))
      (materializedDistanceEncoder_result toIn D interp hok coins (cTbl z.1.journal (pos + 1)) pub)

theorem encoderDistanceContact_visits_le
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    let visits := (encoderDistanceContact V RP toIn D interp hok coins z).2
    visits.1 ≤ 3490919219200 ∧ visits.2 ≤ 9778064732979200 := by
  dsimp only
  constructor
  · unfold encoderDistanceContact countedContact
    cases h : firstContactPos RP.base V (entries z.1.journal) with
    | none => exact Nat.zero_le _
    | some pos =>
      obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
      simp only [hx]
      exact materializedDistanceEncoder_visits_le toIn D interp hok coins (cTbl z.1.journal (pos + 1)) pub
  · rw [congrArg Prod.snd (encoderDistanceContact_result V RP toIn D interp hok coins z)]
    exact encoderContact_work V RP toIn D interp hok coins z

theorem encoderDistanceContact_queries (F : PState → PState)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    qs F (encoderDistanceContact V RP toIn D interp hok coins z).1 =
      qs F (materializedPhase V RP toIn D interp hok coins z).1 := by
  rw [congrArg Prod.fst (encoderDistanceContact_result V RP toIn D interp hok coins z)]
  exact encoderContact_queries V RP toIn D interp hok coins F z

theorem encoderDistanceContact_perm_le (F : PState → PState)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (qs F (encoderDistanceContact V RP toIn D interp hok coins z).1).length ≤ 8000 := by
  rw [encoderDistanceContact_queries]
  exact materializedPhase_perm_le V RP toIn D interp hok coins F z

theorem encoderDistanceCampaign_observation
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) :
    let z := run R0P.poseidonPermutation (campaignPhase RP E ctx x0 O v p)
    (run R0P.poseidonPermutation (encoderDistanceContact V RP toIn D interp hok coins z).1, z.2) =
      qeval O (witnessAdversaryFirst RP E V ctx x0 (forget realKDF p)
        (AspisRRFastDec.extFast toIn D interp hok coins) v) := by
  dsimp only
  rw [congrArg Prod.fst (encoderDistanceContact_result V RP toIn D interp hok coins _)]
  exact encoderCampaign_observation V RP toIn D interp hok coins E ctx x0 O v p

#print axioms materializedDistanceEncoder_result
#print axioms materializedDistanceEncoder_visits_le
#print axioms encoderDistanceContact_result
#print axioms encoderDistanceContact_visits_le
#print axioms encoderDistanceContact_queries
#print axioms encoderDistanceContact_perm_le
#print axioms encoderDistanceCampaign_observation

end AspisE2E.F2Night
