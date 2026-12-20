import F2NightFieldSupport
import F2NightSupportContact

/-! Field arithmetic in both re-encoding passes of the first-contact scan. -/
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

attribute [local irreducible] SemanticPublicWire.parsePublic recoveredWords
  materializeRootBank materializeCloseBank packFieldCloseBank closeLane fieldJoint meterJoint

def checkedFieldEncoder (charge : EncoderCharge) (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option RootBank) : SupportScan :=
  match parsed with
  | none => (.ret none, 0, 0)
  | some decoded =>
    match bank () with
    | none => (.ret none, 0, 0)
    | some roots =>
      let lanes := packFieldCloseBank charge W roots
      let joint := fieldJoint charge W (fun lane => (closeLane lanes.1 lane).1)
      (listExtractQ decoded (joint.1.map CandidateListWitnessExtract.rows), lanes.2, joint.2)

private theorem checkedFieldEncoder_scale (charge : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Unit → Option RootBank) :
    let a := checkedFieldEncoder charge parsed W bank
    let b := checkedSupport parsed W (fun _ => (bank ()).map (materializeCloseBank W))
    a.1 = b.1 ∧ a.2.1 ≤ b.2.1 * charge.cap ∧ a.2.2 ≤ b.2.2 * charge.cap := by
  cases parsed with
  | none => exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
  | some decoded =>
    cases h : bank () with
    | none =>
      simp only [checkedFieldEncoder, checkedSupport, h, Option.map_none,
        Nat.zero_mul, Nat.le_refl, and_self]
    | some root =>
      simp only [checkedFieldEncoder, checkedSupport, h, Option.map_some, packFieldCloseBank_result]
      have hs := fieldJoint_scale charge W (fun lane => (closeLane (materializeCloseBank W root) lane).1)
      exact ⟨congrArg (fun xs : List InitialTuple =>
        listExtractQ decoded (xs.map CandidateListWitnessExtract.rows)) hs.1,
        packFieldCloseBank_le charge W root, hs.2⟩

def materializedFieldEncoder {Publication : Type} (charge : EncoderCharge)
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (t : List (Bytes × State)) (pub : Publication) : SupportScan :=
  let W := recoveredWords toIn D t pub
  checkedFieldEncoder charge (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes) W
    (fun _ => materializeRootBank interp hok W coins)

theorem materializedFieldEncoder_scale {Publication : Type} (charge : EncoderCharge)
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State)) (pub : Publication) :
    let a := materializedFieldEncoder charge toIn D interp hok coins t pub
    let b := materializedSupport toIn D interp hok coins t pub
    a.1 = b.1 ∧ a.2.1 ≤ b.2.1 * charge.cap ∧ a.2.2 ≤ b.2.2 * charge.cap :=
  checkedFieldEncoder_scale charge (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes)
    (recoveredWords toIn D t pub) (fun _ => materializeRootBank interp hok (recoveredWords toIn D t pub) coins)

private theorem checkedSupport_distance_le (parsed : Option (R0P.Public M31Exact))
    (W : Fin 29 → InitialWord WideExact) (bank : Option CloseBank) (cap : Nat)
    (h : (closeBankTotals bank).2 ≤ cap) :
    (checkedSupport parsed W (fun _ => bank)).2.1 ≤ cap := by
  cases parsed with
  | none => exact Nat.zero_le _
  | some decoded =>
    cases bank with
    | none => exact Nat.zero_le _
    | some lanes => exact h

private theorem materializedSupport_distance_le {Publication : Type}
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (t : List (Bytes × State)) (pub : Publication) :
    (materializedSupport toIn D interp hok coins t pub).2.1 ≤ 3405774848 := by
  let W := recoveredWords toIn D t pub
  exact checkedSupport_distance_le (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes)
    W ((materializeRootBank interp hok W coins).map (materializeCloseBank W)) _
    (materialized_close_work interp hok W coins).2

variable {Secrets Public Witness Request Publication Store SimStore Seed Sample SimSample Ctx : Type}
variable {Statement Nullifier : Type}

variable (V : PublicParser Public Statement Nullifier)
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : InterpOK interp) (coins : Bank.Coins)

attribute [local irreducible] materializedFieldEncoder materializedSupport

def fieldContact (charge : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    PermQ M31Exact (List (Public × Wspend)) × (Nat × Nat) :=
  countedContact RP.base V (materializedFieldEncoder charge toIn D interp hok coins)
    (entries z.1.journal) (cTbl z.1.journal)

theorem fieldContact_scale (charge : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    let a := fieldContact V RP toIn D interp hok coins charge z
    let b := supportContact V RP toIn D interp hok coins z
    a.1 = b.1 ∧ a.2.1 ≤ b.2.1 * charge.cap ∧ a.2.2 ≤ b.2.2 * charge.cap := by
  unfold fieldContact supportContact countedContact
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx]
    obtain ⟨ht, hd, hs⟩ := materializedFieldEncoder_scale charge toIn D interp hok coins
      (cTbl z.1.journal (pos + 1)) pub
    exact ⟨congrArg (fun tree : CheckedTree => tree.map (fun result => match result with
      | some w => [(RP.base.publicationStatement pub, w)]
      | none => [])) ht, hd, hs⟩

theorem fieldContact_total (charge : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    let a := (fieldContact V RP toIn D interp hok coins charge z).2
    a.1 + a.2 ≤ 9542981124096 * charge.cap := by
  have hd : (supportContact V RP toIn D interp hok coins z).2.1 ≤ 3405774848 := by
    unfold supportContact countedContact
    cases h : firstContactPos RP.base V (entries z.1.journal) with
    | none => exact Nat.zero_le _
    | some pos =>
      obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
      simp only [hx]
      exact materializedSupport_distance_le toIn D interp hok coins (cTbl z.1.journal (pos + 1)) pub
  obtain ⟨_, h1, h2⟩ := fieldContact_scale V RP toIn D interp hok coins charge z
  refine Nat.add_le_add (h1.trans (Nat.mul_le_mul_right charge.cap hd))
    (h2.trans (Nat.mul_le_mul_right charge.cap (supportContact_work V RP toIn D interp hok coins z))) |>.trans_eq ?_
  rw [← Nat.add_mul]

theorem fieldContact_queries (charge : EncoderCharge) (F : PState → PState)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    qs F (fieldContact V RP toIn D interp hok coins charge z).1 =
      qs F (materializedPhase V RP toIn D interp hok coins z).1 := by
  rw [(fieldContact_scale V RP toIn D interp hok coins charge z).1]
  exact supportContact_queries V RP toIn D interp hok coins F z

theorem fieldCampaign_observation (charge : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) :
    let z := run R0P.poseidonPermutation (campaignPhase RP E ctx x0 O v p)
    (run R0P.poseidonPermutation (fieldContact V RP toIn D interp hok coins charge z).1, z.2) =
      qeval O (witnessAdversaryFirst RP E V ctx x0 (forget realKDF p)
        (AspisRRFastDec.extFast toIn D interp hok coins) v) := by
  dsimp only
  rw [(fieldContact_scale V RP toIn D interp hok coins charge _).1]
  exact supportCampaign_observation V RP toIn D interp hok coins E ctx x0 O v p

#print axioms materializedFieldEncoder_scale
#print axioms materializedSupport_distance_le
#print axioms fieldContact_scale
#print axioms fieldContact_total
#print axioms fieldContact_queries
#print axioms fieldCampaign_observation

end AspisE2E.F2Night
