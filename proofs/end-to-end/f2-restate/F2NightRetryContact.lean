import F2NightRetryTape
import F2NightSamplerContact

/-! The extractor uses the same tape values and exposes their measured retry
and packing charges at the existing first-contact gate. -/
set_option autoImplicit false
set_option maxHeartbeats 160000
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealSimSplit AspisRR.RealAssemble AspisWX
open AspisE2E.F2Count (Explicit Journal)
open AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisR1 AspisR1.SpendRelation AspisRRFastDec M31RetryOutputFiber
open AspisPool.AlgorithmicCircleDecoderV7 AspisWideTower

def retryPreparedAt (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact)
    (coins : Bank.Coins) : (DensePreparedOutput × Nat) × RetryWork :=
  match parsed with
  | none => (((⟨.ret none, 0, 0, 0, 0, 0⟩, fun _ => 0, 0), 0), RetryWork.zero)
  | some decoded =>
    let tape := meteredRetryTape 21377328 coins
    ((samplerPreparedSome charge sym decoded W tape.1.1, tape.1.2), tape.2)

attribute [local irreducible] meteredRetryTape meteredPairTape samplerPreparedSome

theorem retryPreparedAt_spec (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact)
    (coins : Bank.Coins) :
    (retryPreparedAt charge sym parsed W coins).1 = samplerPreparedAt charge sym parsed W coins ∧
    (retryPreparedAt charge sym parsed W coins).2 =
      if parsed.isSome then (meteredRetryTape 21377328 coins).2 else RetryWork.zero := by
  cases parsed with
  | none => exact ⟨rfl, rfl⟩
  | some decoded =>
    constructor
    · let render (out : Option (ActualWidePairOutputTape 21377328) × Nat) :=
        (samplerPreparedSome charge sym decoded W out.1, out.2)
      change render (meteredRetryTape 21377328 coins).1 = render (meteredPairTape 21377328 coins)
      exact congrArg render (meteredRetryTape_value 21377328 coins)
    · rfl

variable {Secrets Public Witness Request Publication Store SimStore Seed Sample SimSample Ctx : Type}
variable {Statement Nullifier : Type}
variable (V : PublicParser Public Statement Nullifier)
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder) (coins : Bank.Coins)

def retryContact (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (DenseContactResult Public × Nat) × RetryWork :=
  match firstContactPos RP.base V (entries z.1.journal) with
  | none => ((⟨(.ret [], (0, 0), 0, 0, 0), fun _ => 0, 0⟩, 0), RetryWork.zero)
  | some pos =>
    match (entries z.1.journal)[pos]? with
    | some (.event (.submitted _ pub true)) =>
      let parsed := SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes
      let W := recoveredWords toIn D (cTbl z.1.journal (pos + 1)) pub
      let measured := retryPreparedAt charge sym parsed W coins
      ((renderSamplerContact RP pub measured.1.1, measured.1.2), measured.2)
    | _ => ((⟨(.ret [], (0, 0), 0, 0, 0), fun _ => 0, 0⟩, 0), RetryWork.zero)

attribute [local irreducible] retryPreparedAt samplerPreparedAt
  recoveredWords SemanticPublicWire.parsePublic

theorem retryContact_spec (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (retryContact V RP toIn D coins charge sym z).1 = samplerContact V RP toIn D coins charge sym z ∧
    (retryContact V RP toIn D coins charge sym z).2 =
      match firstContactPos RP.base V (entries z.1.journal) with
      | none => RetryWork.zero
      | some pos => match (entries z.1.journal)[pos]? with
        | some (.event (.submitted _ pub true)) =>
          if (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes).isSome
          then (meteredRetryTape 21377328 coins).2 else RetryWork.zero
        | _ => RetryWork.zero := by
  unfold retryContact samplerContact
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => exact ⟨rfl, rfl⟩
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx]
    let parsed := SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes
    let W := recoveredWords toIn D (cTbl z.1.journal (pos + 1)) pub
    let render (x : DensePreparedOutput × Nat) := (renderSamplerContact RP pub x.1, x.2)
    obtain ⟨hv, hc⟩ := retryPreparedAt_spec charge sym parsed W coins
    exact ⟨congrArg render hv, hc⟩

attribute [local irreducible] retryContact samplerContact

theorem retryContact_caps (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    let out := retryContact V RP toIn D coins charge sym z
    out.2.wordTests ≤ 256 * out.1.2 ∧ out.2.widePacks ≤ 2 * out.1.2 := by
  obtain ⟨hv, hc⟩ := retryContact_spec V RP toIn D coins charge sym z
  have hd := (samplerContact_spec V RP toIn D coins charge sym z).2
  change (retryContact V RP toIn D coins charge sym z).2.wordTests ≤
      256 * (retryContact V RP toIn D coins charge sym z).1.2 ∧
    (retryContact V RP toIn D coins charge sym z).2.widePacks ≤
      2 * (retryContact V RP toIn D coins charge sym z).1.2
  rw [hv, hc, hd]
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx]
    by_cases hg : (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes).isSome = true
    · simp only [ite_eq_left hg]
      exact meteredRetryTape_caps 21377328 coins
    · simp only [ite_eq_right hg]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩

def retryCampaignWithWork (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) :
    PermQ M31Exact ((DenseCampaignOutput Public × Nat) × RetryWork) :=
  (campaignPhase RP E ctx x0 O v p).bind fun z =>
    let measured := retryContact V RP toIn D coins charge sym z
    let out := measured.1.1
    out.result.1.map fun cs =>
      ((((cs, z.2), out.interpolation, out.rootRequests, out.result.2.1,
        out.result.2.2.1, out.result.2.2.2), measured.1.2), measured.2)

theorem retryCampaignWithWork_run (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) (F : PState → PState) :
    run F (retryCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p) =
      (run F (samplerCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p),
        (retryContact V RP toIn D coins charge sym (run F (campaignPhase RP E ctx x0 O v p))).2) := by
  rw [retryCampaignWithWork, samplerCampaignWithWork, F2WitnessIdeal.run_bind,
    F2WitnessIdeal.run_bind, run_map, run_map]
  rw [(retryContact_spec V RP toIn D coins charge sym _).1]

theorem retryCampaignWithWork_queries (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) (F : PState → PState) :
    qs F (retryCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p) =
      qs F (samplerCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p) := by
  rw [retryCampaignWithWork, samplerCampaignWithWork, qs_bind, qs_bind, qs_map, qs_map]
  rw [(retryContact_spec V RP toIn D coins charge sym _).1]

theorem retryCampaignWithWork_caps (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) (F : PState → PState)
    (qa : Nat) (ha : AspisE2E.F2Count.Within p qa) :
    let measured := run F (retryCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p)
    measured.2.wordTests ≤ 5472595968 ∧ measured.2.widePacks ≤ 42754656 ∧
      (qs F (retryCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p)).length ≤
        2 * qa + 8000 := by
  obtain ⟨_, hq⟩ := samplerCampaignWithWork_caps V RP toIn D coins charge sym E ctx x0 O v p F qa ha
  let z := run F (campaignPhase RP E ctx x0 O v p)
  have hz := samplerContact_cap V RP toIn D coins charge sym z
  obtain ⟨hv, _⟩ := retryContact_spec V RP toIn D coins charge sym z
  obtain ⟨ht, hp⟩ := retryContact_caps V RP toIn D coins charge sym z
  rw [hv] at ht hp
  change (run F (retryCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p)).2.wordTests ≤
      5472595968 ∧ _ ∧ _
  rw [retryCampaignWithWork_run, retryCampaignWithWork_queries]
  exact ⟨ht.trans (Nat.mul_le_mul_left 256 hz), hp.trans (Nat.mul_le_mul_left 2 hz), hq⟩

#print axioms retryPreparedAt_spec
#print axioms retryContact_spec
#print axioms retryContact_caps
#print axioms retryCampaignWithWork_run
#print axioms retryCampaignWithWork_queries
#print axioms retryCampaignWithWork_caps

end AspisE2E.F2Night
