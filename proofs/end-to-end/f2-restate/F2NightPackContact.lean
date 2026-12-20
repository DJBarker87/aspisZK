import F2NightPackTape
import F2NightRetryContact

/-! Install the retained constructor schedule at the same first-contact
gate and bound its charges independently of width-16 queries. -/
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

def towerPreparedAt (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact)
    (coins : Bank.Coins) : (DensePreparedOutput × Nat) × Nat × WidePackWork :=
  match parsed with
  | none => (((⟨.ret none, 0, 0, 0, 0, 0⟩, fun _ => 0, 0), 0), 0, WidePackWork.ofPacks 0)
  | some decoded =>
    let tape := meteredTowerTape 21377328 coins
    ((samplerPreparedSome charge sym decoded W tape.1.1, tape.1.2), tape.2)

attribute [local irreducible] meteredTowerTape meteredRetryTape samplerPreparedSome

theorem towerPreparedAt_spec (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    towerPreparedAt charge sym parsed W coins =
      let prior := retryPreparedAt charge sym parsed W coins
      (prior.1, prior.2.wordTests, WidePackWork.ofPacks prior.2.widePacks) := by
  cases parsed with
  | none => rfl
  | some decoded =>
    simp only [towerPreparedAt, meteredTowerTape_spec, retryPreparedAt]

variable {Secrets Public Witness Request Publication Store SimStore Seed Sample SimSample Ctx : Type}
variable {Statement Nullifier : Type}
variable (V : PublicParser Public Statement Nullifier)
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder) (coins : Bank.Coins)

def towerContact (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (DenseContactResult Public × Nat) × Nat × WidePackWork :=
  match firstContactPos RP.base V (entries z.1.journal) with
  | none => ((⟨(.ret [], (0, 0), 0, 0, 0), fun _ => 0, 0⟩, 0), 0, WidePackWork.ofPacks 0)
  | some pos =>
    match (entries z.1.journal)[pos]? with
    | some (.event (.submitted _ pub true)) =>
      let parsed := SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes
      let W := recoveredWords toIn D (cTbl z.1.journal (pos + 1)) pub
      let measured := towerPreparedAt charge sym parsed W coins
      ((renderSamplerContact RP pub measured.1.1, measured.1.2), measured.2)
    | _ => ((⟨(.ret [], (0, 0), 0, 0, 0), fun _ => 0, 0⟩, 0), 0, WidePackWork.ofPacks 0)

attribute [local irreducible] towerPreparedAt retryPreparedAt recoveredWords SemanticPublicWire.parsePublic

theorem towerContact_spec (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    towerContact V RP toIn D coins charge sym z =
      let prior := retryContact V RP toIn D coins charge sym z
      (prior.1, prior.2.wordTests, WidePackWork.ofPacks prior.2.widePacks) := by
  unfold towerContact retryContact
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => rfl
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx, towerPreparedAt_spec]

attribute [local irreducible] towerContact retryContact

def towerCampaignWithWork (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) :
    PermQ M31Exact ((DenseCampaignOutput Public × Nat) × Nat × WidePackWork) :=
  (campaignPhase RP E ctx x0 O v p).bind fun z =>
    let measured := towerContact V RP toIn D coins charge sym z
    let out := measured.1.1
    out.result.1.map fun cs =>
      ((((cs, z.2), out.interpolation, out.rootRequests, out.result.2.1,
        out.result.2.2.1, out.result.2.2.2), measured.1.2), measured.2)

theorem towerCampaignWithWork_run (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) (F : PState → PState) :
    run F (towerCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p) =
      let prior := run F (retryCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p)
      (prior.1, prior.2.wordTests, WidePackWork.ofPacks prior.2.widePacks) := by
  simp only [towerCampaignWithWork, retryCampaignWithWork, F2WitnessIdeal.run_bind, run_map,
    towerContact_spec]

theorem towerCampaignWithWork_queries (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) (F : PState → PState) :
    qs F (towerCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p) =
      qs F (retryCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p) := by
  simp only [towerCampaignWithWork, retryCampaignWithWork, qs_bind, qs_map, towerContact_spec]

attribute [local irreducible] towerCampaignWithWork retryCampaignWithWork

theorem towerCampaignWithWork_caps (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) (F : PState → PState)
    (qa : Nat) (ha : AspisE2E.F2Count.Within p qa) :
    let measured := run F (towerCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p)
    measured.2.1 ≤ 5472595968 ∧ measured.2.2.limbReads ≤ 342037248 ∧
      measured.2.2.residueConversions ≤ 342037248 ∧ measured.2.2.cm31Assemblies ≤ 171018624 ∧
      measured.2.2.qm31Assemblies ≤ 85509312 ∧ measured.2.2.wideAssemblies ≤ 42754656 ∧
      (qs F (towerCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p)).length ≤
        2 * qa + 8000 := by
  obtain ⟨ht, hp, hq⟩ :=
    retryCampaignWithWork_caps V RP toIn D coins charge sym E ctx x0 O v p F qa ha
  rw [towerCampaignWithWork_run, towerCampaignWithWork_queries]
  exact ⟨ht, Nat.mul_le_mul_left 8 hp, Nat.mul_le_mul_left 8 hp,
    Nat.mul_le_mul_left 4 hp, Nat.mul_le_mul_left 2 hp, hp, hq⟩

#print axioms towerPreparedAt_spec
#print axioms towerContact_spec
#print axioms towerCampaignWithWork_run
#print axioms towerCampaignWithWork_queries
#print axioms towerCampaignWithWork_caps

end AspisE2E.F2Night
