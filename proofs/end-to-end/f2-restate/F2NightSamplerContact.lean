import F2NightSamplerPrepared
import F2NightDenseContact

/-! Carry ordered pair draws through the same campaign observation and
first-contact meters, including the draw that refuses. -/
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
open AspisR1 AspisR1.SpendRelation AspisRRFastDec

variable {Secrets Public Witness Request Publication Store SimStore Seed Sample SimSample Ctx : Type}
variable {Statement Nullifier : Type}
variable (V : PublicParser Public Statement Nullifier)
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder) (coins : Bank.Coins)

def renderSamplerContact (pub : Publication) (out : DensePreparedOutput) : DenseContactResult Public :=
  ⟨(out.1.tree.map (fun w => match w with
    | some w => [(RP.base.publicationStatement pub, w)]
    | none => []), (out.1.distancePreparation, out.1.supportPreparation), out.1.setup,
    out.1.distanceSymbols, out.1.supportSymbols), out.2.1, out.2.2⟩

def samplerContact (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    DenseContactResult Public × Nat :=
  match firstContactPos RP.base V (entries z.1.journal) with
  | none => (⟨(.ret [], (0, 0), 0, 0, 0), fun _ => 0, 0⟩, 0)
  | some pos =>
    match (entries z.1.journal)[pos]? with
    | some (.event (.submitted _ pub true)) =>
      let parsed := SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes
      let W := recoveredWords toIn D (cTbl z.1.journal (pos + 1)) pub
      let measured := samplerPreparedAt charge sym parsed W coins
      (renderSamplerContact RP pub measured.1, measured.2)
    | _ => (⟨(.ret [], (0, 0), 0, 0, 0), fun _ => 0, 0⟩, 0)

attribute [local irreducible] samplerPreparedAt densePreparedAt meteredPairTape
  recoveredWords SemanticPublicWire.parsePublic

theorem samplerContact_spec (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    let out := samplerContact V RP toIn D coins charge sym z
    out.1 = denseContact V RP toIn D coins charge sym z ∧
    out.2 = match firstContactPos RP.base V (entries z.1.journal) with
      | none => 0
      | some pos => match (entries z.1.journal)[pos]? with
        | some (.event (.submitted _ pub true)) =>
          if (SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes).isSome
          then (meteredPairTape 21377328 coins).2 else 0
        | _ => 0 := by
  unfold samplerContact denseContact
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => exact ⟨rfl, rfl⟩
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx]
    let parsed := SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes
    let W := recoveredWords toIn D (cTbl z.1.journal (pos + 1)) pub
    exact ⟨congrArg (renderSamplerContact RP pub) (samplerPreparedAt_value charge sym parsed W coins),
      samplerPreparedAt_draws charge sym parsed W coins⟩

attribute [local irreducible] samplerContact denseContact

theorem samplerContact_cap (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (samplerContact V RP toIn D coins charge sym z).2 ≤ 21377328 := by
  rw [(samplerContact_spec V RP toIn D coins charge sym z).2]
  split
  · exact Nat.zero_le _
  · split
    · split
      · exact meteredPairTape_le 21377328 coins
      · exact Nat.zero_le _
    · exact Nat.zero_le _

abbrev DenseCampaignOutput (P : Type) :=
  (List (P × Wspend) × List P) × InterpolationWork × Nat × (Nat × Nat) × Nat × (Nat × Nat)

def samplerCampaignWithWork (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) :
    PermQ M31Exact (DenseCampaignOutput Public × Nat) :=
  (campaignPhase RP E ctx x0 O v p).bind fun z =>
    let measured := samplerContact V RP toIn D coins charge sym z
    let out := measured.1
    out.result.1.map fun cs =>
      (((cs, z.2), out.interpolation, out.rootRequests, out.result.2.1,
        out.result.2.2.1, out.result.2.2.2), measured.2)

theorem samplerCampaignWithWork_run (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) (F : PState → PState) :
    run F (samplerCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p) =
      (run F (denseCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p),
        (samplerContact V RP toIn D coins charge sym (run F (campaignPhase RP E ctx x0 O v p))).2) := by
  rw [samplerCampaignWithWork, F2WitnessIdeal.run_bind, run_map, denseCampaignWithWork_run]
  rw [(samplerContact_spec V RP toIn D coins charge sym _).1]

theorem samplerCampaignWithWork_queries (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) (F : PState → PState) :
    qs F (samplerCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p) =
      qs F (denseCampaign V RP toIn D coins charge sym E ctx x0 O v p) := by
  rw [samplerCampaignWithWork, ← denseCampaignWithWork_queries, denseCampaignWithWork,
    qs_bind, qs_bind, qs_map, qs_map]
  rw [(samplerContact_spec V RP toIn D coins charge sym _).1]

theorem samplerCampaignWithWork_caps (charge : BasisCharge) (sym : EncoderCharge)
    (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
    (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
    (p : Explicit Public Witness Request Publication Bytes State Ctx) (F : PState → PState)
    (qa : Nat) (ha : AspisE2E.F2Count.Within p qa) :
    (run F (samplerCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p)).2 ≤ 21377328 ∧
    (qs F (samplerCampaignWithWork V RP toIn D coins charge sym E ctx x0 O v p)).length ≤ 2 * qa + 8000 := by
  constructor
  · rw [samplerCampaignWithWork_run]
    exact samplerContact_cap V RP toIn D coins charge sym _
  · rw [samplerCampaignWithWork_queries]
    exact denseCampaign_perm_le V RP toIn D coins charge sym E ctx x0 O v p F qa ha

#print axioms samplerContact_spec
#print axioms samplerContact_cap
#print axioms samplerCampaignWithWork_run
#print axioms samplerCampaignWithWork_queries
#print axioms samplerCampaignWithWork_caps

end AspisE2E.F2Night
