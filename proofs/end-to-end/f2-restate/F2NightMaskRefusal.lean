import F2NightMaskCampaign

/-! Contact refusal can suppress the suffix while retaining prior work. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealWitnessGame
open AspisRR.RealSimSplit AspisRR.RealAssemble AspisWX
open AspisE2E.F2Count (Explicit Journal)
open AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisR1 AspisRRFastDec

variable {Secrets Public Witness Request Publication Store SimStore Seed Sample SimSample Ctx : Type}
variable {Statement Nullifier : Type}
variable (V : PublicParser Public Statement Nullifier)
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder) (coins : Bank.Coins)
variable (charge : BasisCharge) (sym : EncoderCharge)
variable (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public)

theorem maskContact_missing (F : PState → PState)
    (h : firstContactPos RP.base V (entries z.1.journal) = none) :
    let c := maskContact V RP toIn D coins charge sym z
    qs F c.1.1.result.1 = [] ∧ c.2 = (MaskWork.ofTests 0, WidePackWork.ofPacks 0) := by
  simp only [maskContact, h]
  exact ⟨rfl, True.intro⟩

attribute [local irreducible] recoveredWords SemanticPublicWire.parsePublic maskTape

theorem maskContact_parse_refusal (F : PState → PState) (pos : Nat) (pub : Publication)
    (h : firstContactPos RP.base V (entries z.1.journal) = some pos)
    (hp : ∃ ctx, (entries z.1.journal)[pos]? = some (.event (.submitted ctx pub true)))
    (hn : SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes = none) :
    let c := maskContact V RP toIn D coins charge sym z
    qs F c.1.1.result.1 = [] ∧ c.2 = (MaskWork.ofTests 0, WidePackWork.ofPacks 0) := by
  obtain ⟨_, he⟩ := hp
  simp only [maskContact, h, he, hn, maskPreparedAt, renderSamplerContact, qs_map]
  exact ⟨rfl, True.intro⟩

theorem maskContact_tape_refusal (F : PState → PState) (pos : Nat) (pub : Publication)
    (h : firstContactPos RP.base V (entries z.1.journal) = some pos)
    (hp : ∃ ctx, (entries z.1.journal)[pos]? = some (.event (.submitted ctx pub true)))
    (hg : ∃ decoded, SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes = some decoded)
    (hn : (maskTape 21377328 coins).1.1 = none) :
    let c := maskContact V RP toIn D coins charge sym z
    qs F c.1.1.result.1 = [] ∧ c.1.2 = (maskTape 21377328 coins).1.2 ∧
      c.2 = (maskTape 21377328 coins).2 ∧ c.1.1.interpolation = fun _ => 0 := by
  obtain ⟨_, he⟩ := hp
  obtain ⟨_, hd⟩ := hg
  simp only [maskContact, h, he, hd, maskPreparedAt, renderSamplerContact, qs_map,
    samplerPreparedSome, hn, denseFromPairTape, storeMeteredBank, readPreparedBank, checkedPrepared]
  exact ⟨rfl, True.intro, True.intro, True.intro⟩

variable (E : Environment Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx) (x0 : Public)
variable (O : Ctx → Request → Option Public) (v : WView Bytes State Seed)
variable (p : Explicit Public Witness Request Publication Bytes State Ctx)

theorem maskCampaign_no_suffix (F : PState → PState)
    (h : let z := run F (campaignPhase RP E ctx x0 O v p)
         qs F (maskContact V RP toIn D coins charge sym z).1.1.result.1 = []) :
    qs F (maskCampaign V RP toIn D coins charge sym E ctx x0 O v p) =
      qs F (campaignPhase RP E ctx x0 O v p) := by
  rw [maskCampaign_queries, h, List.append_nil]

#print axioms maskContact_missing
#print axioms maskContact_parse_refusal
#print axioms maskContact_tape_refusal
#print axioms maskCampaign_no_suffix

end AspisE2E.F2Night
