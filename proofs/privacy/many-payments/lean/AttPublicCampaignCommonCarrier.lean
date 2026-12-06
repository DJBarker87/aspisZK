/- Attempt-count port of PublicCampaignCommonCarrier.lean at b9abdd62844.
Source SHA-256: adc6c82c468da46a10e51f1abcbb6b5ff8698a8df7db0de9226e74ee856d153d.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicCampaignCommonCarrier
import AttPublicCampaignSelected
import PublicCampaignOracleSplit
import ProgrammedHybridCarrier

noncomputable section
open Classical
namespace ManySpend.AttPublicCampaign
open ManySpend.PublicCampaign hiding commonCarrier draw_replace law_common_split law_selected prefix_selected
open ManySpend.AttPublicCampaign
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler hiding adapterLaw adapterLaw_mass adapterResult adapterResult_visible adapter_reply_patch_law callDraw_wire_observed expectation_publicSeedLaw observedWireReply publicSeedLaw publicTapeLaw simulateP wireReply
open ManySpend.AttSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




open HonestCall HonestCall.Rev2
open  ManySpend.FiniteLaw
open ManySpend.PublicProvider hiding adapterView_eq_native nativeCode nativeCode_run nativeReply provider provider_coherent publicPhases
open ManySpend.AttProvider
open scoped BigOperators
open PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PTOP.AspisPrivacyCertificate62


open ManySpend.FiniteTree
attribute [local irreducible] Finset.univ Fintype.card

variable (RP : ProgProvider Unit AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit WalletStore WalletStore
      (S pivot g base words layout tower ext terminal queryPoint foldPoint) PC50
      (SS pivot g base words layout tower ext terminal queryPoint foldPoint))
    (env : Environment AspisRR.Public (Witness F) ManySpend.AttSampler.Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (n : Nat) (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50)
    (U : Fin (n+1) → (Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) → Finset Bytes)
    (C : Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit)

/-- All n+1 endpoint schedules and every cut's candidate source union share
one finite uniform table. Full program queries are included by construction. -/
def commonCarrier : Finset Bytes :=
  CampaignCarrier.hybridCarrier RP env
    (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n)
    U (fun j => cutoff j.val)
    (fun other => drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint
      n rest other rest.outside) C ()

set_option hygiene false in
local notation "D" => commonCarrier pivot g base words layout tower ext terminal queryPoint foldPoint
  RP env n rest wallet U C

/-- The actual campaign law splits at each selected ordinal with no assumed
candidate-coverage premise and no candidate-count or hybrid-count loss. -/
theorem law_common_split (k : Fin n)
    (event : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Prop) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass event =
    expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n)
      (fun other => average (fun outside : Outside D (U k.castSucc other) → State =>
        average (fun inside : ↥(U k.castSucc other) → State =>
          expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
            (fun selected => indicator (event
              (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest
                (replaceSeed other k selected)
                (extendTable (U k.castSucc other)
                  (outsideTable D (U k.castSucc other) rest.outside outside) inside))))))) := by
  apply law_selected_oracle_split
  intro other ho
  exact CampaignCarrier.hybridCarrier_source RP env _ U _ _ C () other ho k.castSucc

end Simulator
end ManySpend.AttPublicCampaign
end
#print axioms ManySpend.AttPublicCampaign.law_common_split
