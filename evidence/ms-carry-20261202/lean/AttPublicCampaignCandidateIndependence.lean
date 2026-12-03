/- Attempt-count port of PublicCampaignCandidateIndependence.lean at b9abdd62844.
Source SHA-256: 9f502523841efdc3c1f0a2dd4b5cc4c80574d341a594f21700c9d20dbe9038b3.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicCampaignCandidateIndependence
import AttPublicCampaignSelected
import PublicCampaignOracleSplit
import ProgrammedOracleParameter

noncomputable section
open Classical
namespace ManySpend.AttPublicCampaign
open ManySpend.PublicCampaign hiding drawOracle_replace draw_replace law_selected prefixProgram_independent prefix_selected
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

/-- The concrete law's selected seed replacement preserves every other
coordinate and can be passed through a separately chosen oracle parameter. -/
theorem drawOracle_replace (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (other : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (k : Fin n) (selected : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) :
    drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest
      (replaceSeed other k selected) H =
    CampaignSplice.replaceSimulators
      (CampaignSplice.replaceSelected
        (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest other H)
        k.val selected selected)
      (seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed
        (replaceSeed other k selected))
      (seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed
        (replaceSeed other k selected)) := by
  have core := draw_replace pivot g base words layout tower ext terminal queryPoint foldPoint
    ∅ n rest (fun _ => zero) other k selected
  exact congrArg (fun d => {d with oracle := H}) core

/-- The entire candidate syntax (including impossible answer paths) is
independent of BOTH the chosen oracle and the full selected joint seed. -/
theorem prefixProgram_independent
    (RP : ProgProvider Unit AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit WalletStore WalletStore
      (S pivot g base words layout tower ext terminal queryPoint foldPoint) PC50
      (SS pivot g base words layout tower ext terminal queryPoint foldPoint))
    (env : Environment AspisRR.Public (Witness F) ManySpend.AttSampler.Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (n : Nat) (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (other : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (k : Fin n) (selected : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit) (H : Bytes → State) :
    prefixProgram RP env k.val
      (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest
        (replaceSeed other k selected) H) C () =
    prefixProgram RP env k.val
      (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest other rest.outside) C () := by
  rw [drawOracle_replace]
  unfold prefixProgram
  rw [CampaignSplice.seek_replaceSimulators,CampaignSplice.seek_replaceSelected]
  have eq : drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest other H =
      {drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest other rest.outside with
        oracle := H} := rfl
  rw [eq,CampaignSplice.seek_oracle]

end Simulator
end ManySpend.AttPublicCampaign
end
#print axioms ManySpend.AttPublicCampaign.drawOracle_replace
#print axioms ManySpend.AttPublicCampaign.prefixProgram_independent
