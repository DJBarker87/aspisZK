/- Attempt-count port of PublicCampaignSelected.lean at b9abdd62844.
Source SHA-256: 5cb05357617c1e6be9ade59001de37b144dcc7df0f9462b422c012c029d6733e.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicCampaignSelected
import AttPublicSimFiniteLaw
import AspisPublicCampaignLaw
import PublicSimFiniteLaw
import PublicTapeSelected
import ProgrammedPrefixJoint

noncomputable section
open Classical
namespace ManySpend.AttPublicCampaign
open ManySpend.PublicCampaign hiding draw_replace law_selected prefix_selected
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


/-- The exact campaign law, split at an arbitrary ordinal. The rest is
unconditioned and normalized; no reach, collision or successful-call predicate
is used to select it. All shared-table correlations survive in the event. -/
theorem law_selected (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50) (k : Fin n)
    (event : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Prop) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass event =
      expectation (uniformLaw (↥D → State)) (fun table =>
        expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n)
          (fun other => expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
            (fun selected => indicator (event
              (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table
                (replaceSeed other k selected)))))) := by
  rw [ManySpend.PublicCampaign.law,mass_expectation,expectation_bind]
  apply congrArg (expectation (uniformLaw (↥D → State)))
  funext table
  rw [expectation_push]
  exact tapeLaw_selected _ n k _

/-- Replacement of the full selected campaign seed is precisely the generic
joint real/simulator replacement used by the checked all-real prefix theorem. -/
theorem draw_replace (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (table : ↥D → State)
    (other : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (k : Fin n) (selected : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table
      (replaceSeed other k selected) =
    CampaignSplice.replaceSimulators
      (CampaignSplice.replaceSelected
        (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table other)
        k.val selected selected)
      (seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed
        (replaceSeed other k selected))
      (seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed
        (replaceSeed other k selected)) := by
  have seedEq : seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed
      (replaceSeed other k selected) = fun i => if i = k.val then selected else
        seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed other i := by
    funext i
    by_cases hi : i < n
    · by_cases hk : i = k.val
      · subst i
        simp [seedAt,replaceSeed]
      · have hfin : (⟨i,hi⟩ : Fin n) ≠ k := fun h => hk (congrArg Fin.val h)
        simp [seedAt,hi,replaceSeed,hk,hfin]
    · have hk : i ≠ k.val := fun h => hi (h ▸ k.isLt)
      simp [seedAt,hi,hk]
  unfold drawOf CampaignSplice.replaceSimulators CampaignSplice.replaceSelected
  congr 1 <;> exact seedEq

/-- The all-real reached prefix, including its chosen statement, stores and
journal, is independent of the selected joint seed under this campaign law.
This is pointwise before averaging and requires no reach conditioning. -/
theorem prefix_selected
    (RP : ProgProvider Unit AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit WalletStore WalletStore
      (S pivot g base words layout tower ext terminal queryPoint foldPoint) PC50
      (SS pivot g base words layout tower ext terminal queryPoint foldPoint))
    (env : Environment AspisRR.Public (Witness F) ManySpend.AttSampler.Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (table : ↥D → State)
    (other : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (k : Fin n) (selected : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit) :
    let d := drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table other
    (CampaignSplice.seek RP env (fun _ => .real) k.val
      (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table
        (replaceSeed other k selected)) C () RP.base.initial RP.base.simInitial 0 0 0).runFrom
          d.oracle OracleState.empty =
    (CampaignSplice.seek RP env (fun _ => .real) k.val d C () RP.base.initial RP.base.simInitial 0 0 0).runFrom
      d.oracle OracleState.empty := by
  dsimp only
  rw [draw_replace]
  exact CampaignSplice.prefix_receipt_joint RP env k.val _ selected selected _ _ C ()

end Simulator
end ManySpend.AttPublicCampaign
end
#print axioms ManySpend.AttPublicCampaign.law_selected
#print axioms ManySpend.AttPublicCampaign.draw_replace

#print axioms ManySpend.AttPublicCampaign.prefix_selected
