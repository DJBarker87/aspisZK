import RplLawInd
import RplSwapInterface
import RplTapeResample

noncomputable section
open Classical
namespace ManySpend.PublicCampaign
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

open ManySpend.PublicSampler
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
open ManySpend.PublicProvider ManySpend.FiniteLaw
open scoped BigOperators
open PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PTOP.AspisPrivacyCertificate62


open AspisRR.RealSwap AspisRR.RealHidden ManySpend.RplProduct

/-- Exact oracle/call marginal. The duplicate simulator seed is intentional:
the sampler and code in one mode receive the same record, as in the old law. -/
def jlawInd (D : Finset Bytes) (n : Nat) (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50) (k : Nat) :
    Law (CallDraw Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) :=
  bind (uniformLaw (↥D → State)) (fun table =>
    push (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n) (fun sim =>
      ((drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table sim).oracle,
        (seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed sim k, seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed sim k))))

/-- Full tape marginal construction handles every k, including the fixed tail. -/
theorem seedAt_resample {n : Nat} (fallback : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (original fresh : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) (k : Nat) :
    seedAt pivot g base words layout tower ext terminal queryPoint foldPoint fallback (resampleTape k original fresh) =
      fun m => if m = k then seedAt pivot g base words layout tower ext terminal queryPoint foldPoint fallback fresh k else seedAt pivot g base words layout tower ext terminal queryPoint foldPoint fallback original m := by
  funext m
  by_cases hk : k < n
  · by_cases hm : m < n
    · by_cases he : m = k
      · subst m
        simp [seedAt, resampleTape, replaceSeed, hk]
      · have hf : (⟨m,hm⟩ : Fin n) ≠ ⟨k,hk⟩ := fun h => he (congrArg Fin.val h)
        simp [seedAt, resampleTape, replaceSeed, hk, hm, he, hf]
    · have he : m ≠ k := fun h => hm (h ▸ hk)
      simp [seedAt, resampleTape, hk, hm, he]
  · by_cases he : m = k
    · subst m
      simp [seedAt, resampleTape, hk]
    · simp [seedAt, resampleTape, hk, he]

theorem setOC_drawOfInd (D : Finset Bytes) (n : Nat) (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (table freshTable : ↥D → State) (real sim fresh : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) (k : Nat) :
    setOC (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real sim) k
      ((drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest freshTable fresh).oracle,
        (seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed fresh k, seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed fresh k)) =
    drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest freshTable real (resampleTape k sim fresh) := by
  unfold setOC setCoins drawOfInd drawOf
  congr 1 <;> exact (seedAt_resample pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed sim fresh k).symm

/-- The literal soundness-lane resampling premise, for every event on the
whole draw and every ordinal. No provider or payment hypothesis is needed. -/
theorem lawInd_swapResample (D : Finset Bytes) (n : Nat) (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50) :
    SwapResample (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) (jlawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) := by
  intro k ev
  change (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass ev =
    expectation (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) (fun d =>
      (jlawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet k).mass (fun u => ev (setOC d k u)))
  simp only [mass_expectation, lawInd_expectation, jlawInd, expectation_bind, expectation_push,
    setOC_drawOfInd]
  exact joint_selected_resample
    (expectation (uniformLaw (↥D → State)))
    (expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n))
    (expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n))
    (expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n))
    (resampleTape k) (expectation_const _) (expectation_comm _ _) (expectation_comm _ _)
    (tape_redraw_nat _ n k)
    (fun table real sim => indicator (ev (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real sim)))

end Simulator
end ManySpend.PublicCampaign
end
#print axioms ManySpend.PublicCampaign.seedAt_resample
#print axioms ManySpend.PublicCampaign.setOC_drawOfInd
#print axioms ManySpend.PublicCampaign.lawInd_swapResample
