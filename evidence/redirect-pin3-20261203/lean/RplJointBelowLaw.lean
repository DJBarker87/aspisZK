import RplSwapResample
import ProgramFiniteSelection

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

open ManySpend.PublicSampler ManySpend.FiniteTree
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

/-- Match the oracle extension propositionally, without identifying two
implementations of decidable carrier membership by kernel reduction. -/
theorem drawOf_oracle_eq (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (table : ↥D → State) (seeds : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table seeds).oracle =
      extendTable D rest.outside table := by
  funext q
  by_cases h : q ∈ D
  · simp only [drawOf, extendTable, dif_pos h]
  · simp only [drawOf, extendTable, dif_neg h]

/-- Below the campaign horizon, both simulator phases share one seedLaw draw.
Outside the horizon the existing fixed tail is deliberately not changed. -/
theorem jlawInd_below_expectation (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50) (k : Fin n)
    (test : CallDraw Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → ℚ) :
    expectation (jlawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet k.val) test =
      expectation (uniformLaw (↥D → State)) (fun table =>
        expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
          (fun seed => test (extendTable D rest.outside table,(seed,seed)))) := by
  simp only [jlawInd, expectation_bind, expectation_push, drawOf_oracle_eq, seedAt, dif_pos k.isLt]
  apply congrArg (expectation (uniformLaw (↥D → State)))
  funext table
  change expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n)
    (fun tape => test (extendTable D rest.outside table,(tape k,tape k))) = _
  exact ManySpend.RplProduct.tape_marginal
      (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n k
      (fun seed => test (extendTable D rest.outside table,(seed,seed)))

end Simulator
end ManySpend.PublicCampaign
end
#print axioms ManySpend.PublicCampaign.jlawInd_below_expectation

#print axioms ManySpend.PublicCampaign.drawOf_oracle_eq
