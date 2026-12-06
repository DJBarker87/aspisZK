import AspisPublicCampaignLaw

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


/-- Independent real and simulator records at every finite ordinal. The two
phases of one mode retain their original shared record. Outside the horizon,
the original fixed tail is retained. -/
def drawOfInd (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (table : ↥D → State)
    (real sim : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) :=
  { drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real with
    simSamplerCoins := seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed sim
    simCodeCoins := seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed sim }

/-- The authorized decoupled campaign law. All three blocks are independent:
shared oracle table, real record tape, simulator record tape. -/
def lawInd (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50) :
    Law (HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) :=
  bind (uniformLaw (↥D → State)) (fun table =>
    bind (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n) (fun real =>
      push (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n)
        (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real)))

theorem lawInd_expectation (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50)
    (test : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → ℚ) :
    expectation (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) test =
    expectation (uniformLaw (↥D → State)) (fun table =>
      expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n) (fun real =>
        expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n) (fun sim =>
          test (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real sim)))) := by
  simp only [lawInd, expectation_bind, expectation_push]

end Simulator
end ManySpend.PublicCampaign
end
#print axioms ManySpend.PublicCampaign.lawInd_expectation
