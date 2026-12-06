import AspisPublicCampaignLaw
import ProductWeightedCoordinate
import ProgramFiniteBounds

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


/-- The new provider selects the corresponding independent wallet vector. -/
def nonceCoordinate (world : World) (a : Fin PTOP.CallLawPivot.K)
    (z : S pivot g base words layout tower ext terminal queryPoint foldPoint) : State :=
  match world with
  | .real => z.realCoins (a,.nonce)
  | .simulated => z.simCoins (a,.nonce)

attribute [local irreducible] Finset.univ Finset.sum Fintype.card
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Original within-call product law at a nonce coordinate. -/
theorem wallet_nonce (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (a : Fin PTOP.CallLawPivot.K) (value : State) :
    expectation (walletLaw mu nu keys) (fun pc => indicator (pc (a,.nonce) = value)) =
      nu (a,.nonce) value := by
  simp only [walletLaw,expectation,listExpect,ofWeights,List.map_map,
    Function.comp_def,Finset.sum_map_toList,indicator]
  exact Mixture.weighted_coordinate mu nu (fun pc => keys.prod pc) keys.total (a,.nonce) value

/-- The exact marginal for either mode of the NEW seed law, including all
independent public attempt draws. No physical entropy refinement is asserted. -/
theorem seed_nonce (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (world : World) (a : Fin PTOP.CallLawPivot.K) (value : State) :
    expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint (walletLaw mu nu keys))
      (fun z => indicator (nonceCoordinate pivot g base words layout tower ext terminal queryPoint foldPoint world a z = value)) =
      nu (a,.nonce) value := by
  cases world with
  | real =>
    exact (seedLaw_real pivot g base words layout tower ext terminal queryPoint foldPoint
      (walletLaw mu nu keys) (fun pc => indicator (pc (a,.nonce) = value))).trans
        (wallet_nonce mu nu keys a value)
  | simulated =>
    exact (seedLaw_sim pivot g base words layout tower ext terminal queryPoint foldPoint
      (walletLaw mu nu keys) (fun pc => indicator (pc (a,.nonce) = value))).trans
        (wallet_nonce mu nu keys a value)

theorem seed_nonce_bound (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (world : World) (a : Fin PTOP.CallLawPivot.K) (value : State) :
    expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint (walletLaw mu nu keys))
      (fun z => indicator (nonceCoordinate pivot g base words layout tower ext terminal queryPoint foldPoint world a z = value)) ≤
      1 / (2 : ℚ)^190 := by
  rw [seed_nonce]
  exact keys.keyBound (a,.nonce) rfl value

end Simulator
end ManySpend.PublicCampaign
end
#print axioms ManySpend.PublicCampaign.wallet_nonce
#print axioms ManySpend.PublicCampaign.seed_nonce
#print axioms ManySpend.PublicCampaign.seed_nonce_bound
