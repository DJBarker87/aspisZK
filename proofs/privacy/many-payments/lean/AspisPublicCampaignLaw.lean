import AspisPublicProvider
import PublicSimFiniteLaw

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


/-- Independent wallet draws for the two modes, followed by independent public
attempt draws. Normalization/nonnegativity are supplied by Law constructors. -/
def seedLaw (wallet : Law PC50) :
    Law (S pivot g base words layout tower ext terminal queryPoint foldPoint) :=
  bind wallet (fun real => bind wallet (fun sim =>
    push (publicTapeLaw pivot g base words layout tower ext terminal queryPoint foldPoint)
      (fun tape => ⟨real,sim,tape⟩)))

theorem seedLaw_expectation (wallet : Law PC50)
    (test : S pivot g base words layout tower ext terminal queryPoint foldPoint → ℚ) :
    expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) test =
      expectation wallet (fun real => expectation wallet (fun sim =>
        tapeExpect (seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint)
          PTOP.CallLawPivot.K (fun tape => test ⟨real,sim,tape⟩))) := by
  simp only [seedLaw,expectation_bind,expectation_push,publicTapeLaw,expectation_tapeLaw]
  have h : expectation (publicSeedLaw pivot g base words layout tower ext terminal queryPoint foldPoint) =
      seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint := by
    funext test
    exact expectation_publicSeedLaw pivot g base words layout tower ext terminal queryPoint foldPoint test
  rw [h]

/-- Both wallet vectors have the original wallet marginal. This says nothing
about a physical entropy source; it is a property of the constructed law. -/
theorem seedLaw_real (wallet : Law PC50) (test : PC50 → ℚ) :
    expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
      (fun seed => test seed.realCoins) = expectation wallet test := by
  simp only [seedLaw,expectation_bind,expectation_push,expectation_const]

theorem seedLaw_sim (wallet : Law PC50) (test : PC50 → ℚ) :
    expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
      (fun seed => test seed.simCoins) = expectation wallet test := by
  simp only [seedLaw,expectation_bind,expectation_push,expectation_const]

structure Rest where
  outside : Bytes → State
  own : Nat → S pivot g base words layout tower ext terminal queryPoint foldPoint
  tailSeed : S pivot g base words layout tower ext terminal queryPoint foldPoint

def seedAt {n : Nat} (fallback : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (seeds : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) (i : Nat) :=
  if hi : i < n then seeds ⟨i,hi⟩ else fallback

def drawOf (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (table : ↥D → State) (seeds : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) where
  family := ()
  oracle := fun q => if hq : q ∈ D then table ⟨q,hq⟩ else rest.outside q
  samplerCoins := seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed seeds
  codeCoins := seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed seeds
  simSamplerCoins := seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed seeds
  simCodeCoins := seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed seeds
  ownCoins := rest.own

/-- One finite shared table, independent ordinal seeds, fixed outside rest.
Coverage of all queried bytes and the finite horizon are separate obligations. -/
def law (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50) :
    Law (HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) :=
  bind (uniformLaw (↥D → State)) (fun table =>
    push (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n)
      (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table))

theorem law_mass (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50)
    (event : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Prop) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass event =
    average (fun table : ↥D → State =>
      tapeExpect (expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)) n
        (fun seeds => indicator (event
          (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table seeds)))) := by
  rw [law,mass_expectation,expectation_bind,expectation_uniform]
  congr 1
  funext table
  rw [expectation_push,expectation_tapeLaw]

theorem draw_seed (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (table : ↥D → State) (seeds : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (i : Fin n) :
    (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table seeds).samplerCoins i.val = seeds i ∧
    (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table seeds).simSamplerCoins i.val = seeds i := by
  constructor <;> simp only [drawOf,seedAt,dif_pos i.isLt]

/-- Attach the already named within-call key law; no new wallet axiom. -/
def walletLaw (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) : Law PC50 :=
  ofWeights mu ((keysEntropy_of_product55 _ _ _ _ _ keys).nonneg)
    (keysProduct_total55 _ _ _ _ _ keys)

end Simulator
end ManySpend.PublicCampaign
end
#print axioms ManySpend.PublicCampaign.seedLaw_expectation
#print axioms ManySpend.PublicCampaign.seedLaw_real
#print axioms ManySpend.PublicCampaign.seedLaw_sim
#print axioms ManySpend.PublicCampaign.law_mass
#print axioms ManySpend.PublicCampaign.draw_seed
#print axioms ManySpend.PublicCampaign.walletLaw
