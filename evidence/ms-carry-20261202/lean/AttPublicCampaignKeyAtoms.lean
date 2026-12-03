/- Attempt-count port of PublicCampaignKeyAtoms.lean at b9abdd62844.
Source SHA-256: df3e213740b166397e5b0ceffaa0259c03ea5ab3a61a4a2b6919d51ed8f5ccd0.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicCampaignKeyAtoms
import AttPublicSimFiniteLaw
import AttPublicCampaignSelected
import AttPublicCampaignKeys
import PublicSeedKeyLaw
import PublicCampaignSelected
import PublicCampaignKeys

noncomputable section
open Classical
namespace ManySpend.AttPublicCampaign
open ManySpend.PublicCampaign hiding draw_key draw_replace law_cross_key_atom law_initial_key_atom law_nonce_bound law_selected prefix_selected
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


/-- Collision against any value determined by the shared table and all
other seeds. The replacement test is explicit, so independence is not inferred
from wallet marginals alone. -/
theorem law_nonce_bound (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (k : Fin n) (world : World) (a : Fin PTOP.CallLawPivot.K)
    (event : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Prop)
    (target : (↥D → State) → (Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) → State)
    (independent : ∀ table other selected,
      event (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table
        (replaceSeed other k selected)) ↔
      nonceCoordinate pivot g base words layout tower ext terminal queryPoint foldPoint world a selected = target table other) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest (walletLaw mu nu keys)).mass event ≤
      1 / (2 : ℚ)^190 := by
  rw [law_selected pivot g base words layout tower ext terminal queryPoint foldPoint D n rest (walletLaw mu nu keys) k event]
  apply expectation_le_const
  intro table
  apply expectation_le_const
  intro other
  have eq : (fun selected => indicator (event
      (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table
        (replaceSeed other k selected)))) =
      (fun selected => indicator
        (nonceCoordinate pivot g base words layout tower ext terminal queryPoint foldPoint world a selected = target table other)) := by
    funext selected
    rw [independent]
  rw [eq]
  exact seed_nonce_bound pivot g base words layout tower ext terminal queryPoint foldPoint mu nu keys world a _

theorem draw_key (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (table : ↥D → State) (seeds : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (i : Fin n) (mode : Nat → World) (a : Fin PTOP.CallLawPivot.K) :
    AttPublicKeys.coins pivot g base words layout tower ext terminal queryPoint foldPoint mode
      (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table seeds) i.val (a,.nonce) =
    nonceCoordinate pivot g base words layout tower ext terminal queryPoint foldPoint (mode i.val) a (seeds i) := by
  cases h : mode i.val <;> simp [AttPublicKeys.coins,nonceCoordinate,drawOf,seedAt,i.isLt,h]

theorem law_initial_key_atom (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (k : Fin n) (mode : Nat → World) (a : Fin PTOP.CallLawPivot.K) (value : State) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest (walletLaw mu nu keys)).mass
      (fun d => AttPublicKeys.coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d k.val (a,.nonce) = value) ≤
      1 / (2 : ℚ)^190 := by
  apply law_nonce_bound pivot g base words layout tower ext terminal queryPoint foldPoint
    D n rest mu nu keys k (mode k.val) a _ (fun _ _ => value)
  intro table other selected
  rw [draw_key,replaceSeed_at]

theorem law_cross_key_atom (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (k j : Fin n) (ne : j ≠ k) (mode : Nat → World) (a b : Fin PTOP.CallLawPivot.K) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest (walletLaw mu nu keys)).mass
      (fun d => AttPublicKeys.coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d k.val (a,.nonce) =
        AttPublicKeys.coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d j.val (b,.nonce)) ≤
      1 / (2 : ℚ)^190 := by
  apply law_nonce_bound pivot g base words layout tower ext terminal queryPoint foldPoint
    D n rest mu nu keys k (mode k.val) a _
    (fun _ other => nonceCoordinate pivot g base words layout tower ext terminal queryPoint foldPoint (mode j.val) b (other j))
  intro table other selected
  rw [draw_key,draw_key,replaceSeed_at,replaceSeed_other other k j selected ne]

end Simulator
end ManySpend.AttPublicCampaign
end
#print axioms ManySpend.AttPublicCampaign.law_nonce_bound
#print axioms ManySpend.AttPublicCampaign.draw_key
#print axioms ManySpend.AttPublicCampaign.law_initial_key_atom
#print axioms ManySpend.AttPublicCampaign.law_cross_key_atom
