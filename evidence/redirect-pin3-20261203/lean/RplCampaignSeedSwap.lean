import RplSelectedTapeSwap
import AspisPublicCampaignLaw

noncomputable section
open Classical
namespace ManySpend.Rpl
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeArithmetic27P
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.PublicSampler
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section Attempt
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

attribute [local irreducible] publicTRPositions treeTasks taskAddressCarrier generatedAddressCarrier
attribute [local irreducible] publicTCReader supportT Finset.univ attemptAddressCarrier
variable (D : Finset Bytes) (blocked : Finset ↥D)
    (cover : attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ D)

set_option hygiene false in
local notation "Seed" => ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint

/-- Both wallet coin blocks are retained; only the public tape and oracle move. -/
def campaignSeedSwap (v : PublicView) (anchor : (↥D → State) → State)
    (z : (↥D → State) × Seed) : (↥D → State) × Seed :=
  let m := selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D blocked cover v z.2.simCoins anchor (z.1,z.2.publicTape)
  (m.1, {z.2 with publicTape := m.2})

theorem campaignSeedSwap_realCoins (v : PublicView) (anchor : (↥D → State) → State)
    (z : (↥D → State) × Seed) :
    (campaignSeedSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v anchor z).2.realCoins = z.2.realCoins := rfl

theorem campaignSeedSwap_simCoins (v : PublicView) (anchor : (↥D → State) → State)
    (z : (↥D → State) × Seed) :
    (campaignSeedSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v anchor z).2.simCoins = z.2.simCoins := rfl

/-- The complete campaign seed has its original law, jointly with the oracle.
This keeps both coin blocks and all nonselected attempt records correlated
exactly as in PublicCampaign.seedLaw. -/
theorem campaignSeedSwap_mass (v : PublicView) (anchor : (↥D → State) → State)
    (anchorKeep : ∀ j H tape, anchor
      (fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover j H tape).1 = anchor H)
    (wallet : HonestCall.Law PC50) (test : ((↥D → State) × Seed) → ℚ) :
    ManySpend.FiniteLaw.expectation (ManySpend.FiniteLaw.uniformLaw (↥D → State)) (fun H =>
      ManySpend.FiniteLaw.expectation
        (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
        (fun seed => test (campaignSeedSwap pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 D blocked cover v anchor (H,seed)))) =
    ManySpend.FiniteLaw.expectation (ManySpend.FiniteLaw.uniformLaw (↥D → State)) (fun H =>
      ManySpend.FiniteLaw.expectation
        (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
        (fun seed => test (H,seed))) := by
  simp only [ManySpend.PublicCampaign.seedLaw, ManySpend.FiniteLaw.expectation_bind, ManySpend.FiniteLaw.expectation_push]
  conv_lhs => rw [ManySpend.FiniteLaw.expectation_comm (ManySpend.FiniteLaw.uniformLaw (↥D → State)) wallet]
  conv_rhs => rw [ManySpend.FiniteLaw.expectation_comm (ManySpend.FiniteLaw.uniformLaw (↥D → State)) wallet]
  apply congrArg (ManySpend.FiniteLaw.expectation wallet)
  funext real
  conv_lhs => rw [ManySpend.FiniteLaw.expectation_comm (ManySpend.FiniteLaw.uniformLaw (↥D → State)) wallet]
  conv_rhs => rw [ManySpend.FiniteLaw.expectation_comm (ManySpend.FiniteLaw.uniformLaw (↥D → State)) wallet]
  apply congrArg (ManySpend.FiniteLaw.expectation wallet)
  funext sim
  have seedE : ManySpend.FiniteLaw.expectation
      (publicSeedLaw pivot g base words layout tower ext terminal queryPoint foldPoint) =
      seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint := by
    funext probe
    exact expectation_publicSeedLaw pivot g base words layout tower ext terminal queryPoint foldPoint probe
  simpa only [ManySpend.FiniteLaw.expectation_uniform, publicTapeLaw, expectation_tapeLaw, seedE,
    campaignSeedSwap] using
    selectedTapeSwap_mass pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v sim anchor anchorKeep
      (fun z => test (z.1,⟨real,sim,z.2⟩))

end Attempt
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.campaignSeedSwap_realCoins
#print axioms ManySpend.Rpl.campaignSeedSwap_simCoins
#print axioms ManySpend.Rpl.campaignSeedSwap_mass
