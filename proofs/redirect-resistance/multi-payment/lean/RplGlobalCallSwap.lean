import RplCampaignSeedSwap
import RplJointBelowLaw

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
open ManySpend.PublicSampler ManySpend.FiniteTree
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

private theorem extendTable_twice {Q A : Type} (C : Finset Q) (outside : Q → A)
    (old fresh : ↥C → A) :
    extendTable C (extendTable C outside old) fresh = extendTable C outside fresh := by
  funext q
  by_cases h : q ∈ C
  · simp only [extendTable, dif_pos h]
  · simp only [extendTable, dif_neg h]

/-- A total map on CallDraw. It updates BOTH simulator records from the sampled
record, retaining their actual diagonal marginal. Outside D the oracle is kept.
Its action on off-diagonal draws does not assert an off-support inverse. -/
def globalCallSwap (v : PublicView) (anchor : (↥D → State) → State)
    (u : AspisRR.RealSwap.CallDraw Bytes State Seed) : AspisRR.RealSwap.CallDraw Bytes State Seed :=
  let m := campaignSeedSwap pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D blocked cover v anchor ((fun q : ↥D => u.1 q.val),u.2.1)
  (extendTable D u.1 m.1, (m.2,m.2))

/-- The global map restricts exactly to the finite-table seed coupling. -/
theorem globalCallSwap_pack (v : PublicView) (anchor : (↥D → State) → State)
    (outside : Bytes → State) (table : ↥D → State) (seed : Seed) :
    globalCallSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v anchor (extendTable D outside table,(seed,seed)) =
    let m := campaignSeedSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v anchor (table,seed)
    (extendTable D outside m.1,(m.2,m.2)) := by
  simp only [globalCallSwap, extendTable_inside, extendTable_twice]

/-- Exact preservation of the ORIGINAL jlawInd, only below its horizon. -/
theorem globalCallSwap_expectation (v : PublicView) (anchor : (↥D → State) → State)
    (anchorKeep : ∀ j H tape, anchor
      (fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover j H tape).1 = anchor H)
    (n : Nat) (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50) (k : Fin n)
    (test : AspisRR.RealSwap.CallDraw Bytes State Seed → ℚ) :
    ManySpend.FiniteLaw.expectation
      (ManySpend.PublicCampaign.jlawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet k.val)
      (fun u => test (globalCallSwap pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 D blocked cover v anchor u)) =
    ManySpend.FiniteLaw.expectation
      (ManySpend.PublicCampaign.jlawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet k.val) test := by
  simp only [ManySpend.PublicCampaign.jlawInd_below_expectation, globalCallSwap_pack]
  have h := campaignSeedSwap_mass pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D blocked cover v anchor anchorKeep wallet
    (fun z => test (extendTable D rest.outside z.1,(z.2,z.2)))
  exact ManySpend.RplFiniteInstance.transport _ _
    (fun inst : Fintype (↥D → State) =>
      ManySpend.FiniteLaw.expectation (@ManySpend.FiniteLaw.uniformLaw (↥D → State) inst inferInstance)
        (fun H => ManySpend.FiniteLaw.expectation
          (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
          (fun seed =>
            let m := campaignSeedSwap pivot g base words layout tower ext terminal queryPoint foldPoint
              earlyGuard traceGuard guard4 D blocked cover v anchor (H,seed)
            test (extendTable D rest.outside m.1,(m.2,m.2)))) =
      ManySpend.FiniteLaw.expectation (@ManySpend.FiniteLaw.uniformLaw (↥D → State) inst inferInstance)
        (fun H => ManySpend.FiniteLaw.expectation
          (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
          (fun seed => test (extendTable D rest.outside H,(seed,seed))))) h

theorem globalCallSwap_mass (v : PublicView) (anchor : (↥D → State) → State)
    (anchorKeep : ∀ j H tape, anchor
      (fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover j H tape).1 = anchor H)
    (n : Nat) (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50) (k : Fin n)
    (ev : AspisRR.RealSwap.CallDraw Bytes State Seed → Prop) :
    (ManySpend.PublicCampaign.jlawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet k.val).mass
      (fun u => ev (globalCallSwap pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 D blocked cover v anchor u)) =
    (ManySpend.PublicCampaign.jlawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet k.val).mass ev := by
  simp only [ManySpend.FiniteLaw.mass_expectation]
  exact globalCallSwap_expectation pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D blocked cover v anchor anchorKeep n rest wallet k
    (fun u => PTOP.T1AssemblyPivot.indicator (ev u))

end Attempt
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.globalCallSwap_pack
#print axioms ManySpend.Rpl.globalCallSwap_expectation
#print axioms ManySpend.Rpl.globalCallSwap_mass
