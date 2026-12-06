import RplInstSwapCloseCore
import RplSwapInterface

/-! Thin `SwapClose` wrapper over `RplInstSwapCloseCore.swapClose_off_bad_raw`,
split out so the heavy replay proof compiles without `AspisRRRealSwap` in memory. -/
noncomputable section
open Classical
namespace ManySpend.RplSwapClose
open V1Close PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P
open PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P
open PTOP.ComposeObligations26P PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRR.Fixed HonestCall HonestCall.Rev2 HonestCall.RevPublic AspisRR.RealSwap
open ManySpend.Rpl ManySpend.RplCoupling ManySpend.RplOrdered ManySpend.FiniteTree ManySpend.TraceFold
open ManySpend.PublicSampler ManySpend.PublicProvider
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (family : Nat → Witness F) (policy : Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (D : Finset Bytes)
    (cover : attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ D)

set_option hygiene false in
local notation "Seed" => ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint
set_option hygiene false in
local notation "RP" => ManySpend.PublicProvider.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges
set_option hygiene false in
local notation "RPL" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges

theorem swapClose_off_bad (exposed : Wire → List Bytes)
    (outside : Bytes → State)
    (i : Nat) (c : Unit) (r : Request) (x : AspisRR.Public) (ss : WalletStore)
    (s : OracleState Bytes State) (H : ↥D → State) (seed : Seed)
    (hGood : ¬ SwapBad pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available D x ss s
      (callAnchor D outside s x.pubBytes H) seed) :
    let u : CallDraw Bytes State Seed := (extendTable D outside H, (seed, seed))
    let v := callSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D cover (adapterView variant available x ss) outside s x.pubBytes u
    SwapClose (RP exposed) (RPL exposed) i c r x ss s u v :=
  swapClose_off_bad_raw pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges D cover
    exposed outside i c r x ss s H seed hGood

end Simulator
end ManySpend.RplSwapClose
end
#print axioms ManySpend.RplSwapClose.swapClose_off_bad
