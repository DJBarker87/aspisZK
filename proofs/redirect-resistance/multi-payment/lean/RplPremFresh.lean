import RplPremStructural
import SimFreshBound

/-! Exact additive PatchFresh text at 2d69ef36574, BlitzGlueHidden. The raw
Vis tuple is not weakened. StoreScrubToFixedReplay below is an explicit OPEN
transport hypothesis, not a claimed theorem from the store worker. -/
noncomputable section
open Classical HonestCall HonestCall.Rev2
namespace ManySpend.RplPrem.Hidden
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
def shownB (deliver : Bool) (reply : Reply Publication) (q : Q) : Bool :=
  deliver && (match reply with
    | some pub => decide (q ∈ RP.exposed pub)
    | none => false)

abbrev Vis (Publication SimStore Q A : Type) := Option (Reply Publication) × SimStore × OracleState Q A
def hidHit (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (H : Q → A) (s : OracleState Q A)
    (deliver : Bool) (R : Vis Publication SimStore Q A → List Q) (σ : Seed × Seed) : Prop :=
  let w := (preTrace RP i c r x ss σ.1 σ.2).runFrom H s
  ∃ qa ∈ w.result.1.2, shownB RP deliver w.result.1.1 qa.1 = false ∧
    qa.1 ∈ R (if deliver then some w.result.1.1 else none, w.result.2,
      (install i (w.result.1.2.filter fun qb => shownB RP deliver w.result.1.1 qb.1) w.final).1)

noncomputable def PatchFresh (slaw : Nat → Law (Seed × Seed)) (eps delta : ℚ) : Prop :=
  ∀ (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (H : Q → A) (s : OracleState Q A)
    (deliver : Bool) (m : Nat) (R : Vis Publication SimStore Q A → List Q),
    (∀ v, (R v).length ≤ m) →
    (slaw i).mass (hidHit RP i c r x ss H s deliver R) ≤ m * eps + delta
end ManySpend.RplPrem.Hidden
end

noncomputable section
open Classical
namespace ManySpend.RplPrem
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
open PTOP.AspisPrivacyCertificate62

variable (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)

variable (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)

variable (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

set_option hygiene false in
local notation "RP" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges


open ManySpend.PublicProvider
open PTOP.ComposeFactor33P


open ManySpend.Rpl


open ManySpend.FiniteLaw

def eps : ℚ := 1 / (2 : ℚ)^186 + 107080 / (2 : ℚ)^256

theorem hEps : 0 ≤ eps := by unfold eps; positivity

/-- OPEN hypothesis: joint raw-store/oracle-state scrub AND transfer of RP_L's
replaced top addresses to the original fixed-list replay law. A next-call
store equality alone does not supply this inequality. Every quantifier is
retained, including arbitrary stores, oracles, states and coin ordinals. -/
def StoreScrubToFixedReplay (exposed : Wire → List Bytes)
    (slaw : Nat → Law ((S pivot g base words layout tower ext terminal queryPoint foldPoint) ×
      (S pivot g base words layout tower ext terminal queryPoint foldPoint)))
    (wallet : Law PC50) (deltaFresh : ℚ) : Prop :=
  ∀ (i : Nat) (c : Unit) (r : Request) (x : AspisRR.Public) (ss : WalletStore)
    (H : Bytes → State) (s : OracleState Bytes State) (deliver : Bool) (m : Nat)
    (R : Hidden.Vis Wire WalletStore Bytes State → List Bytes),
    (∀ v, (R v).length ≤ m) →
    ∃ L : List Bytes, L.length ≤ m ∧
      (slaw i).mass (Hidden.hidHit (RP exposed) i c r x ss H s deliver R) ≤
        expectation (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
          (fun seed => indicator (∃ z ∈ outputReads62
            (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
              earlyGuard traceGuard guard4 (adapterView variant available x ss) seed.simCoins
                (effective s.patches H x.pubBytes) id seed.publicTape), z.1 ∈ L)) + deltaFresh

/-- Conditional additive interface; no positivity or numerical bound for the
scrub charge is asserted. NonceAtom is the existing wallet marginal premise. -/
theorem hFresh (exposed : Wire → List Bytes)
    (slaw : Nat → Law ((S pivot g base words layout tower ext terminal queryPoint foldPoint) ×
      (S pivot g base words layout tower ext terminal queryPoint foldPoint)))
    (wallet : Law PC50) (hN : ManySpend.SimFresh.NonceAtom wallet) (deltaFresh : ℚ)
    (hStoreScrub : StoreScrubToFixedReplay pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed slaw wallet deltaFresh) :
    Hidden.PatchFresh (RP exposed) slaw eps deltaFresh := by
  intro i c r x ss H s deliver m R hR
  obtain ⟨L,hL,hS⟩ := hStoreScrub i c r x ss H s deliver m R hR
  have hf := ManySpend.SimFresh.simFresh_raw pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 wallet hN (adapterView variant available x ss)
      (effective s.patches H x.pubBytes) L
  rw [ManySpend.SimFresh.epsPProved_eq] at hf
  have hLm : (L.length : ℚ) ≤ m := by exact_mod_cast hL
  have hbound := hf.trans (mul_le_mul_of_nonneg_right hLm hEps)
  change _ ≤ (m : ℚ) * eps at hbound
  linarith

end Simulator
end ManySpend.RplPrem
end
#print axioms ManySpend.RplPrem.hEps
#print axioms ManySpend.RplPrem.hFresh
