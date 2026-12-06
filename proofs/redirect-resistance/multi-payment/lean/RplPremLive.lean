import RplPremReads

/-! Native-carrier core of hLive. The exact SimLiveBelow consumes CProg Input,
so its campaign instantiation additionally needs the publication-carrier bridge. -/
noncomputable section
open Classical HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealNativeDead ManySpend.Rpl
namespace ManySpend.RplPrem
variable {R : Type}
def LiveBound : Nat → Program Bytes State R → Prop
  | _, .done _ => True
  | n, .ask q next => ∃ m, (if NativeShape q then 0 else 1) + m ≤ n ∧ ∀ a, LiveBound m (next a)

theorem native_live_zero (p : Program Bytes State R) (h : ReadsOnly NativeShape p) : LiveBound 0 p := by
  induction p with
  | done _ => trivial
  | ask q next ih => exact ⟨0, by simp only [if_pos h.1]; omega, fun a => ih a (h.2 a)⟩
end ManySpend.RplPrem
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


open AspisRR.RealNativeDead

theorem hLive_per_call (i : Nat) (c : Unit) (r : Request) (x : AspisRR.Public)
    (sample : SS pivot g base words layout tower ext terminal queryPoint foldPoint) (st : WalletStore)
    (seed : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    LiveBound 1 ((ManySpend.Rpl.phases pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 serialize variant available).code i c r x sample st seed) := by
  refine ⟨0, ?_, fun dig => ?_⟩
  · split <;> omega
  · apply native_live_zero
    apply adapterProgram_native pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 serialize variant available x st sample.1 sample.2 dig
    intro j pub replay hp
    exact callDraw_canonical pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x st) sample.1 dig sample.2 j pub replay hp

end Simulator
end ManySpend.RplPrem
end
#print axioms ManySpend.RplPrem.native_live_zero
#print axioms ManySpend.RplPrem.hLive_per_call
