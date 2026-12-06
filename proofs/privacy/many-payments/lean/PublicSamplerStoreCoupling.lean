import PublicSimulatorStoreLaw
import PublicCallSampler

set_option autoImplicit false
noncomputable section
open Classical
namespace ManySpend.PublicSampler
open V1Close PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeTerminal31P PTOP.ComposeInstance42P PTOP.AspisPrivacyCertificate50P
open PTOP.ComposeChallenge40P PTOP.ProtocolRecords PTOP.SpecAttemptPivot
open PTOP.LateRowsPivot PTOP.T1AssemblyPivot
open ManySpend.LocalReservation ManySpend.PublicStore
attribute [local irreducible] Finset.univ callExpectation

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : LinkModel.TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

/-- Pointwise, not merely marginal, public attempt coupling under agreement
on the selected key coordinates. The same public draw is reused on both sides. -/
theorem attemptDraw_same_at {Pi : Type} (v w : PublicView) (pc : PC50) (dig : State)
    (publicEq : v.publicInput = w.publicInput) (variantEq : v.variant = w.variant)
    (available : v.walletLocal.available = w.walletLocal.available)
    (same : SameAt (SelectedKeys pc) v.walletLocal.store w.walletLocal.store)
    (publish0 : PVSim.Causal.Publication → Pi) (k : Nat)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
      v pc dig publish0 k seed =
    attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
      w pc dig publish0 k seed := by
  simp only [attemptDraw,environment_same v w pc dig available same,
    publication_same g base words tower ext v w publicEq variantEq]

/-- The same tape produces the same internal stopping index and outcome. -/
theorem callOutcome_same_at {Pi : Type} (v w : PublicView) (pc : PC50) (dig : State)
    (publicEq : v.publicInput = w.publicInput) (variantEq : v.variant = w.variant)
    (available : v.walletLocal.available = w.walletLocal.available)
    (same : SameAt (SelectedKeys pc) v.walletLocal.store w.walletLocal.store)
    (publish0 : PVSim.Causal.Publication → Pi)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
      v pc dig publish0 tape =
    callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
      w pc dig publish0 tape := by
  have attempts := funext (fun k => funext (fun seed =>
    attemptDraw_same_at pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v w pc dig publicEq variantEq available same publish0 k seed))
  unfold callOutcome
  rw [attempts]

theorem callDraw_same_at {Pi : Type} (v w : PublicView) (pc : PC50) (dig : State)
    (publicEq : v.publicInput = w.publicInput) (variantEq : v.variant = w.variant)
    (available : v.walletLocal.available = w.walletLocal.available)
    (same : SameAt (SelectedKeys pc) v.walletLocal.store w.walletLocal.store)
    (publish0 : PVSim.Causal.Publication → Pi)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    callDraw pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
      v pc dig publish0 tape =
    callDraw pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
      w pc dig publish0 tape := by
  exact congrArg modelOutput31 (callOutcome_same_at pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v w pc dig publicEq variantEq available same publish0 tape)

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.attemptDraw_same_at
#print axioms ManySpend.PublicSampler.callOutcome_same_at
#print axioms ManySpend.PublicSampler.callDraw_same_at
