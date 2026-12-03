import PublicSamplerStoreCoupling
import PublicStoreCommonExtension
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

/-- The coupled calls append exactly the same owned reservations to their
different incoming stores. This covers public terminals and exhaustion, not
just publishing outcomes; the stopping index is coupled pointwise. -/
theorem callStore_common_extension {Pi : Type} (v w : PublicView) (pc : PC50) (dig : State)
    (publicEq : v.publicInput = w.publicInput) (variantEq : v.variant = w.variant)
    (available : v.walletLocal.available = w.walletLocal.available)
    (same : SameAt (SelectedKeys pc) v.walletLocal.store w.walletLocal.store)
    (publish0 : PVSim.Causal.Publication → Pi)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    ∃ extra,
      callStore pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
        v pc dig publish0 tape = v.walletLocal.store ++ extra ∧
      callStore pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
        w pc dig publish0 tape = w.walletLocal.store ++ extra ∧
      ∀ e ∈ extra, SelectedKeys pc e.2 := by
  have outcomes := callOutcome_same_at pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v w pc dig publicEq variantEq available same publish0 tape
  simp only [callStore,outcomes]
  exact store_at_common_extension v w pc dig available same _

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.callStore_common_extension
