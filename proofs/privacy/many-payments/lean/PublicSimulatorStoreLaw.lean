import PublicSimulatorStoreCore
import V1Simulator

set_option autoImplicit false
noncomputable section
open Classical
namespace ManySpend.PublicStore
open V1Close PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeTerminal31P PTOP.ComposeInstance42P PTOP.AspisPrivacyCertificate50P
open PTOP.ComposeChallenge40P PTOP.ProtocolRecords PTOP.SpecAttemptPivot
open PTOP.LateRowsPivot PTOP.T1AssemblyPivot
open ManySpend.LocalReservation
attribute [local irreducible] Finset.univ callExpectation

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : LinkModel.TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

theorem publication_same {Pi : Type} (v w : PublicView)
    (publicEq : v.publicInput = w.publicInput) (variantEq : v.variant = w.variant)
    (publish0 : PVSim.Causal.Publication → Pi) (dig nonce : State) (tc : Reader40)
    (fields : URecord F 22 × V F E 10 64 22) (tr : PublicTR (decodePublic40 tc).queries → State) :
    publicPublication g (canonicalRep22 base words tower) ext v publish0 dig nonce tc fields tr =
    publicPublication g (canonicalRep22 base words tower) ext w publish0 dig nonce tc fields tr := by
  simp only [publicPublication,publicPublish,publicEq,variantEq]

/-- Full public simulator law, including retries, terminal tags and the raw
publication/replay, is insensitive to foreign nonces absent from this call's
coordinates. History need not agree; availability remains explicit. -/
theorem simLaw_same_at {Pi : Type} (v w : PublicView) (pc : PC50) (dig : State)
    (publicEq : v.publicInput = w.publicInput) (variantEq : v.variant = w.variant)
    (available : v.walletLocal.available = w.walletLocal.available)
    (same : SameAt (SelectedKeys pc) v.walletLocal.store w.walletLocal.store)
    (publish0 : PVSim.Causal.Publication → Pi)
    (test : Observation31 (Pi × List (Bytes × State)) → Prop) :
    simLaw pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
      v pc dig publish0 test =
    simLaw pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
      w pc dig publish0 test := by
  have attempts : simAttemptExpect pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig publish0 =
      simAttemptExpect pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 w pc dig publish0 := by
    funext k observe
    simp only [simAttemptExpect,environment_same v w pc dig available same,
      publication_same g base words tower ext v w publicEq variantEq]
  unfold simLaw
  rw [attempts]

/-- Concrete foreign-store deletion is justified only by coordinate
disjointness. off_keyClash_foreign supplies it once provenance is established. -/
theorem simLaw_remove_foreign {Pi : Type} (v : PublicView) (pc : PC50) (dig : State)
    (own foreign : Store) (apart : ∀ e ∈ foreign, ¬ SelectedKeys pc e.2)
    (publish0 : PVSim.Causal.Publication → Pi)
    (test : Observation31 (Pi × List (Bytes × State)) → Prop) :
    simLaw pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
      {v with walletLocal := {v.walletLocal with store := own ++ foreign}} pc dig publish0 test =
    simLaw pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
      {v with walletLocal := {v.walletLocal with store := own}} pc dig publish0 test :=
  simLaw_same_at pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
    {v with walletLocal := {v.walletLocal with store := own ++ foreign}}
    {v with walletLocal := {v.walletLocal with store := own}}
    pc dig rfl rfl rfl (sameAt_remove_foreign _ own foreign apart) publish0 test

end ManySpend.PublicStore
end
#print axioms ManySpend.PublicStore.publication_same
#print axioms ManySpend.PublicStore.simLaw_same_at
#print axioms ManySpend.PublicStore.simLaw_remove_foreign
