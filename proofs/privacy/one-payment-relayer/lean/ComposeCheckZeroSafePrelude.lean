import ComposeCheckZeroSafeSource
import ComposeCheckZeroPreludeSampler

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PrivacyGame PrivacyGame.Chain
open ComposeFactor33P ComposeFactor38P ComposeCollision30P ComposeArithmetic25P
open ComposeWidths35P ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The safe native oracle also admits the actual causal prelude. The
entropy and nonce-reservation facts are explicit and independent of arithmetic
validity; no prelude-success or no-collision conclusion is a premise. -/
theorem exists_safe_source_accepted_prelude {C D : Type}
    (s : CallInputs21 C D) (store : Store) (guard : sourcePublicCheck s.publicInput = true)
    (d : AttemptData) (sec : Secrets) (hsec : getSecrets d.coins d.available = .ok sec)
    (fresh_added : ∀ old ∈ d.store, old.2 ≠ sec.nonce) :
    ∃ (H : Hash) (used : Finset State) (r : Res38 (AdS38 s store) CallResult21) (ready : Ready),
      used.card ≤ 28423216 ∧
      SafeCheckCache (sourceShared35 s store) (fun _ => zero) (kfn38 s store) zero used r.cache ∧
      eval (nativeLabelHash36s H) (guarded33 s store) = (r.evs.map (fun e => (e.ra,e.val)),r.out) ∧
      ¬ CollEv38 (kfn38 s store) r.evs ∧
      (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome = .Accepted ready := by
  obtain ⟨H,used,r,hcount,hcache,heval,hcoll,hblocks⟩ := exists_safe_source_hash s store guard
  obtain ⟨ready,hready⟩ := prelude_accepts_zero_streams H ⟨s.publicInput,d.variant⟩ d.witness
    d.coins (eraseEncoder d.encoder) d.available d.store sec hsec fresh_added hblocks
  refine ⟨H,used,r,finiteReady ready,hcount,hcache,heval,hcoll,?_⟩
  rw [preludeCode_eval]
  simp only [finiteResult,finiteOutcome,hready]

#print axioms exists_safe_source_accepted_prelude
end PTOP.ComposeCheckZero
end
