import V1ConsistentHelper
import ComposeCheckZeroSafePrelude

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeCheckZero PTOP.ComposeInstance44P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode

/-- Entry and installed helper reachability give ONE actual Hash execution
with accepted prelude and successful semantic prefix. No successful path or
Hash-consistency assumption is added to this intermediate theorem. -/
theorem entered_consistent_prefix {C D : Type} (s : CallInputs21 C D) (store : Store)
    (guard : sourcePublicCheck s.publicInput = true)
    (entry : EntersMaterial44 s store) (helper : HelperReachable s) :
    let d := attemptData7 (backbone21 s).data 0 store
    ∃ (H : Hash) (ready : Ready),
      (eval H (preludeProgram14m d s.publicInput)).2.outcome = .Accepted ready ∧
      ∀ prior, ∃ sem,
        (eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins
          (eval H (preludeProgram14m d s.publicInput)).2.store ready
          (lastState3 (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2)
          prior s.helper (Semantic.applyPadding (s.padding (restrictReady21 ready)))
          (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome = .success sem := by
  intro d
  obtain ⟨sec,hsec,hfresh⟩ := env_none44 _ _ _ entry
  have fresh : ∀ old ∈ d.store, old.2 ≠ sec.nonce := by
    intro old hold he
    exact hfresh ⟨old,hold,he⟩
  obtain ⟨H,_,_,ready,_,_,_,_,ha⟩ :=
    exists_safe_source_accepted_prelude s store guard d sec hsec fresh
  obtain ⟨lambda,chi,raw,hs,hh,hp,hlen,hsum⟩ := helper (restrictReady21 ready)
  obtain ⟨K,hpre,_,hsem⟩ := consistent_helper_after_prelude d s.publicInput guard H ready ha
    s.helper (Semantic.applyPadding (s.padding (restrictReady21 ready)))
    (backbone21 s).encodeC2 (backbone21 s).maskSum
    (Semantic.sample lambda) (Semantic.sample chi) raw hs hh hp hlen hsum
  exact ⟨K,ready,by rw [hpre]; exact ha,hsem⟩

#print axioms entered_consistent_prefix
end V1Close
