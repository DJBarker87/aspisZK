import AspisPrivacyCertificate63c
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeArithmetic27P PTOP.ComposeFactor39P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- A published native call supplies its reached stage without Glob38.
ADDED `published_added` is the observed publishing branch. -/
theorem native_published_stage63 {C D : Type} (s : CallInputs21 C D) (store : Store) (H : Hash)
    (k : Nat) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s H) (guarded33 s store)).2.outcome = .published k pub) :
    publicPrecheck21 s = true ∧ ∃ st, Reached35 H s 8 0 store k st ∧
      Nonempty (Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub) := by
  have pre : publicPrecheck21 s = true := by
    by_cases hp : publicPrecheck21 s = true
    · exact hp
    · have bad : precheckFailure21 s = .published k pub := by
        simpa only [guarded33, if_neg hp, eval] using published_added
      exact (precheck_not_published21 s ⟨k,pub,bad⟩).elim
  have hp : (eval H (callCode21 s 8 0 store)).2.outcome = .published k pub := by
    simpa only [guarded33, if_pos pre, labelled_call_native36s] using published_added
  obtain ⟨st,reached,attempt⟩ := published_reached62 H s 8 0 store k pub hp
  exact ⟨pre,st,reached,stages27 H s k st pub attempt⟩

/-- The native publishing attempt reads the public anchor even on collision runs.
ADDED `published_added` is the observed publishing branch. -/
theorem native_anchor63 {C D : Type} (s : CallInputs21 C D) (store : Store) (H : Hash)
    (k : Nat) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s H) (guarded33 s store)).2.outcome = .published k pub) :
    traceHash62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 s.publicInput.pubBytes =
      H s.publicInput.pubBytes := by
  obtain ⟨pre,st,reached,⟨q⟩⟩ := native_published_stage63 s store H k pub published_added
  obtain ⟨p⟩ := prelude_source35 H (attemptData7 (backbone21 s).data k st) s.publicInput q.ready q.accepted
  have member : (((k, Block33.statement, 0), s.publicInput.pubBytes), H s.publicInput.pubBytes) ∈
      (eval (nativeLabelHash36s H) (labelledPrelude36s s k st)).1 := by
    unfold labelledPrelude36s
    rw [labelled_prelude_reads36s, p.secrets]
    exact List.mem_append_left _ (List.mem_cons_self)
  have attempt : (((k, Block33.statement, 0), s.publicInput.pubBytes), H s.publicInput.pubBytes) ∈
      (eval (nativeLabelHash36s H) (attempt33 s k st)).1 := by
    rw [labelled_attempt_reads36s]
    exact List.mem_append_left _ member
  have call := reached_labelled39 H s 8 0 store k st reached _ attempt
  have guarded : guarded33 s store = call33 s 8 0 store := by
    unfold guarded33
    rw [if_pos pre]
  rw [← guarded] at call
  exact traceHash_native_mem63 s store H _ call

#print axioms native_published_stage63
#print axioms native_anchor63
end PTOP.AspisPrivacyCertificate62
