import AspisPrivacyCertificate63e
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv


/-- The precommit event in the native trace. ADDED `precheck_added`,
`reached_added`, `stage_added` are supplied by native_published_stage63. -/
theorem native_precommit_event63 {C D : Type} (s : CallInputs21 C D) (store : Store) (H : Hash)
    (precheck_added : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached_added : Reached35 H s 8 0 store k target) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) pub) :
    let a := (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) (s.data k).coins.1).address
    (((k, Block33.precommit, 0), a), H a) ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1 := by
  intro a
  obtain ⟨p⟩ := prelude_source35 H (attemptData7 (backbone21 s).data k target) s.publicInput stage_added.ready stage_added.accepted
  have nonce := get_secrets_nonce36s _ _ _ p.secrets
  have member : (((k, Block33.precommit, 0), a), H a) ∈
      (eval (nativeLabelHash36s H) (labelledPrelude36s s k target)).1 := by
    unfold labelledPrelude36s
    rw [labelled_prelude_reads36s, p.secrets]
    apply List.mem_append_left
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    right
    simp only [attemptData7, backbone21] at nonce
    simp only [a, attemptData7, backbone21, nonce]
  have attempt : (((k, Block33.precommit, 0), a), H a) ∈
      (eval (nativeLabelHash36s H) (attempt33 s k target)).1 := by
    rw [labelled_attempt_reads36s]
    exact List.mem_append_left _ member
  have call := reached_labelled39 H s 8 0 store k target reached_added _ attempt
  have guard : guarded33 s store = call33 s 8 0 store := by unfold guarded33; rw [if_pos precheck_added]
  rw [← guard] at call
  exact call

/-- Both native replay head pairs are faithful original reads, including on collision runs.
ADDED `published_added` is the observed publishing branch. -/
theorem native_head63 {C D : Type} (s : CallInputs21 C D) (store : Store) (H : Hash)
    (k : Nat) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s H) (guarded33 s store)).2.outcome = .published k pub) :
    ∀ e ∈ headReadsX s.publicInput s.variant (H s.publicInput.pubBytes) (s.data k).coins.1
      (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k),
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  obtain ⟨precheck,st,reached,⟨stage⟩⟩ := native_published_stage63 s store H k pub published_added
  let es := (eval (nativeLabelHash36s H) (guarded33 s store)).1
  let a := (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) (s.data k).coins.1).address
  have first := native_precommit_event63 s store H precheck k st reached pub stage
  have firstVal : nativeReader62 es k .precommit 0 = H a :=
    nativeReader_mem63 s store H _ first
  obtain ⟨ev,hev,lab,addr,val⟩ := native_binding_event63 s store H precheck k st reached pub stage
  have secondVal : nativeReader62 es k .sourceBinding 1 = ev.2 := by
    have core := nativeReader_mem63 s store H ev hev
    simpa only [lab] using core
  dsimp only [es,a] at firstVal secondVal
  intro e he
  simp only [headReadsX,firstVal,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact ⟨rfl,List.mem_map.mpr ⟨_,first,rfl⟩⟩
  · rw [secondVal]
    refine ⟨?_,List.mem_map.mpr ⟨ev,hev,?_⟩⟩
    · rw [← addr]
      exact eval_value63 (nativeLabelHash36s H) (guarded33 s store) ev hev
    · exact Prod.ext addr rfl

#print axioms native_precommit_event63
#print axioms native_head63
end PTOP.AspisPrivacyCertificate62
end
