import AspisPrivacyCertificate63g16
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


section Native
variable {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (precheck_added : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached_added : Reached35 H s 8 0 store k target) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target) (attemptData7 (backbone21 s).data k target) pub)

attribute [local irreducible] PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
include precheck_added reached_added stage_added

/-- Full native transcript replay: every pair is faithful and is an original read. -/
theorem native_transcript63 :
    ∀ e ∈ transcriptLogX s.publicInput pub (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k),
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro e member_added
  let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
  change e ∈ transcriptReads10 s.publicInput g at member_added
  simp only [transcriptReads10,List.mem_append,List.mem_singleton,List.mem_flatMap,List.mem_range] at member_added
  rcases member_added with (((((start | sem) | openStart) | opening) | scan) | rho)
  · subst e
    exact native_transcript_start63 H s store precheck_added k target reached_added pub stage_added
  · obtain ⟨row,hr,hm⟩ := sem
    exact native_semantic63 H s store precheck_added k target reached_added pub stage_added row hr e hm
  · subst e
    exact (native_opening_start63 H s store precheck_added k target reached_added pub stage_added).2
  · obtain ⟨row,hr,hm⟩ := opening
    have range := List.mem_range'_1.mp hr
    by_cases early : row < 30
    · let i : Fin 3 := ⟨row-27,by omega⟩
      have eq : 27+i.val = row := by dsimp [i]; omega
      have both := native_opening_first63 H s store precheck_added k target reached_added pub stage_added i
      rw [eq] at both
      exact both e hm
    · have eq : row = 30 := by omega
      subst row
      exact native_opening_thirty63 H s store precheck_added k target reached_added pub stage_added e hm
  · exact native_scanner63 H s store precheck_added k target reached_added pub stage_added e scan
  · exact native_rho63 H s store precheck_added k target reached_added pub stage_added e rho

end Native

/-- All 1437 native replay pairs are faithful original-call reads, including on collision runs.
ADDED `published_added` is the observed branch; all stage hypotheses are discharged. -/
theorem native_replay63 {C D : Type} (s : CallInputs21 C D) (store : Store) (H : Hash)
    (k : Nat) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s H) (guarded33 s store)).2.outcome = .published k pub) :
    ∀ e ∈ replayLogX s.publicInput pub s.variant (H s.publicInput.pubBytes) (s.data k).coins.1
      (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)
      (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k),
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  obtain ⟨precheck,st,reached,⟨stage⟩⟩ := native_published_stage63 s store H k pub published_added
  intro e he
  simp only [replayLogX,List.mem_append] at he
  rcases he with ((ht | hl) | hf) | hh
  · exact native_transcript63 H s store precheck k st reached pub stage e ht
  · exact native_leaves63 H s store precheck k st reached pub stage e hl
  · exact native_forest63 H s store precheck k st reached pub stage e hf
  · exact native_head63 s store H k pub published_added e hh

#print axioms native_transcript63
#print axioms native_replay63
end PTOP.AspisPrivacyCertificate62
end
