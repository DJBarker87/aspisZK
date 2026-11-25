import ComposeReplayXe

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReplayX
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


theorem nativeAttempt_length_gtX {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (target : Store) (pub : Publication)
    (q : Stage27 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) pub) :
    1437 < (eval (nativeLabelHash36s H) (attempt33 s k target)).1.length := by
  have bound := nativePrefix_length_gtX H s k target pub q
  rw [labelled_attempt_reads36s, List.length_append]
  rw [labelled_after_native_program36s, labelled_after_reads36s]
  simp only [List.length_append, mark_reads_length36s]
  change 1437 < _ + ((sourceTranscript36s H s k target).1.length + _ + _)
  omega

theorem replay_ne_nativeAttemptX {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (target : Store) (pub : Publication)
    (q : Stage27 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) pub)
    (variant : PVSim.Prelude.Byte) (pv nonce : State) (tc : Reader40) (tr : Block33 → Nat → State)
    (count : pub.openings.length = 22) (shape : ∀ q ∈ pub.openings, pathShapeX q) :
    replayLogX s.publicInput pub variant pv nonce tc tr ≠
      ((eval (nativeLabelHash36s H) (attempt33 s k target)).1.map fun e => (e.1.2, e.2)) := by
  intro eq
  have h := congrArg List.length eq
  rw [replayLogX_length _ _ _ _ _ _ _ count shape, List.length_map] at h
  have bound := nativeAttempt_length_gtX H s k target pub q
  omega

#print axioms nativeAttempt_length_gtX
#print axioms replay_ne_nativeAttemptX
end PTOP.ComposeReplayX
end
