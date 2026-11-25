import ComposeReplayXhl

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
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
local infix:25 " ≃ₑ " => _root_.Equiv


/-- Native slots of the thirteen semantic rows following the C2 forest. -/
theorem semantic_later_slotsX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : Publication) (q : Stage27 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st) pub) (i : Nat) (hi : i < 13) (phase : Fin 3) :
    let d := attemptData7 (backbone21 s).data k st
    let c2 := (eval H (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId d.coins.1) q.ready q.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) 18)).2.1
    let messages := Semantic.payloads c2 ((backbone21 s).maskSum (restrictReady q.ready) q.sem.helper)
    let a := semanticRowAddress36s H (startAddrX H s k st q.ready) messages (2+i) phase
    (sourceTranscript36s H s k st).1[B40+5+3*i+phase.val]? = some (a, H a) := by
  intro d c2 messages a
  have T := prefix_accepted_reads36s H d s.publicInput s.history s.helper
    (paddingAt14m H (backbone21 s) (padding21 s) d)
    (backbone21 s).encodeC2 (backbone21 s).maskSum
    (eval H (preludeProgram14m d s.publicInput)) q.ready q.accepted
  have semantic := q.semantic
  rw [sem_run40] at semantic
  obtain ⟨hs, hhs, reads⟩ := semantic_success_reads47 _ _ _ _ _ _ _ _ _ _ _ _ _ semantic
  subst hs
  have cnt : (eval H (treeCode s.publicInput (input (nonceId d.coins.1) q.ready) 18)).1.length = A40 := by
    rw [c1_full_count36s, height18_count36s, A40_eq]
  have cnt2 : (eval H (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId d.coins.1) q.ready q.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) 18)).1.length = PModel.offset 18 19 :=
    native_tree_count36s s.publicInput H
      (Semantic.c2Input (nonceId d.coins.1) q.ready q.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) .c2 18
  have cnt6 := two_rows_count36s s.publicInput H (row0StateX H s k st q.ready)
  unfold row0StateX at cnt6
  have start := row0_start_stateX H s k st q.ready
  unfold row0StateX at start
  change (sourceTranscript36s H s k st).1 = _ at T
  rw [T, show B40+5+3*i+phase.val = A40+(6+PModel.offset 18 19+(3*i+phase.val)) by
    have aa := A40_eq; have bb := B40_eq; have cc := height18_count36s; omega, app_slot40 _ _ A40 _ cnt]
  change (eval H (semanticCode _ _ _ _ _ _ _ _ _ _ _)).1[_]? = _
  rw [reads, List.append_assoc, show 6+PModel.offset 18 19+(3*i+phase.val) = 6+(PModel.offset 18 19+(3*i+phase.val)) by omega,
    app_slot40 _ _ 6 _ cnt6, app_slot40 _ _ (PModel.offset 18 19) _ cnt2]
  rw [start]
  exact late_rows_slotX s.publicInput H (startAddrX H s k st q.ready) c2
    ((backbone21 s).maskSum (restrictReady q.ready) q.sem.helper) i hi phase

#print axioms semantic_later_slotsX
end PTOP.ComposeReplayX
end
