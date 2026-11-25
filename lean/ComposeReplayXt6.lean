import ComposeReplayXta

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


attribute [local irreducible] railBefore35 rowsCode3 Semantic.payloads

/-- The native arithmetic entry state is the end of the fifteen semantic rows. -/
theorem semantic_end_stateX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : Publication) (q : Stage27 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    let c2 := (eval H (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready q.sem.helper
        (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) 18)).2.1
    let messages := Semantic.payloads c2 ((backbone21 s).maskSum (restrictReady q.ready) q.sem.helper)
    q.sem.state = railBefore35 H (startAddrX H s k st q.ready) (semanticRail35 messages) 15 := by
  intro c2 messages
  have semantic := q.semantic
  rw [sem_run40] at semantic
  have state := semantic_fixed_state35 _ _ _ _ _ _ _ _ _ _ _ _ _ semantic
  have start := row0_start_stateX H s k st q.ready
  change lastState3 (eval H (treeCode s.publicInput
    (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) 18)).2 =
      H (startAddrX H s k st q.ready) at start
  rw [start] at state
  have hmsg := congrArg (fun r => Semantic.payloads r ((backbone21 s).maskSum (restrictReady q.ready) q.sem.helper))
    (semantic_c2_nativeX H s k st pub q)
  have heval := congrArg (fun m => (eval H (rowsCode3 s.publicInput m 0 15
    (H (startAddrX H s k st q.ready)))).2.state) hmsg
  have finish := rail_end_from_startX s.publicInput H (startAddrX H s k st q.ready) messages 15
  exact state.trans (heval.trans finish)

#print axioms semantic_end_stateX
end PTOP.ComposeReplayX
end
