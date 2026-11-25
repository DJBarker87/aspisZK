import ComposeReplayXth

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


/-- The claims and endpoint payloads are their native circle-row payloads. -/
theorem published_circle_payloadX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : Publication) (q : Stage27 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st) pub) (i : Fin 2) :
    recordPayload23 pub (25+i.val) = ((q.circ.rows[i.val]?).map Row4.payload).getD [] := by
  obtain ⟨path,cut,hcirc⟩ := body_sumcheck26 H (attemptInput27 H s k st)
    (attemptData7 (backbone21 s).data k st) q.ready q.sem q.sc q.circ
    q.accepted q.semantic q.body_cut q.sumcheck q.circle
  have labels := sumcheck_labels23 _ _ _ _ _ _ _ _ _ path cut
  have slabels : q.sc.rows.map Row4.row = List.ofFn (fun i : Fin 10 => 15+i.val) := by
    simpa only [Nat.add_zero] using labels
  have hlen : q.sc.rows.length = 10 := by
    have h := congrArg List.length slabels
    simpa using h
  have clabels := circle_labels27 (attemptInput27 H s k st).arith4
    ((attemptInput27 H s k st).arith4.columns (restrictMaterial4 (restrictMaterial4
      ⟨(attemptInput27 H s k st).publicInput, (attemptData7 (backbone21 s).data k st).variant,
        (attemptData7 (backbone21 s).data k st).witness, q.ready, q.sem⟩))) (attemptInput27 H s k st).publicInput H q.sc.cursor
  rw [← hcirc] at clabels
  have clen : q.circ.rows.length = 2 := by
    have h := congrArg List.length clabels
    simpa using h
  let v : Fin 10 → Bytes := fun i => ((q.sc.rows[i.val]?).map Row4.payload).getD []
  let b : Fin 2 → Bytes := fun i => ((q.circ.rows[i.val]?).map Row4.payload).getD []
  have preRows := six_row14_bytes26 H (attemptInput27 H s k st)
    (attemptData7 (backbone21 s).data k st) q.ready q.sem q.accepted q.semantic
  have hp := assemble_early24 (body27 H (attemptInput27 H s k st)
    (attemptData7 (backbone21 s).data k st)).2 q.op q.received.queries q.sc q.circ
    (Semantic.wide ((backbone21 s).maskSum (restrictReady q.ready) q.sem.helper)) v b q.sumcheck q.circle
    preRows slabels (row_payload_tableX _ _ hlen) clabels (row_payload_tableX _ _ clen)
  have selected : recordPayload23 (assemble8 (body27 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st)).2 q.op q.received.queries) (25+i.val) = b i := by
    fin_cases i
    · exact hp.2.2.1
    · exact hp.2.2.2
  exact (congrArg (fun p => recordPayload23 p (25+i.val)) q.publication).trans selected

#print axioms published_circle_payloadX
end PTOP.ComposeReplayX
end
