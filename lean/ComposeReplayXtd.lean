import ComposeReplayXtc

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


/-- The native arithmetic rows form a chain beginning at the semantic result. -/
theorem stage_arithmetic_chainX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : Publication)
    (q : Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub) :
    RowChain35 s.publicInput H 15 q.sem.state (q.sc.rows ++ q.circ.rows) := by
  obtain ⟨path,cut,hcirc⟩ := body_sumcheck26 H (attemptInput27 H s k st)
    (attemptData7 (backbone21 s).data k st) q.ready q.sem q.sc q.circ
    q.accepted q.semantic q.body_cut q.sumcheck q.circle
  have pm := (prefix_materials26 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) q.ready q.sem
    q.accepted q.semantic).1
  let M := restrictMaterial4 ⟨(attemptInput27 H s k st).publicInput,
    (attemptData7 (backbone21 s).data k st).variant, (attemptData7 (backbone21 s).data k st).witness, q.ready, q.sem⟩
  have entered : sourceMaterial335 H s k st = some M := by
    simp only [sourceMaterial335, sourcePrefix335]
    exact pm
  have path' : SumPath4 (backbone21 s).arith4 ((backbone21 s).arith4.columns (restrictMaterial4 M))
      M.semantic s.publicInput H 10 0
      (initialCursor4 (backbone21 s).arith4 ((backbone21 s).arith4.columns (restrictMaterial4 M)) M.semantic) q.sc := by
    exact path
  let q' : ArithmeticPrefix35 H s k st := ⟨M,entered,q.sc,path'⟩
  have circ' : q.circ = (eval H (circleCode (backbone21 s).arith4
      ((backbone21 s).arith4.columns (restrictMaterial4 M)) s.publicInput q.sc.cursor)).2 := by
    exact hcirc
  have chain := arithmetic_rows_chain35 H s k st q'
  simp only [arithmeticRows35, q', cut, ← circ'] at chain
  change RowChain35 s.publicInput H 15 q.sem.state (q.sc.rows ++ q.circ.rows) at chain
  exact chain

#print axioms stage_arithmetic_chainX
end PTOP.ComposeReplayX
end
