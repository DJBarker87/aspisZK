import ComposeReplayXtd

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


/-- ADDED row-index hypothesis identifies the native row in the stage. -/
theorem arithmetic_row_beforeX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub)
    (j : Nat) (hj : j < 12) (z : Row4) (seen_added : (q.sc.rows ++ q.circ.rows)[j]? = some z) :
    (⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩ : GamePublication).answer10 (45+3*j) = z.before := by
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have chain := stage_arithmetic_chainX H s k st pub q
  rcases row_chain_previousX s.publicInput H 15 q.sem.state _ chain j z seen_added with ⟨zero,before⟩ | ⟨w,pos,seen,before⟩
  · subst j
    simpa only [Nat.mul_zero,Nat.add_zero,before] using arithmetic_start_stateX t G k st reached pub q
  · obtain ⟨ev,hev,lab,reads,ans⟩ := arithmetic_row_phaseX t G k st reached pub q (j-1) (by omega) w seen ⟨2,by omega⟩
    have value : w.advanced = ev.val := by
      have h := congrArg (Option.map Prod.snd) reads
      simpa [Row4.reads] using h
    have index : 46+3*(j-1)+2 = 45+3*j := by omega
    rw [index] at ans
    exact ans.symm.trans (value.symm.trans before.symm)

#print axioms arithmetic_row_beforeX
end PTOP.ComposeReplayX
end
