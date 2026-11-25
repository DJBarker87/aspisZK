import ComposeReplayXtm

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


/-- The opening begins after the last semantic arithmetic advance. -/
theorem arithmetic_final_stateX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    (⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩ : GamePublication).answer10 81 = q.circ.state := by
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  obtain ⟨path,cut,hcirc⟩ := body_sumcheck26 H (attemptInput27 H s k st)
    (attemptData7 (backbone21 s).data k st) q.ready q.sem q.sc q.circ
    q.accepted q.semantic q.body_cut q.sumcheck q.circle
  have len : q.sc.rows.length = 10 := by
    have count := (sumcheck_count4 _ _ _ _ _ _ _ _ _ path).1
    simpa only [cut,sumCount4] using count
  have native : q.circ.rows.length = 2 ∧ ((q.circ.rows[1]?).map Row4.advanced) = some q.circ.state := by
    rw [hcirc, circleCode_eval]
    exact ⟨rfl,rfl⟩
  have ib : 1 < q.circ.rows.length := by omega
  let z := q.circ.rows[1]'ib
  have seen : q.circ.rows[1]? = some z := List.getElem?_eq_getElem ib
  have endState : z.advanced = q.circ.state := by rw [seen] at native; simpa using native.2
  have allseen : (q.sc.rows ++ q.circ.rows)[11]? = some z := by
    rw [List.getElem?_append_right (by omega), len]
    exact seen
  obtain ⟨ev,hev,lab,read,ans⟩ := arithmetic_row_phaseX t G k st reached pub q 11 (by omega) z allseen ⟨2,by omega⟩
  have value : z.advanced = ev.val := by
    have hv := congrArg (Option.map Prod.snd) read
    simpa [Row4.reads] using hv
  simpa using ans.symm.trans (value.symm.trans endState)

#print axioms arithmetic_final_stateX
end PTOP.ComposeReplayX
end
