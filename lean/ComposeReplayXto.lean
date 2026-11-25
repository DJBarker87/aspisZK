import ComposeReplayXtn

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


/-- The opening-start replay pair occurs in the published attempt. -/
theorem opening_start_memberX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k,.opening,0) ∧
      ((OpeningFrame5.start 2 (g.answer10 81)).address, g.answer10 82) = (ev.ra.2,ev.val) := by
  intro g
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  let s7 := attemptInput27 H s k st
  let d := attemptData7 (backbone21 s).data k st
  let m := mat50 s7 d q.ready q.sem q.sc q.circ
  have variantTwo : d.variant = 2 := of_decide_eq_true (Bool.and_eq_true_iff.mp G.precheck).1
  obtain ⟨ctx,seed,w,word,hop,hw,he,hfirst,hsecond,hquery,htree⟩ := stage_ops50 H s7 d pub q variantTwo
  have hclosed := hop
  rw [openingCode_eval] at hclosed
  dsimp only at hclosed
  change q.op = closedOpening6 s7.arith5 m s.publicInput H 2 q.circ.state (nonceId d.coins.1) ctx seed at hclosed
  have success : (closedOpening6 s7.arith5 m s.publicInput H 2 q.circ.state (nonceId d.coins.1) ctx seed).cut = .success := by
    rw [← hclosed]
    exact q.op_cut
  have fields := opening_fields40 s7.arith5 m s.publicInput H q.circ.state (nonceId d.coins.1) ctx seed w word hw he success
  have start := fields.1
  rw [← hclosed] at start
  let a := (OpeningFrame5.start 2 q.circ.state).address
  have slot : (sourceOpening36s H s k st).1[0]? = some (a,H a) := by
    rw [stage_opening_readsX H s k st pub q]
    simp only [OpeningResult6.reads, start, List.cons_append, List.getElem?_cons_zero]
    rfl
  have ht : tcIndex33 (.opening,0) := by unfold tcIndex33; rw [opening_start_site36s]; trivial
  have val := opening_tc_valueX t G k st reached 0 ht a (H a) slot
  obtain ⟨ev,hev,lab,addr,evval⟩ := event_in_evs40 G k st reached .opening (Or.inr (Or.inr rfl)) 0 (a,H a) slot
  have final := arithmetic_final_stateX t G k st reached pub q
  have answer : g.answer10 82 = tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1 .opening 0 := by
    rw [transcript_answer_coordinateX pub _ 82 (by omega)]
    rfl
  refine ⟨ev,hev,lab,?_⟩
  rw [final, answer, ← val, addr, evval]

#print axioms opening_start_memberX
end PTOP.ComposeReplayX
end
