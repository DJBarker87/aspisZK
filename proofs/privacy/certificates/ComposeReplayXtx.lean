import ComposeReplayXtw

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


/-- ADDED receipt-shape hypotheses identify each row-30 phase. -/
theorem opening_thirty_phaseX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) (b : Block5)
    (start_added : q.op.start.length = 1) (first_added : q.op.first.length = 3)
    (salts_added : q.op.saltReads.length = 2*2^18)
    (tree_added : (sreads s.publicInput q.op.tree).length = PModel.offset 18 19)
    (second_added : q.op.second = some b) (phase : Fin 3) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k,.opening,B40+9+phase.val) ∧
      b.reads[phase.val]? = some (ev.ra.2,ev.val) ∧ ev.val = g.answer10 (92+phase.val) := by
  intro g
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have slot := opening_thirty_slotX H s k st pub q b start_added first_added salts_added tree_added second_added phase
  obtain ⟨⟨a,v⟩,hit⟩ : ∃ e, b.reads[phase.val]? = some e := by fin_cases phase <;> simp [Block5.reads]
  rw [hit] at slot
  have site : site33 .opening (B40+9+phase.val) = .opening 30 phase.val := by
    rw [B40_eq, Nat.add_comm (4*2^18) 9]
    exact opening_thirty_site36s phase
  have ht : tcIndex33 (.opening,B40+9+phase.val) := by unfold tcIndex33; rw [site]; trivial
  have value := opening_tc_valueX t G k st reached _ ht a v slot
  obtain ⟨ev,hev,lab,addr,evval⟩ := event_in_evs40 G k st reached .opening (Or.inr (Or.inr rfl)) _ (a,v) slot
  refine ⟨ev,hev,lab,?_,?_⟩
  · rw [hit,addr,evval]
  · have ans := opening_answer_coordinateX pub (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1) ⟨3,by omega⟩ phase
    change g.answer10 (92+phase.val) = _ at ans
    simp only [show ¬ (3:Nat) < 3 by omega,if_false] at ans
    rw [ans]
    exact evval.trans value

#print axioms opening_thirty_phaseX
end PTOP.ComposeReplayX
end
