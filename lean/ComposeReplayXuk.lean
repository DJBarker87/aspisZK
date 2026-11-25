import ComposeReplayXuj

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


/-- The three rho answers are coordinates of the opening TC slice. -/
theorem rho_answer_coordinateX (pub : Publication) (tc : Reader40) (phase : Fin 3) :
    (⟨pub,transcriptAnswersX tc⟩ : GamePublication).answer10 (112+phase.val) =
      tc .opening (B40+29+phase.val) := by
  rw [transcript_answer_coordinateX pub tc _ (by omega)]
  have n0 : 112+phase.val ≠ 0 := by omega
  have n81 : ¬ 112+phase.val ≤ 81 := by omega
  have n82 : 112+phase.val ≠ 82 := by omega
  have n94 : ¬ 112+phase.val ≤ 94 := by omega
  have n95 : 112+phase.val ≠ 95 := by omega
  have n111 : ¬ 112+phase.val ≤ 111 := by omega
  simp only [transcriptCoordinateX,if_neg n0,if_neg n81,if_neg n82,if_neg n94,if_neg n95,if_neg n111]
  congr 1 <;> omega

/-- ADDED receipt-shape hypotheses identify a native rho phase. -/
theorem opening_rho_phaseX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) (b : Block5) (qr : QueryReceipt5) (rho : Block5)
    (start_added : q.op.start.length = 1) (first_added : q.op.first.length = 3)
    (salts_added : q.op.saltReads.length = 2*2^18)
    (tree_added : (sreads s.publicInput q.op.tree).length = PModel.offset 18 19)
    (second_added : q.op.second = some b) (query_added : q.op.queries = some qr)
    (length_added : qr.reads.length = 17) (rho_added : q.op.rho = some rho) (phase : Fin 3) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k,.opening,B40+29+phase.val) ∧
      rho.reads[phase.val]? = some (ev.ra.2,ev.val) ∧ ev.val = g.answer10 (112+phase.val) := by
  intro g
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have slot := opening_rho_slotX H s k st pub q b qr rho start_added first_added salts_added tree_added
    second_added query_added length_added rho_added phase
  obtain ⟨⟨a,v⟩,hit⟩ : ∃ e, rho.reads[phase.val]? = some e := by fin_cases phase <;> simp [Block5.reads]
  rw [hit] at slot
  have site : site33 .opening (B40+29+phase.val) = .opening 32 phase.val := by
    rw [B40_eq, Nat.add_comm (4*2^18) 29]
    exact opening_rho_site36s phase
  have ht : tcIndex33 (.opening,B40+29+phase.val) := by unfold tcIndex33; rw [site]; trivial
  have value := opening_tc_valueX t G k st reached _ ht a v slot
  obtain ⟨ev,hev,lab,addr,evval⟩ := event_in_evs40 G k st reached .opening (Or.inr (Or.inr rfl)) _ (a,v) slot
  refine ⟨ev,hev,lab,?_,?_⟩
  · rw [hit,addr,evval]
  · rw [rho_answer_coordinateX pub _ phase]
    exact evval.trans value

#print axioms rho_answer_coordinateX
#print axioms opening_rho_phaseX
end PTOP.ComposeReplayX
end
