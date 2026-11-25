import AspisPrivacyCertificate63g10
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX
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


section Native
variable {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (precheck_added : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached_added : Reached35 H s 8 0 store k target) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target) (attemptData7 (backbone21 s).data k target) pub)

attribute [local irreducible] PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
include precheck_added reached_added stage_added

/-- The native arithmetic answer ends at the actual circle state. -/
theorem native_arithmetic_final63 :
    (⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩ : GamePublication).answer10 81 = stage_added.circ.state := by
  obtain ⟨path,cut,hcirc⟩ := body_sumcheck26 H (attemptInput27 H s k target)
    (attemptData7 (backbone21 s).data k target) stage_added.ready stage_added.sem stage_added.sc stage_added.circ
    stage_added.accepted stage_added.semantic stage_added.body_cut stage_added.sumcheck stage_added.circle
  have len : stage_added.sc.rows.length = 10 := by
    have count := (sumcheck_count4 _ _ _ _ _ _ _ _ _ path).1
    simpa only [cut,sumCount4] using count
  have native : stage_added.circ.rows.length = 2 ∧ ((stage_added.circ.rows[1]?).map Row4.advanced) = some stage_added.circ.state := by
    rw [hcirc, circleCode_eval]
    exact ⟨rfl,rfl⟩
  have ib : 1 < stage_added.circ.rows.length := by omega
  let z := stage_added.circ.rows[1]'ib
  have seen : stage_added.circ.rows[1]? = some z := List.getElem?_eq_getElem ib
  have endState : z.advanced = stage_added.circ.state := by rw [seen] at native; simpa using native.2
  have allseen : (stage_added.sc.rows ++ stage_added.circ.rows)[11]? = some z := by
    rw [List.getElem?_append_right (by omega), len]
    exact seen
  have ans := (native_arithmetic_phase63 H s store precheck_added k target reached_added pub stage_added 11 (by omega) z allseen (⟨2,by omega⟩ : Fin 3)).1
  change _ = z.advanced at ans
  exact ans.trans endState

/-- The native opening-start answer and its original-call replay pair. -/
theorem native_opening_start63 :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    let a := (OpeningFrame5.start 2 stage_added.circ.state).address
    g.answer10 82 = H a ∧
    H (OpeningFrame5.start 2 (g.answer10 81)).address = g.answer10 82 ∧
    ((OpeningFrame5.start 2 (g.answer10 81)).address,g.answer10 82) ∈
      (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro g a
  have variant : (attemptData7 (backbone21 s).data k target).variant = 2 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp precheck_added).1
  obtain ⟨b0,b1,b2,start,first,rest⟩ := opening_first_blocksX H s k target pub stage_added variant
  have slot : (sourceOpening36s H s k target).1[0]? = some (a,H a) := by
    rw [stage_opening_readsX H s k target pub stage_added]
    simp only [OpeningResult6.reads, start, List.cons_append, List.getElem?_cons_zero]
    rfl
  have answer : g.answer10 82 = H a := by
    rw [transcript_answer_coordinateX pub _ 82 (by omega)]
    exact native_slot_value63 H s store precheck_added k target reached_added .opening (Or.inr (Or.inr rfl)) _ _ slot
  have final := native_arithmetic_final63 H s store precheck_added k target reached_added pub stage_added
  refine ⟨answer,?_⟩
  rw [final,answer]
  exact native_slot_pair63 H s store precheck_added k target reached_added pub stage_added .opening (Or.inr (Or.inr rfl)) _ _ slot

/-- First-block phase: answer and containment from native block/ordinal indexing.
ADDED `start_added`, `first_added` are the literal opening segment lists. -/
theorem native_opening_first_phase63 (head : Bytes × State) (b0 b1 b2 : Block5)
    (start_added : stage_added.op.start = [head]) (first_added : stage_added.op.first = [b0,b1,b2])
    (i : Fin 3) (phase : Fin 3) :
    let b := if i.val = 0 then b0 else if i.val = 1 then b1 else b2
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    ∃ e : Bytes × State, b.reads[phase.val]? = some e ∧ e.2 = g.answer10 (83+3*i.val+phase.val) ∧
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro b g
  have slot : (sourceOpening36s H s k target).1[1+3*i.val+phase.val]? = b.reads[phase.val]? := by
    rw [stage_opening_readsX H s k target pub stage_added]
    simp only [OpeningResult6.reads, start_added, first_added, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append]
    fin_cases i <;> fin_cases phase <;> rfl
  have existsPair : ∃ e, b.reads[phase.val]? = some e := by fin_cases phase <;> simp [Block5.reads]
  obtain ⟨⟨a,v⟩,hit⟩ := existsPair
  rw [hit] at slot
  refine ⟨(a,v),hit,?_,native_slot_pair63 H s store precheck_added k target reached_added pub stage_added .opening (Or.inr (Or.inr rfl)) _ _ slot⟩
  rw [opening_answer_coordinateX pub _ ⟨i.val,by omega⟩ phase]
  simp only [if_pos i.isLt]
  exact (native_slot_value63 H s store precheck_added k target reached_added .opening (Or.inr (Or.inr rfl)) _ _ slot).symm

end Native
#print axioms native_arithmetic_final63
#print axioms native_opening_start63
#print axioms native_opening_first_phase63
end PTOP.AspisPrivacyCertificate62
end
