import AspisPrivacyCertificate63g7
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

/-- Native arithmetic answer at a source row phase. ADDED `seen_added` names the actual row slot. -/
theorem native_arithmetic_phase63 (j : Nat) (row_added : j < 12) (z : Row4)
    (seen_added : (stage_added.sc.rows ++ stage_added.circ.rows)[j]? = some z) (phase : Fin 3) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    g.answer10 (46+3*j+phase.val) = (rowSlotRead36s s.publicInput z phase).2 ∧
    H (rowSlotRead36s s.publicInput z phase).1 = (rowSlotRead36s s.publicInput z phase).2 ∧
    (rowSlotRead36s s.publicInput z phase) ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro g
  have bound : j < (stage_added.sc.rows ++ stage_added.circ.rows).length := List.getElem?_eq_some_iff.mp seen_added |>.1
  have hit : (stage_added.sc.rows ++ stage_added.circ.rows)[j] = z :=
    Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans seen_added)
  have slot : (sourceArithmetic36s H s k target).1[3*j+phase.val]? = some (rowSlotRead36s s.publicInput z phase) := by
    rw [stage_arithmetic_rowsX H s k target pub stage_added,
      flatmap_fixed_slot36s _ 3 (fun _ => by rfl) _ j phase.val bound phase.isLt, hit]
    exact row_slot_read36s _ _ _
  constructor
  · rw [arithmetic_answer_coordinateX pub _ j row_added phase]
    exact native_slot_value63 H s store precheck_added k target reached_added .arithmetic (Or.inr (Or.inl rfl)) _ _ slot
  · exact (native_slot_pair63 H s store precheck_added k target reached_added pub stage_added .arithmetic (Or.inr (Or.inl rfl)) _ _ slot)

/-- The decoded native prefix ends at the arithmetic start state. -/
theorem native_arithmetic_start63 :
    (⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩ : GamePublication).answer10 45 = stage_added.sem.state := by
  let d := attemptData7 (backbone21 s).data k target
  let root := startAddrX H s k target stage_added.ready
  let c2 := (eval H (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId d.coins.1) stage_added.ready stage_added.sem.helper
        (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))) 18)).2.1
  let messages := Semantic.payloads c2 ((backbone21 s).maskSum (restrictReady stage_added.ready) stage_added.sem.helper)
  let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
  have start := native_start_value63 H s store precheck_added k target reached_added pub stage_added
  have answers := native_prefix_answers63 H s store precheck_added k target reached_added pub stage_added
  have rail := prefix_rail_beforeX H root messages g start answers 15 (by omega)
  have native := semantic_end_stateX H s k target pub stage_added
  exact rail.trans native.symm

/-- The decoded native state before each arithmetic row. -/
theorem native_arithmetic_before63 (j : Nat) (row_added : j < 12) (z : Row4)
    (seen_added : (stage_added.sc.rows ++ stage_added.circ.rows)[j]? = some z) :
    (⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩ : GamePublication).answer10 (45+3*j) = z.before := by
  have chain := stage_arithmetic_chainX H s k target pub stage_added
  rcases row_chain_previousX s.publicInput H 15 stage_added.sem.state _ chain j z seen_added with ⟨zero,before⟩ | ⟨w,pos,seen,before⟩
  · subst j
    simpa only [Nat.mul_zero,Nat.add_zero,before] using native_arithmetic_start63 H s store precheck_added k target reached_added pub stage_added
  · have ans := (native_arithmetic_phase63 H s store precheck_added k target reached_added pub stage_added
      (j-1) (by omega) w seen (⟨2,by omega⟩ : Fin 3)).1
    change _ = w.advanced at ans
    have index : 46+3*(j-1)+2 = 45+3*j := by omega
    rw [index] at ans
    exact ans.trans before.symm

end Native
#print axioms native_arithmetic_phase63
#print axioms native_arithmetic_start63
#print axioms native_arithmetic_before63
end PTOP.AspisPrivacyCertificate62
end
