import AspisPrivacyCertificate63g9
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

/-- Published round rows agree with the reached native arithmetic rows. -/
theorem native_arithmetic_round63 (i : Fin 10) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    ∀ e ∈ (semanticRow10 g (15+i.val)).reads s.publicInput,
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro g
  obtain ⟨path,cut,hcirc⟩ := body_sumcheck26 H (attemptInput27 H s k target)
    (attemptData7 (backbone21 s).data k target) stage_added.ready stage_added.sem stage_added.sc stage_added.circ
    stage_added.accepted stage_added.semantic stage_added.body_cut stage_added.sumcheck stage_added.circle
  have len : stage_added.sc.rows.length = 10 := by
    have count := (sumcheck_count4 _ _ _ _ _ _ _ _ _ path).1
    simpa only [cut,sumCount4] using count
  have ib : i.val < stage_added.sc.rows.length := by omega
  let z := stage_added.sc.rows[i.val]'ib
  have seen : stage_added.sc.rows[i.val]? = some z := List.getElem?_eq_getElem ib
  have allseen : (stage_added.sc.rows ++ stage_added.circ.rows)[i.val]? = some z := by
    rw [List.getElem?_append_left ib]
    exact seen
  have shapes := sumcheck_row_shapes35 _ _ _ _ _ _ _ _ _ path z (List.mem_of_getElem? seen)
  have tag : z.tag = 2 := shapes.2.2.1
  have pp := published_round_payloadX H s k target pub stage_added i
  rw [seen] at pp
  simp only [Option.map_some, Option.getD_some] at pp
  have pay : g.payload10 (15+i.val) = z.payload := by
    have pred : (fun p : PublishedRecord8 => decide (p.row = 15+i.val)) = (fun p => p.row == 15+i.val) := by
      funext p
      by_cases eq : p.row = 15+i.val <;> simp [eq]
    change ((pub.records.find? (fun p => decide (p.row = 15+i.val))).map PublishedRecord8.payload).getD [] = _
    rw [pred]
    exact pp
  have payload : semanticPayload10 g (15+i.val) = (z.tag,z.payload) := by
    simp only [semanticPayload10, show 15+i.val ≠ 2 by omega, if_false,
      show 15+i.val ≠ 14 by omega, show 15 ≤ 15+i.val ∧ 15+i.val ≤ 24 by omega, if_true, tag, pay, true_and]
  exact native_arithmetic_row63 H s store precheck_added k target reached_added pub stage_added i.val (by omega) z allseen payload

/-- Published circle rows agree with the reached native arithmetic rows. -/
theorem native_arithmetic_circle63 (i : Fin 2) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    ∀ e ∈ (semanticRow10 g (25+i.val)).reads s.publicInput,
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro g
  obtain ⟨path,cut,hcirc⟩ := body_sumcheck26 H (attemptInput27 H s k target)
    (attemptData7 (backbone21 s).data k target) stage_added.ready stage_added.sem stage_added.sc stage_added.circ
    stage_added.accepted stage_added.semantic stage_added.body_cut stage_added.sumcheck stage_added.circle
  have len : stage_added.sc.rows.length = 10 := by
    have count := (sumcheck_count4 _ _ _ _ _ _ _ _ _ path).1
    simpa only [cut,sumCount4] using count
  have rows := congrArg CircleResult4.rows hcirc
  rw [circleCode_eval] at rows
  have clen : stage_added.circ.rows.length = 2 := by rw [rows]; rfl
  have ib : i.val < stage_added.circ.rows.length := by omega
  let z := stage_added.circ.rows[i.val]'ib
  have seen : stage_added.circ.rows[i.val]? = some z := List.getElem?_eq_getElem ib
  have allseen : (stage_added.sc.rows ++ stage_added.circ.rows)[10+i.val]? = some z := by
    rw [List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left]
    exact seen
  have tag : z.tag = if i.val = 0 then 4 else 5 := by
    have tags : stage_added.circ.rows.map Row4.tag = [4,5] := by rw [rows]; rfl
    have hit := congrArg (fun l : List (Fin 256) => l[i.val]?) tags
    rw [List.getElem?_map, seen] at hit
    fin_cases i <;> simpa using hit
  have pp := published_circle_payloadX H s k target pub stage_added i
  rw [seen] at pp
  simp only [Option.map_some, Option.getD_some] at pp
  have pay : g.payload10 (25+i.val) = z.payload := by
    have pred : (fun p : PublishedRecord8 => decide (p.row = 25+i.val)) = (fun p => p.row == 25+i.val) := by
      funext p
      by_cases eq : p.row = 25+i.val <;> simp [eq]
    change ((pub.records.find? (fun p => decide (p.row = 25+i.val))).map PublishedRecord8.payload).getD [] = _
    rw [pred]
    exact pp
  have payload : semanticPayload10 g (15+(10+i.val)) = (z.tag,z.payload) := by
    fin_cases i <;> simp_all [semanticPayload10]
  have index : 15+(10+i.val) = 25+i.val := by omega
  simpa only [index] using native_arithmetic_row63 H s store precheck_added k target reached_added pub stage_added (10+i.val) (by omega) z allseen payload

/-- All twenty-seven reconstructed native semantic rows are original reads. -/
theorem native_semantic63 (row : Nat) (row_added : row < 27) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    ∀ e ∈ (semanticRow10 g row).reads s.publicInput,
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro g
  by_cases early : row < 15
  · exact native_semantic_prefix63 H s store precheck_added k target reached_added pub stage_added row early
  · by_cases round : row < 25
    · let i : Fin 10 := ⟨row-15,by omega⟩
      have index : 15+i.val = row := by dsimp [i]; omega
      simpa only [index] using native_arithmetic_round63 H s store precheck_added k target reached_added pub stage_added i
    · let i : Fin 2 := ⟨row-25,by omega⟩
      have index : 25+i.val = row := by dsimp [i]; omega
      simpa only [index] using native_arithmetic_circle63 H s store precheck_added k target reached_added pub stage_added i

end Native
#print axioms native_arithmetic_round63
#print axioms native_arithmetic_circle63
#print axioms native_semantic63
end PTOP.AspisPrivacyCertificate62
end
