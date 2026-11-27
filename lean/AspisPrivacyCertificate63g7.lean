import AspisPrivacyCertificate63g6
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

/-- A native slot is faithful and literally contained in the original unlabelled log.
ADDED `block_added` and `slot_added` are local indexing premises. -/
theorem native_slot_pair63 (b : Block33) (block_added : b = .prefixTranscript ∨ b = .arithmetic ∨ b = .opening)
    (j : Nat) (e : Bytes × State) (slot_added : (nativeAfterBlock36s H s k target b)[j]? = some e) :
    H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  have member := native_slot63 H s store precheck_added k target reached_added b block_added j e slot_added
  exact ⟨eval_value63 (nativeLabelHash36s H) (guarded33 s store) _ member, List.mem_map.mpr ⟨_,member,rfl⟩⟩

/-- The native semantic-start replay pair is an original read. -/
theorem native_transcript_start63 :
    let tc := nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k
    let g : GamePublication := ⟨pub,transcriptAnswersX tc⟩
    H (AspisRR.Repaired.frameAddress s.publicInput (.start pub.roots.1)) = g.answer10 0 ∧
    (AspisRR.Repaired.frameAddress s.publicInput (.start pub.roots.1),g.answer10 0) ∈
      (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro tc g
  have root : pub.roots.1 = PModel.foldRow s.publicInput H
      (input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready) 18 0 := by
    have p := congrArg (fun p : Publication => p.roots.1) stage_added.publication
    change pub.roots.1 = rootData8 ((body27 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target)).2.priorResult.priorCall.privateRun.events ++ stage_added.op.tree) .C1 at p
    exact p.trans (c1_events47 H s k target pub stage_added).1
  have start := native_start_value63 H s store precheck_added k target reached_added pub stage_added
  change g.answer10 0 = _ at start
  rw [start]
  have addr : AspisRR.Repaired.frameAddress s.publicInput (.start pub.roots.1) = startAddrX H s k target stage_added.ready := by
    rw [root]; rfl
  rw [addr]
  exact native_slot_pair63 H s store precheck_added k target reached_added pub stage_added
    .prefixTranscript (Or.inl rfl) _ _ (prefix_start_slotX H s k target stage_added.ready stage_added.accepted)

/-- The first fifteen native semantic rows reconstruct faithfully from their native answers. -/
theorem native_semantic_prefix63 (row : Nat) (row_added : row < 15) :
    let tc := nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k
    let g : GamePublication := ⟨pub,transcriptAnswersX tc⟩
    ∀ e ∈ (semanticRow10 g row).reads s.publicInput,
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro tc g e member_added
  let d := attemptData7 (backbone21 s).data k target
  let c2 := (eval H (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId d.coins.1) stage_added.ready stage_added.sem.helper
        (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))) 18)).2.1
  let messages := Semantic.payloads c2 ((backbone21 s).maskSum (restrictReady stage_added.ready) stage_added.sem.helper)
  let root := startAddrX H s k target stage_added.ready
  have start := native_start_value63 H s store precheck_added k target reached_added pub stage_added
  have answers := native_prefix_answers63 H s store precheck_added k target reached_added pub stage_added
  have payloads := semantic_prefix_payloadsX H s k target pub stage_added (transcriptAnswersX tc)
  obtain ⟨i,ib,hit⟩ := List.getElem_of_mem member_added
  have hi : i < 3 := by simpa [Row4.reads] using ib
  let phase : Fin 3 := ⟨i,hi⟩
  have readback := prefix_rail_readbackX s.publicInput H root messages g start answers payloads row row_added phase
  have read : ((semanticRow10 g row).reads s.publicInput)[phase.val]? = some e := by
    rw [List.getElem?_eq_getElem ib,hit]
  have eq : e = (semanticRowAddress36s H root messages row phase,H (semanticRowAddress36s H root messages row phase)) :=
    Option.some.inj (read.symm.trans readback)
  rw [eq]
  by_cases early : row < 2
  · let r : Fin 2 := ⟨row,early⟩
    have slot := prefix_early_slotX H s k target stage_added.ready stage_added.accepted r phase
    have ae_core (r0 : Fin 2) (ph : Fin 3) :
        earlyAddrX H s k target stage_added.ready r0.val ph = semanticRowAddress36s H root messages r0.val ph := by
      fin_cases r0 <;> fin_cases ph <;> rfl
    have ae : earlyAddrX H s k target stage_added.ready r.val phase = semanticRowAddress36s H root messages row phase :=
      ae_core r phase
    rw [ae] at slot
    exact native_slot_pair63 H s store precheck_added k target reached_added pub stage_added .prefixTranscript (Or.inl rfl) _ _ slot
  · let j := row-2
    have hj : j < 13 := by dsimp [j]; omega
    have slot := semantic_later_slotsX H s k target pub stage_added j hj phase
    have er : 2+j = row := by dsimp [j]; omega
    rw [er] at slot
    exact native_slot_pair63 H s store precheck_added k target reached_added pub stage_added .prefixTranscript (Or.inl rfl) _ _ slot

end Native
#print axioms native_slot_pair63
#print axioms native_transcript_start63
#print axioms native_semantic_prefix63
end PTOP.AspisPrivacyCertificate62
end
