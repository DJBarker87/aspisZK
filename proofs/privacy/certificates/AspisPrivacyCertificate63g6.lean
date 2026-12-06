import AspisPrivacyCertificate63g5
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

/-- The native start answer is the source oracle's answer, without Glob38. -/
theorem native_start_value63 :
    (⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩ : GamePublication).answer10 0 =
      H (startAddrX H s k target stage_added.ready) := by
  rw [transcript_answer_coordinateX pub _ 0 (by omega)]
  have cnt := height18_count36s
  simp only [transcriptCoordinateX, if_true]
  rw [← cnt]
  exact native_slot_value63 H s store precheck_added k target reached_added .prefixTranscript (Or.inl rfl) _ _
    (prefix_start_slotX H s k target stage_added.ready stage_added.accepted)

/-- All fifteen source-prefix answer coordinates are read from their own native slots.
The named stage/control-flow hypotheses discharge slot membership. -/
theorem native_prefix_answers63 :
    let d := attemptData7 (backbone21 s).data k target
    let c2 := (eval H (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId d.coins.1) stage_added.ready stage_added.sem.helper
        (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))) 18)).2.1
    let messages := Semantic.payloads c2 ((backbone21 s).maskSum (restrictReady stage_added.ready) stage_added.sem.helper)
    let tc := nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k
    let g : GamePublication := ⟨pub,transcriptAnswersX tc⟩
    ∀ row, row < 15 → ∀ phase : Fin 3,
      g.answer10 (1+3*row+phase.val) = H (semanticRowAddress36s H (startAddrX H s k target stage_added.ready) messages row phase) := by
  intro d c2 messages tc g row hr phase
  rw [prefix_answer_coordinateX pub tc row hr phase]
  by_cases early : row < 2
  · let r : Fin 2 := ⟨row,early⟩
    have slot := prefix_early_slotX H s k target stage_added.ready stage_added.accepted r phase
    have value := native_slot_value63 H s store precheck_added k target reached_added .prefixTranscript (Or.inl rfl) _ _ slot
    have ae : earlyAddrX H s k target stage_added.ready r.val phase =
        semanticRowAddress36s H (startAddrX H s k target stage_added.ready) messages row phase := by
      interval_cases row <;> fin_cases phase <;> rfl
    rw [ae] at value
    have jp : posPrefix40 row phase.val = A40+3*row+phase.val := by simp [posPrefix40,early]
    rw [jp]
    exact value
  · let i := row-2
    have hi : i < 13 := by dsimp [i]; omega
    have slot := semantic_later_slotsX H s k target pub stage_added i hi phase
    have value := native_slot_value63 H s store precheck_added k target reached_added .prefixTranscript (Or.inl rfl) _ _ slot
    have er : 2+i = row := by dsimp [i]; omega
    have jp : posPrefix40 row phase.val = B40+5+3*i+phase.val := by simp [posPrefix40,early,i]
    have core : tc .prefixTranscript (B40+5+3*i+phase.val) =
        H (semanticRowAddress36s H (startAddrX H s k target stage_added.ready) messages (2+i) phase) := by
      exact value
    rw [er] at core
    rw [jp]
    exact core

end Native
#print axioms native_start_value63
#print axioms native_prefix_answers63
end PTOP.AspisPrivacyCertificate62
end
