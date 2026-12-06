import ComposeReplayXhi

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
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv


/-- ADDED named hypothesis: the reconstructed answers are the semantic rail answers. -/
def SemanticRailAnswersAddedX (H : Hash) (root : Bytes) (messages : Nat → Fin 256 × Bytes) (g : GamePublication) : Prop :=
  g.answer10 0 = H root ∧
  ∀ i, i < 27 → ∀ phase : Fin 3,
    g.answer10 (1+3*i+phase.val) = H (semanticRowAddress36s H root messages i phase)

/-- ADDED named hypothesis: decoded payloads match the native semantic rail. -/
def SemanticRailPayloadsAddedX (messages : Nat → Fin 256 × Bytes) (g : GamePublication) : Prop :=
  ∀ i, i < 27 → semanticPayload10 g i = messages i

/-- Conditional rail induction; both extra hypotheses are explicitly named. -/
theorem rail_beforeX (H : Hash) (root : Bytes) (messages : Nat → Fin 256 × Bytes)
    (g : GamePublication) (answers_added : SemanticRailAnswersAddedX H root messages g) :
    ∀ i, i ≤ 27 → g.answer10 (3*i) = railBefore35 H root (semanticRail35 messages) i := by
  intro i hi
  induction i with
  | zero => simpa [railBefore35] using answers_added.1
  | succ i ih =>
    have hv := answers_added.2 i (by omega) (⟨2, by omega⟩ : Fin 3)
    have hidx : 3*(i+1) = 1+3*i+2 := by omega
    rw [hidx, hv]
    rfl

/-- Conditional reconstruction of each semantic-row phase. -/
theorem semantic_rail_readbackX (x : AspisRR.Public) (H : Hash) (root : Bytes)
    (messages : Nat → Fin 256 × Bytes) (g : GamePublication)
    (answers_added : SemanticRailAnswersAddedX H root messages g)
    (payloads_added : SemanticRailPayloadsAddedX messages g)
    (i : Nat) (hi : i < 27) (phase : Fin 3) :
    ((semanticRow10 g i).reads x)[phase.val]? =
      some (semanticRowAddress36s H root messages i phase, H (semanticRowAddress36s H root messages i phase)) := by
  have before := rail_beforeX H root messages g answers_added i (by omega)
  have payload := payloads_added i hi
  have h0 := answers_added.2 i hi (⟨0, by omega⟩ : Fin 3)
  have h1 := answers_added.2 i hi (⟨1, by omega⟩ : Fin 3)
  have h2 := answers_added.2 i hi (⟨2, by omega⟩ : Fin 3)
  have hi0 : 1+3*i+0 = 1+3*i := by omega
  have hi1 : 1+3*i+1 = 2+3*i := by omega
  have hi2 : 1+3*i+2 = 3+3*i := by omega
  simp only [hi0] at h0
  simp only [hi1] at h1
  simp only [hi2] at h2
  fin_cases phase <;> simp only [semanticRow10, Row4.reads, List.getElem?_cons_zero,
    List.getElem?_cons_succ, payload, before, h0, h1, h2, semanticRowAddress36s,
    semanticRail35, phaseInput35, decide_true, decide_false, Bool.false_eq_true, if_false, if_true] <;> rfl

#print axioms rail_beforeX
#print axioms semantic_rail_readbackX
end PTOP.ComposeReplayX
end
