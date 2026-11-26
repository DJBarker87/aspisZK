import AspisPrivacyCertificate59mP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate59n.lean (sha256 0f85d48a12b9b7f3): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate59nP
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP
open ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

/-- ADDED premise `answers`: the observation entries are the answers of the semantic rail. -/
def RailAnswers59 (H : Hash) (root : Bytes) (messages : Nat → Fin 256 × Bytes) (g : GamePublication) : Prop :=
  g.answer10 0 = H root ∧
  ∀ i, i < 27 → ∀ phase : Fin 3,
    g.answer10 (1+3*i+phase.val) = H (semanticRowAddress36s H root messages i phase)

/-- ADDED premise `payloads`: the reconstructed payloads are the source rail's payloads. -/
def RailPayloads59 (messages : Nat → Fin 256 × Bytes) (g : GamePublication) : Prop :=
  ∀ i, i < 27 → semanticPayload10 g i = messages i

/-- The next row's initial state is the previous advance answer. -/
theorem rail_before59 (H : Hash) (root : Bytes) (messages : Nat → Fin 256 × Bytes)
    (g : GamePublication) (answers : RailAnswers59 H root messages g) :
    ∀ i, i ≤ 27 → g.answer10 (3*i) = railBefore35 H root (semanticRail35 messages) i := by
  intro i hi
  induction i with
  | zero => simpa [railBefore35] using answers.1
  | succ i ih =>
    have hv := answers.2 i (by omega) (⟨2, by omega⟩ : Fin 3)
    have hidx : 3*(i+1) = 1+3*i+2 := by omega
    rw [hidx, hv]
    rfl

/-- Under the two explicitly named rail premises, every reconstructed semantic phase has the source address and answer. -/
theorem semantic_rail_readback59 (x : AspisRR.Public) (H : Hash) (root : Bytes)
    (messages : Nat → Fin 256 × Bytes) (g : GamePublication)
    (answers : RailAnswers59 H root messages g) (payloads : RailPayloads59 messages g)
    (i : Nat) (hi : i < 27) (phase : Fin 3) :
    ((semanticRow10 g i).reads x)[phase.val]? =
      some (semanticRowAddress36s H root messages i phase, H (semanticRowAddress36s H root messages i phase)) := by
  have before := rail_before59 H root messages g answers i (by omega)
  have payload := payloads i hi
  have h0 := answers.2 i hi (⟨0, by omega⟩ : Fin 3)
  have h1 := answers.2 i hi (⟨1, by omega⟩ : Fin 3)
  have h2 := answers.2 i hi (⟨2, by omega⟩ : Fin 3)
  have hi0 : 1+3*i+0 = 1+3*i := by omega
  have hi1 : 1+3*i+1 = 2+3*i := by omega
  have hi2 : 1+3*i+2 = 3+3*i := by omega
  simp only [hi0] at h0
  simp only [hi1] at h1
  simp only [hi2] at h2
  fin_cases phase <;> simp only [semanticRow10, Row4.reads, List.getElem?_cons_zero,
    List.getElem?_cons_succ, payload, before, h0, h1, h2, semanticRowAddress36s,
    semanticRail35, phaseInput35, decide_true, decide_false, Bool.false_eq_true, if_false, if_true] <;> rfl

#print axioms rail_before59
#print axioms semantic_rail_readback59
end PTOP.AspisPrivacyCertificate59nP
