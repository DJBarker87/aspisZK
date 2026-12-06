import AspisRRKS15Weight

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS15
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OracleDecisionMultiTree AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisOneTx AspisRR.RoundKS14 AspisRR.RoundKS5
open AspisPerStep.WeightedFirstRead AspisR33
attribute [local instance] Classical.propDecidable

theorem merged_weight_zero (node : Node) (hsep : Separated node) (H : Bytes → State)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat)
    (hlen : p.wire.length = 55815) (hscan : scan p.wire) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (merged node p q kind)).1 = 0 := by
  unfold merged
  rw [eval_bind, decoderFirstWeight_append, leaves_weight_zero H p q kind hlen hscan T]
  simp only [zero_add]
  cases h : (eval H (hashLeaves p q kind (sortedAll q kind) [])).2 with
  | none => simp [h, eval, decoderFirstWeight]
  | some live =>
    simpa only [h] using (tail_weight_zero node hsep H 22 (mergedCapacity kind)
      (mergedStart kind) p kind live (AspisR1.DecodedFirstReadUnionBound.applyTrace T (eval H (hashLeaves p q kind (sortedAll q kind) [])).1))

theorem mergedAll_weight_zero (node : Node) (hsep : Separated node) (H : Bytes → State)
    (p : Parsed) (q : Fin 22 → Fin 262144) (hlen : p.wire.length = 55815)
    (hscan : scan p.wire) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (mergedAll node p q)).1 ≤ 0 := by
  have w0 := fun T => le_of_eq (merged_weight_zero node hsep H p q 0 hlen hscan T)
  have w1 := fun T => le_of_eq (merged_weight_zero node hsep H p q 1 hlen hscan T)
  have w2 := fun T => le_of_eq (merged_weight_zero node hsep H p q 2 hlen hscan T)
  have e : ∀ T : Table Bytes State,
      decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
        (eval H (OraclePortShortCircuit.short ([] : List (Program Bytes State Bool)))).1 ≤ 0 := by
    intro T; simp [OraclePortShortCircuit.short, eval, decoderFirstWeight]
  have s2 := short_cons_weight H (merged node p q 2) [] 0 0 le_rfl w2 e
  have s1 := short_cons_weight H (merged node p q 1) _ 0 (0 + 0) (by norm_num) w1 s2
  have s0 := short_cons_weight H (merged node p q 0) _ 0 (0 + (0 + 0)) (by norm_num) w0 s1
  have hs := s0 T
  simp only [mergedAll, List.map_cons, List.map_nil]
  linarith

theorem decision_weight_zero (node : Node) (hsep : Separated node) (stored : Bytes)
    (tr : RawCutTranscriptRun.ErasedPrefix) (m : RawCutTranscriptRun.ErasedMessage)
    (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (AspisRR.RoundKS14.decision node stored tr m)).1 ≤ 0 := by
  unfold AspisRR.RoundKS14.decision
  split
  · split
    · rename_i p q hp hq
      obtain ⟨hps, hpw, _⟩ := parsedS stored tr p hp
      have hlen := parsedSummed_length stored p hps
      have hscan := parseSummed_scan stored p hps
      simp only [eval_bind, eval, List.append_nil]
      exact mergedAll_weight_zero node hsep H p q hlen hscan T
    · simp [eval, decoderFirstWeight]
  · simp [eval, decoderFirstWeight]

#print axioms merged_weight_zero
#print axioms mergedAll_weight_zero
#print axioms decision_weight_zero
end AspisRR.RoundKS15
end
