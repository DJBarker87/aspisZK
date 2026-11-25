import AspisRRKSC2Budget
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC2
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisRR.RoundKS14 AspisRR.RoundKS2 AspisRR.RoundKS4 AspisR33
attribute [local instance] Classical.propDecidable

theorem merged_node_budget (node : Node) (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (kind : Nat) (hk : kind < 3) :
    (eval H (merged node p q kind)).1.length + 1 ≤ 44 + mergedCapacity kind := by
  have pos : 0 < mergedCapacity kind := by interval_cases kind <;> decide
  have h := merged_bound_node node 22 (mergedCapacity kind) (mergedStart kind) (sortedAll q kind) H p q kind pos
  rw [sortedAll_length] at h
  exact h

theorem mergedAll_node_budget (node : Node) (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) : (eval H (mergedAll node p q)).1.length ≤ 975 := by
  have hs := short_length H ([0,1,2].map (merged node p q))
  have h0 := merged_node_budget node H p q 0 (by decide)
  have h1 := merged_node_budget node H p q 1 (by decide)
  have h2 := merged_node_budget node H p q 2 (by decide)
  have c0 : mergedCapacity 0 = 296 := rfl
  have c1 : mergedCapacity 1 = 296 := rfl
  have c2 : mergedCapacity 2 = 254 := rfl
  rw [c0] at h0; rw [c1] at h1; rw [c2] at h2
  simp only [mergedAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs ⊢
  omega

theorem decision_node_budget (node : Node) (stored : Bytes) (H : Bytes → State)
    (tr : RawCutTranscriptRun.ErasedPrefix) (m : RawCutTranscriptRun.ErasedMessage) :
    (eval H (decision node stored tr m)).1.length ≤ 975 := by
  unfold AspisRR.RoundKS14.decision
  split
  · split
    · rename_i p q _ _
      have b := mergedAll_node_budget node H p q
      simp only [eval_bind, eval, List.append_nil]
      exact b
    · simp [eval]
  · simp [eval]

theorem verifier_reads_nodeC (D : LiteralByteProtocol.Decoder) (input : Input) (H : Bytes → State) :
    (eval H (HitMass.verifier D (decision separatedNode) input)).1.length ≤ 1111 := by
  unfold HitMass.verifier
  simp only [Decision.verifier, eval_bind, List.length_append]
  exact Nat.add_le_add (transcript_budget D _ input.stored H input.statement input.proof)
    (decision_node_budget separatedNode input.stored H _ _)

#print axioms merged_node_budget
#print axioms mergedAll_node_budget
#print axioms decision_node_budget
#print axioms verifier_reads_nodeC
end AspisRR.RoundKSC2
end
