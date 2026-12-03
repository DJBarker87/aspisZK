import AspisRR320Honest

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round320
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- The grammar affects addresses and values but not the issued read count. -/
theorem joint_log_length (node : NodeAddress) (σ : Leaf → Nat → State) (b : Leaf)
    (n : Nat) (K : Bytes → State) (x : Public) :
    (jointLog node σ b n K x).length = Round89.cellCount n + 75 := by
  simp only [jointLog, List.length_append, indexed_log_length, Round77.build_length,
    List.length_cons, List.length_nil]

theorem call_read_count (node : NodeAddress) (tape : Nat → State) (seed : Fin 1)
    (x : Public) (h : History) (H : Bytes → State) :
    (eval H (callCodeN node tape seed x h)).1.length ≤ 524362 := by
  simp only [callCodeN, publishedCode, published_eval, codeAt, jointCode]
  split_ifs with hx
  · rw [joint_eval, joint_log_length, Round155.count18]
  · simp only [eval, List.length_nil, Nat.zero_le]

theorem call_with_sampler_read_count (node : NodeAddress) (tape : Nat → State)
    (j : Nat) (seed : Fin 1) (x : Public) (h : History) (H : Bytes → State) :
    (eval H (Round196.sampleN tape j 0)).1.length +
      (eval H (callCodeN node tape seed x h)).1.length ≤ 786507 := by
  have hs := Round196.sampleN_length tape H j
  have hc := call_read_count node tape seed x h H
  omega

#print axioms joint_log_length
#print axioms call_read_count
#print axioms call_with_sampler_read_count
end AspisRR.Round320
end
