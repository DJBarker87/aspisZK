import AspisRRKS96Represent

/-! The same representative preserves every parsed leaf entry. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS96
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisR1.BinMerkle32Path

theorem leaves_represent_cut (H : Bytes → State) (tr : List (Bytes × State))
    (frame : Bytes) (hcons : ∀ q ∈ tr, q.2 = H q.1)
    (tag : BinMerkle32Path.Byte) (width : Nat)
    (data : BinMerkleLeafRecovery.LeafData) (d : State) :
    (data, d) ∈ BinMerkleRecordedLog.leaves tag width
        (TableLogRepresentative.logOf (tableBefore emptyTable tr frame)) ↔
      (data, d) ∈ BinMerkleRecordedLog.leaves tag width (BinRawByteCutRecovery.cut tr frame) := by
  have hc : ∀ q ∈ BinRawByteCutRecovery.cut tr frame, q.2 = H q.1 :=
    fun q hq => hcons q (List.mem_of_mem_take hq)
  have hr := TableLogRepresentative.logOf_represents
    (TraceTable.replay emptyTable (BinRawByteCutRecovery.cut tr frame))
    ⟨_, TableLogRepresentative.represents_replay H _ hc⟩
  rw [RWireRawByteCutTable.replay_cut_eq_tableBefore H tr frame hcons] at hr
  have hr2 := TableLogRepresentative.represents_replay H _ hc
  rw [RWireRawByteCutTable.replay_cut_eq_tableBefore H tr frame hcons] at hr2
  rw [BinMerkleRecordedLog.mem_leaves, BinMerkleRecordedLog.mem_leaves]
  constructor <;> rintro ⟨input, hi, hp⟩ <;> refine ⟨input, ?_, hp⟩
  · exact (hr2 input d).mpr ((hr input d).mp hi)
  · exact (hr input d).mpr ((hr2 input d).mp hi)

#print axioms leaves_represent_cut
end AspisRR.RoundKS96
end
