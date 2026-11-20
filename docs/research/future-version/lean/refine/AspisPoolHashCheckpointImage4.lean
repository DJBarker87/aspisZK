import AspisWithdrawComputationGoals18
import AspisPoolHashLaneEncode3
import Mathlib.Tactic.FinCases

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix18 AspisRefine.PoolHash2 AspisRefine.PoolHash3

/-- Eight symbolic little-endian words; no integer encoding is reduced. -/
def sequenceBytes4 (a : Array U64 8#usize) : List U8 :=
  (core.num.U64.to_le_bytes a[0]!).val ++ (core.num.U64.to_le_bytes a[1]!).val ++
  (core.num.U64.to_le_bytes a[2]!).val ++ (core.num.U64.to_le_bytes a[3]!).val ++
  (core.num.U64.to_le_bytes a[4]!).val ++ (core.num.U64.to_le_bytes a[5]!).val ++
  (core.num.U64.to_le_bytes a[6]!).val ++ (core.num.U64.to_le_bytes a[7]!).val

theorem sequence_bytes_length4 (a : Array U64 8#usize) : (sequenceBytes4 a).length = 64 := by
  simp [sequenceBytes4]

def checkpointHead4 (c : Checkpoint18) : List U8 :=
  [65#u8,83#u8,67#u8,56#u8,2#u8,8#u8,1#u8,c.bump] ++ c.master.val ++ c.deployment_domain.val ++
    (core.num.U64.to_le_bytes c.checkpoint_sequence).val ++ (digestEncoderBytes c.global_root).val

theorem checkpoint_head_length4 (c : Checkpoint18) : (checkpointHead4 c).length = 112 := by
  simp [checkpointHead4,-List.reduceReplicate]

def checkpointPartial4 (c : Checkpoint18) (i : Nat) (hi : i ≤ 8) : Array U8 192#usize :=
  Array.make 192#usize (checkpointHead4 c ++ (sequenceBytes4 c.lane_sequences).take (8*i) ++ List.replicate (64-8*i) 0#u8 ++ List.replicate 16 0#u8)
    (by simp only [List.length_append,checkpoint_head_length4,List.length_take,sequence_bytes_length4,List.length_replicate,UScalar.ofNatCore_val_eq]; omega)

def checkpointImage4 (c : Checkpoint18) : Array U8 192#usize := checkpointPartial4 c 8 (by omega)

theorem checkpoint_sequence_range4 (c : Checkpoint18) (i : Fin 8) :
    (checkpointImage4 c).val.slice (112+8*i.val) (120+8*i.val) =
      (core.num.U64.to_le_bytes c.lane_sequences[i.val]!).val := by
  have len := checkpoint_head_length4 c
  fin_cases i <;>
    simp [-List.reduceReplicate,checkpointImage4,checkpointPartial4,Array.make_val,
      sequenceBytes4,List.slice,List.take_append,List.drop_append,List.take_take,List.append_assoc,len]

#print axioms sequence_bytes_length4
#print axioms checkpoint_head_length4
#print axioms checkpoint_sequence_range4
end AspisRefine.PoolHash4
end
