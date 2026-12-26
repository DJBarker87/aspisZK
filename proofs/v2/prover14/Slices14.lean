import Regions14
import Window14

namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover8.Witness V2.Prover9 V2.Prover12
open f5w24_format f5w24_verify alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
attribute [local irreducible] padded paddedVec pre27 sumcheckPart27 foldsPart0 foldsPart1
  foldsPart2 foldsPart3 foldsPart4

def sem := region 16#usize 8040#usize (by decide) (by decide)
def folded := region 10120#usize 10392#usize (by decide) (by decide)
def finalMsg := region 10392#usize 12952#usize (by decide) (by decide)

theorem padded_read (a b : Usize) (hab hb) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Vec.deref paddedVec) {start := a, «end» := b} = Result.ok (region a b hab hb) := by
  obtain ⟨s,e,x⟩ := slice_index_range_u8_ok (Vec.deref paddedVec) a b hab
    (by rw [vec_deref_val_w,pad_length]; exact hb)
  rw [e]
  congr 1
  apply Slice.ext
  rw [vec_deref_val_w] at x
  exact x.trans (read_region a b hab hb).2.symm

theorem sem_len : sem.val.length = 8024 := by
  rw [sem,(read_region _ _ _ _).2,List.length_take,List.length_drop,pad_length]
  rfl

theorem row27 :
    ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      sem {start := 5619#usize} = Result.ok s ∧ bytes s.val = sumcheckPart27 := by
  obtain ⟨s,e,x⟩ := padding_tail sem 5619#usize (by rw [sem_len]; decide)
  refine ⟨s,e,?_⟩
  rw [x,bytes,List.map_drop]
  change (bytes sem.val).drop 5619 = _
  rw [sem,read_bytes,layout]
  change List.drop 5619 (List.take 8024 (List.drop 16 _)) = _
  have n := before_ood
  rw [List.length_append,sumcheckPart27_len] at n
  have len : ((pre27 ++ sumcheckPart27).drop 16).length = 8024 := by
    rw [List.length_drop,before_ood]
  have pre : pre27.length = 16+5619 := (show ∀ k : ℕ, k + 2405 = 8040 → k = 16+5619 by omega) _ n
  rw [List.drop_append_of_le_length (by rw [before_ood]; decide),List.take_left' len,
    List.drop_drop]
  exact List.drop_left' pre

theorem round_bytes : bytes round0.val = foldsPart2 := by
  rw [round0,read_bytes,layout]
  change List.take 240 (List.drop 9880 _) = _
  rw [show 9880 = 8040+1800+40 by rfl,← List.drop_drop,← List.drop_drop,
    List.drop_left' before_ood,List.drop_left' foldsPart0_len,List.drop_left' foldsPart1_len,
    List.take_left' foldsPart2_len]

theorem folded_bytes : bytes folded.val = foldsPart3 := by
  rw [folded,read_bytes,layout]
  change List.take 272 (List.drop 10120 _) = _
  rw [show 10120 = 8040+1800+40+240 by rfl,← List.drop_drop,← List.drop_drop,← List.drop_drop,
    List.drop_left' before_ood,List.drop_left' foldsPart0_len,List.drop_left' foldsPart1_len,
    List.drop_left' foldsPart2_len,List.take_left' foldsPart3_len]

theorem final_bytes : bytes finalMsg.val = foldsPart4 := by
  rw [finalMsg,read_bytes,layout]
  change List.take 2560 (List.drop 10392 _) = _
  rw [show 10392 = 8040+1800+40+240+272 by rfl,← List.drop_drop,← List.drop_drop,
    ← List.drop_drop,← List.drop_drop,List.drop_left' before_ood,List.drop_left' foldsPart0_len,
    List.drop_left' foldsPart1_len,List.drop_left' foldsPart2_len,List.drop_left' foldsPart3_len,
    List.take_left' foldsPart4_len]

theorem copy32 (s : Slice U8) (h : s.val.length = 32) :
    ∃ b : Block, core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s =
      Result.ok (.Ok b) ∧
      core.result.Result.unwrap core.fmt.DebugTryFromSliceError (.Ok b) = Result.ok b := by
  exact ⟨Array.from s.val h, by simp [core.array.TryFromArrayCopySlice.try_from,Slice.length,h],rfl⟩

theorem boundary0 : OFF_INACTIVE = Result.ok 9840#usize := by
  simp only [OFF_INACTIVE,OOD_ENDPOINTS_BYTES,OOD_POINTS,COLS,F_BYTES,ood_start,bind_ok,
    usize_mul_result 3#usize 30#usize 90#usize rfl,usize_mul_result 90#usize 20#usize 1800#usize rfl,
    usize_add_result 8040#usize 1800#usize 9840#usize rfl]

theorem boundary1 : OFF_ROUND0 = Result.ok 9880#usize := by
  rw [OFF_ROUND0,boundary0,bind_ok,INACTIVE_BYTES,G_BYTES]
  exact usize_add_result _ _ _ rfl

theorem boundary2 : OFF_FINAL = Result.ok 10392#usize := by
  rw [OFF_FINAL,round1_start,bind_ok,round_size,bind_ok]
  exact usize_add_result _ _ _ rfl

#print axioms padded_read
#print axioms row27
#print axioms copy32
#print axioms round_bytes
#print axioms folded_bytes
#print axioms final_bytes
end
end V2.Prover14.Opening
