import Seeds8
import Range8

namespace V2.Prover8
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO.Exchange
open V2.Prover7.Withdrawal V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def stepBlock (s : SeedExpander Unit) : U64 × Block × Usize :=
  if s.word = 8#usize then
    (core.num.U64.wrapping_add s.counter 1#u64, maskExpanderBlockSpec sha256Real s.seed s.counter, 0#usize)
  else (s.counter,s.block,s.word)

/-- The four-byte slice in SeedExpander.next_word starts at offset 4i. -/
theorem next (s : SeedExpander Unit) (c : U64) (b : Block) (i : Usize)
    (st : stepBlock s = (c,b,i)) (hilt : i.val < 8) :
    ∃ w, SeedExpander.next_word alg s =
        Result.ok (w,{s with counter := c, block := b, word := i.wrapping_add 1#usize}) ∧
      (w &&& 2147483647#u32).val = (blockLowWords b ⟨i.val,hilt⟩).val := by
  have h4i : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
    rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
    have hmax : (32 : ℕ) < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow_big 32 (by decide)
    exact Nat.mod_eq_of_lt (by change 4 * i.val < _; omega)
  have h4i4 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 4#usize).val = 4 * i.val + 4 := by
    rw [Usize.wrapping_add_val_eq, UScalar.size_def, h4i]
    have hmax : (36 : ℕ) < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow_big 36 (by decide)
    exact Nat.mod_eq_of_lt (by change 4 * i.val + 4 < _; omega)
  let lo := Usize.wrapping_mul 4#usize i
  let hi' := Usize.wrapping_add lo 4#usize
  have hlo_val : lo.val = 4 * i.val := h4i
  have hhi_val : hi'.val = 4 * i.val + 4 := h4i4
  have h32 : (32#usize).val = 32 := rfl
  have h4 : (4#usize).val = 4 := rfl
  obtain ⟨a, ha_ok, ha_val⟩ := slice_range_try_from (m := 4#usize) b lo hi'
    (by omega) (by omega) (by omega)
  have ha_word : (core.num.U32.from_le_bytes a).val = Payload.word (V2.ProverRefine2.bytes b.val) (4 * i.val) := by
    rw [codec_u32_from_le_bytes, ha_val, hlo_val, h4]
    have hba : V2.ProverRefine2.bytes ((b.val.drop (4 * i.val)).take 4) =
        ((V2.ProverRefine2.bytes b.val).drop (4 * i.val)).take 4 := by
      simp [V2.ProverRefine2.bytes, List.map_take, List.map_drop]
    rw [hba]; unfold Payload.word
    simp only [List.getElem?_take_of_lt (show 0 < 4 by omega),
      List.getElem?_take_of_lt (show 1 < 4 by omega),
      List.getElem?_take_of_lt (show 2 < 4 by omega),
      List.getElem?_take_of_lt (show 3 < 4 by omega),
      List.getElem?_drop, Nat.add_zero]
  refine ⟨core.num.U32.from_le_bytes a,?_,?_⟩
  · rw [seed_expander_next_word_refines alg () _ (pureDigest32_spec _) s rfl]
    unfold maskExpanderNextWordSpec
    dsimp only
    unfold stepBlock at st
    rw [st]
    change (do
      let (w,st') ← (do
        let z ← core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice U8)) b {start := lo, «end» := hi'}
        let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 z
        let x ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
        Result.ok (core.num.U32.from_le_bytes x,
          (⟨s.seed,c,b,i.wrapping_add 1#usize⟩ : MaskExpanderState)))
      Result.ok (w,{s with counter := st'.counter, block := st'.block, word := st'.word})) = _
    have unpack : (do
        let z ← core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice U8)) b {start := lo, «end» := hi'}
        let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 z
        let x ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
        Result.ok (core.num.U32.from_le_bytes x,
          (⟨s.seed,c,b,i.wrapping_add 1#usize⟩ : MaskExpanderState))) =
        (do
        let x ← (do
          let z ← core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice U8)) b {start := lo, «end» := hi'}
          let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 z
          core.result.Result.unwrap core.fmt.DebugTryFromSliceError r)
        Result.ok (core.num.U32.from_le_bytes x,
          (⟨s.seed,c,b,i.wrapping_add 1#usize⟩ : MaskExpanderState))) := by
      simp; rfl
    rw [unpack,ha_ok]
    simp
  · rw [UScalar.val_and,ha_word,show (2147483647#u32).val = 2^31-1 by decide,
       Nat.and_two_pow_sub_one_eq_mod]
    rfl

theorem m31 (s : SeedExpander Unit) (c : U64) (b : Block) (i : Usize)
    (st : stepBlock s = (c,b,i)) (hi : i.val < 8)
    (hlt : (blockLowWords b ⟨i.val,hi⟩).val < p) :
    ∃ w, SeedExpander.m31 alg s =
        Result.ok (.Ok w,{s with counter := c, block := b, word := i.wrapping_add 1#usize}) ∧
      w.val = (blockLowWords b ⟨i.val,hi⟩).val := by
  obtain ⟨w,hw,hv⟩ := next s c b i st hi
  have lt : w &&& 2147483647#u32 < aspis_core.field.P := by
    change (w &&& 2147483647#u32).val < aspis_core.field.P.val
    rwa [hv,emitted_P_val]
  refine ⟨_,?_,hv⟩
  obtain ⟨j,hj,_⟩ := range_next_lt' 0#usize 16#usize (by decide) (by decide)
  unfold SeedExpander.m31 SeedExpander.m31_loop MASK_SAMPLE_RETRY_LIMIT
  rw [loop]
  dsimp only [SeedExpander.m31_loop.body]
  rw [hj,prod_bind_ok]
  dsimp only
  rw [hw,prod_bind_ok,bind_lift,ite_eq_left lt,bind_ok]

#print axioms next
#print axioms m31
end
end V2.Prover8
