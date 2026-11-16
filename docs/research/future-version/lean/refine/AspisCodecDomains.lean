import AspisCodecLengthFinding

/-! Whole-domain control flow of the pinned slice decoders.  These are
source-helper facts; the strict model correspondence is a separate obligation. -/
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- Retain the first `n` literal source bytes, including their order. -/
def codecTake (n : Nat) (bytes : Slice U8) : Slice U8 :=
  Slice.from (bytes.val.take n) (by
    have := bytes.property
    exact le_trans (List.length_take_le' _ _) this)

private theorem codec_range_take (bytes : Slice U8) (n : Nat)
    (r : core.ops.range.Range Usize) (hn : n ≤ bytes.val.length)
    (he : r.end.val ≤ n) :
    core.slice.index.SliceIndexRangeUsizeSlice.index r (codecTake n bytes) =
      core.slice.index.SliceIndexRangeUsizeSlice.index r bytes := by
  have hl : (codecTake n bytes).val.length = n := by
    simp [codecTake, List.length_take, Nat.min_eq_left hn]
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index
  simp only [UScalar.le_equiv, Slice.length, hl]
  by_cases hr : r.start.val ≤ r.end.val
  · simp only [hr, he, le_trans he hn, and_self, ↓reduceIte]
    congr 1
    apply Slice.ext
    simp only [codecTake, Slice.from_val, List.slice, List.drop_take, List.take_take]
    rw [Nat.min_eq_left (Nat.sub_le_sub_right he _)]
  · simp [hr]

/-- CM31 ignores every byte after the first eight. -/
theorem cm31_from_le_bytes_prefix (bytes : Slice U8)
    (h : 8 ≤ bytes.val.length) :
    aspis_core.field.CM31.from_le_bytes bytes =
      aspis_core.field.CM31.from_le_bytes (codecTake 8 bytes) := by
  have h0 := codec_range_take bytes 8
    ({ start := 0#usize, «end» := 4#usize } : core.ops.range.Range Usize) h (by scalar_tac)
  have h1 := codec_range_take bytes 8
    ({ start := 4#usize, «end» := 8#usize } : core.ops.range.Range Usize) h (by scalar_tac)
  unfold aspis_core.field.CM31.from_le_bytes
  simp only [Slice.index_SliceIndexRangeUsizeSliceInst, h0, h1]

/-- QM31 ignores every byte after the first sixteen. -/
theorem qm31_from_le_bytes_prefix (bytes : Slice U8)
    (h : 16 ≤ bytes.val.length) :
    aspis_core.field.QM31.from_le_bytes bytes =
      aspis_core.field.QM31.from_le_bytes (codecTake 16 bytes) := by
  have h0 := codec_range_take bytes 16
    ({ start := 0#usize, «end» := 8#usize } : core.ops.range.Range Usize) h (by scalar_tac)
  have h1 := codec_range_take bytes 16
    ({ start := 8#usize, «end» := 16#usize } : core.ops.range.Range Usize) h (by scalar_tac)
  unfold aspis_core.field.QM31.from_le_bytes
  simp only [Slice.index_SliceIndexRangeUsizeSliceInst, h0, h1]

/-- CM31 aborts at its first range index when even one word is unavailable. -/
theorem cm31_from_le_bytes_below_four (bytes : Slice U8)
    (h : bytes.val.length < 4) :
    aspis_core.field.CM31.from_le_bytes bytes = Result.fail .panic := by
  have hg : ¬ (4 ≤ bytes.val.length) := by omega
  simp [aspis_core.field.CM31.from_le_bytes,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index, hg]

/-- QM31 aborts at its first range index when its first half is unavailable. -/
theorem qm31_from_le_bytes_below_eight (bytes : Slice U8)
    (h : bytes.val.length < 8) :
    aspis_core.field.QM31.from_le_bytes bytes = Result.fail .panic := by
  have hg : ¬ (8 ≤ bytes.val.length) := by omega
  simp [aspis_core.field.QM31.from_le_bytes,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index, hg]

/-- An M31 read of the first four bytes, retaining the source's failure result. -/
def codecHeadM31 (bytes : Slice U8) : Result (Option aspis_core.field.M31) := do
  let s ← core.slice.index.SliceIndexRangeUsizeSlice.index
    { start := 0#usize, «end» := 4#usize } bytes
  let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
  match r with
  | core.result.Result.Ok value => aspis_core.field.M31.from_le_bytes value
  | core.result.Result.Err _ => Result.ok none

/-- Exact short CM31 behaviour: early noncanonical rejection can precede
an attempted out-of-bounds read of the second word. -/
theorem cm31_from_le_bytes_short (bytes : Slice U8)
    (h : bytes.val.length < 8) :
    aspis_core.field.CM31.from_le_bytes bytes =
      (do let first ← codecHeadM31 bytes
          match first with
          | none => Result.ok none
          | some _ => Result.fail .panic) := by
  have h8 : ¬ (8 ≤ bytes.val.length) := by omega
  simp [aspis_core.field.CM31.from_le_bytes, codecHeadM31,
    core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index, h8]
  congr 1
  funext s
  congr 1
  funext r
  cases r <;> simp <;> rfl

/-- Exact short QM31 behaviour, including rejection by its first half. -/
theorem qm31_from_le_bytes_short (bytes : Slice U8)
    (h : bytes.val.length < 16) :
    aspis_core.field.QM31.from_le_bytes bytes =
      (do let s ← core.slice.index.SliceIndexRangeUsizeSlice.index
            { start := 0#usize, «end» := 8#usize } bytes
          let first ← aspis_core.field.CM31.from_le_bytes s
          match first with
          | none => Result.ok none
          | some _ => Result.fail .panic) := by
  have h16 : ¬ (16 ≤ bytes.val.length) := by omega
  simp [aspis_core.field.QM31.from_le_bytes,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index, h16]
  rfl

/-- WideExact is strict, unlike CM31/QM31: both short and trailing input
return `ok none` before any byte is indexed. -/
theorem wide_from_le_bytes_wrong_length (bytes : Slice U8)
    (h : bytes.val.length ≠ 32) :
    aspis_core.field.wide_exact.WideExact.from_le_bytes bytes = Result.ok none := by
  have hn : Slice.len bytes ≠ aspis_core.field.wide_exact.WideExact.BYTE_LEN := by
    intro he
    have := congrArg UScalar.val he
    apply h
    simpa [aspis_core.field.wide_exact.WideExact.BYTE_LEN] using this
  simp [aspis_core.field.wide_exact.WideExact.from_le_bytes, hn]

#print axioms cm31_from_le_bytes_prefix
#print axioms qm31_from_le_bytes_prefix
#print axioms cm31_from_le_bytes_below_four
#print axioms qm31_from_le_bytes_below_eight
#print axioms cm31_from_le_bytes_short
#print axioms qm31_from_le_bytes_short
#print axioms wide_from_le_bytes_wrong_length
end AspisRefine
