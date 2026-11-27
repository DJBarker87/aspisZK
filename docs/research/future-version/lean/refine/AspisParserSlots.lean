import AspisParserBase
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open Aeneas.Std.Result
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft

theorem qm_byteSlice_accepts
    (CodecFact_QM31 : CodecFact_QM31_accepts_prefix)
    (q : Slice U8) (off : Nat) (hb : off+16 ≤ q.val.length) :
    (∃ x, aspis_core.field.QM31.from_le_bytes (byteSlice q off 16) = .ok (some x)) ↔
      limbRange (modelBytes q) off 4 := by
  have hl := byteSlice_length q off 16 hb
  rw [CodecFact_QM31 _ (by omega)]
  have hh : slice (modelBytes (byteSlice q off 16)) 0 16 =
      modelBytes (byteSlice q off 16) := by
    simp [slice, List.take_of_length_le (by simpa [modelBytes] using hl.le)]
  rw [hh, modelBytes_byteSlice]
  exact canonical_slice_iff (modelBytes q) off 4 (by simpa [modelBytes] using hb)

private def slotTail (q : Slice U8) (s : Usize) :
    Result (core.result.Result Unit verifier.Error) := do
  let i ← lift (Std.Usize.wrapping_mul s 120#usize)
  let i1 ← lift (Std.Usize.wrapping_add i 104#usize)
  let i2 ← lift (Std.Usize.wrapping_mul s 120#usize)
  let i3 ← lift (Std.Usize.wrapping_add i2 120#usize)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) q { start := i1, «end» := i3 }
  let o ← aspis_core.field.QM31.from_le_bytes s1
  match o with
  | none =>
    ok (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Parse)
  | some _ =>
    let i4 ← lift (Std.Usize.wrapping_mul s 32#usize)
    let i5 ← lift (Std.Usize.wrapping_add 480#usize i4)
    let i6 ← lift (Std.Usize.wrapping_mul s 32#usize)
    let i7 ← lift (Std.Usize.wrapping_add 480#usize i6)
    let i8 ← lift (Std.Usize.wrapping_add i7 16#usize)
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) q
        { start := i5, «end» := i8 }
    let o1 ← aspis_core.field.QM31.from_le_bytes s2
    match o1 with
    | none =>
      ok (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Parse)
    | some _ =>
      let i9 ← lift (Std.Usize.wrapping_mul s 32#usize)
      let i10 ← lift (Std.Usize.wrapping_add 480#usize i9)
      let i11 ← lift (Std.Usize.wrapping_add i10 16#usize)
      let i12 ← lift (Std.Usize.wrapping_mul s 32#usize)
      let i13 ← lift (Std.Usize.wrapping_add 480#usize i12)
      let i14 ← lift (Std.Usize.wrapping_add i13 32#usize)
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) q
          { start := i11, «end» := i14 }
      let o2 ← aspis_core.field.QM31.from_le_bytes s3
      match o2 with
      | none =>
        ok (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Parse)
      | some _ => ok (core.result.Result.Ok ())

private theorem slot_accepts_tail (q : Slice U8) (s : Usize) :
    verifier.candidate.scan_slot q s = .ok (.Ok ()) ↔
      verifier.candidate.scan_slot_base q s = .ok (.Ok ()) ∧
        slotTail q s = .ok (.Ok ()) := by
  unfold verifier.candidate.scan_slot
  cases hm : verifier.candidate.scan_slot_base q s with
  | vis e k => simp
  | div => simp
  | ret r =>
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]
    | Ok u => cases u; simp [core.result.Result.Insts.CoreOpsTry.branch]; rfl

theorem scan_slot_accepts
    (CodecFact_M31 : CodecFact_M31_accepts)
    (CodecFact_QM31 : CodecFact_QM31_accepts_prefix)
    (q : Slice U8) (s : Usize) (hs : s.val < 4) (hq : 608 ≤ q.val.length) :
    verifier.candidate.scan_slot q s = .ok (.Ok ()) ↔ slotCanonical (modelBytes q) s.val := by
  rw [slot_accepts_tail]
  unfold slotTail
  try simp only [bind_tc_eq]
  rw [scan_slot_base_accepts CodecFact_M31 q s hs hq]
  simp only [lift, bind_ok]
  have hmul120 : (s.wrapping_mul 120#usize).val = s.val*120 :=
    usize_wrapping_mul_val_small _ _ (by simp; omega)
  have hmul32 : (s.wrapping_mul 32#usize).val = s.val*32 :=
    usize_wrapping_mul_val_small _ _ (by simp; omega)
  have hsize : 65535 < Usize.size := by
    have hh : 65535 < UScalar.size UScalarTy.Usize := UScalar.hSize 65535#usize
    simpa only [UScalar.size_UScalarTyUsize] using hh
  have idx1 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      q { start := (s.wrapping_mul 120#usize).wrapping_add 104#usize,
          «end» := (s.wrapping_mul 120#usize).wrapping_add 120#usize } =
        .ok (byteSlice q (s.val*120+104) 16) := by
    rw [range_index]
    · congr 1 <;> simp (disch := omega) [hmul120, Nat.mod_eq_of_lt]
    · simp (disch := omega) [hmul120, Nat.mod_eq_of_lt]
    · simp (disch := omega) [hmul120, Nat.mod_eq_of_lt]; omega
  have idx2 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      q { start := Usize.wrapping_add 480#usize (s.wrapping_mul 32#usize),
          «end» := (Usize.wrapping_add 480#usize (s.wrapping_mul 32#usize)).wrapping_add 16#usize } =
        .ok (byteSlice q (480+s.val*32) 16) := by
    rw [range_index]
    · congr 1 <;> simp (disch := omega) [hmul32, Nat.mod_eq_of_lt]
    · simp (disch := omega) [hmul32, Nat.mod_eq_of_lt]
    · simp (disch := omega) [hmul32, Nat.mod_eq_of_lt]; omega
  have idx3 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      q { start := (Usize.wrapping_add 480#usize (s.wrapping_mul 32#usize)).wrapping_add 16#usize,
          «end» := (Usize.wrapping_add 480#usize (s.wrapping_mul 32#usize)).wrapping_add 32#usize } =
        .ok (byteSlice q (480+s.val*32+16) 16) := by
    rw [range_index]
    · congr 1 <;> simp (disch := omega) [hmul32, Nat.mod_eq_of_lt]
    · simp (disch := omega) [hmul32, Nat.mod_eq_of_lt]
    · simp (disch := omega) [hmul32, Nat.mod_eq_of_lt]; omega
  rw [idx1]
  simp only [bind_ok]
  rw [bind_option_accepts _ _ (by simp)]
  simp only [exists_and_right]
  rw [qm_byteSlice_accepts CodecFact_QM31 _ _ (by omega)]
  rw [idx2]
  simp only [bind_ok]
  rw [bind_option_accepts _ _ (by simp)]
  simp only [exists_and_right]
  rw [qm_byteSlice_accepts CodecFact_QM31 _ _ (by omega)]
  rw [idx3]
  simp only [bind_ok]
  rw [bind_option_accepts _ _ (by simp)]
  simp only [exists_and_right]
  rw [qm_byteSlice_accepts CodecFact_QM31 _ _ (by omega)]
  simp [slotCanonical]

#print axioms qm_byteSlice_accepts
#print axioms scan_slot_accepts
#print axioms slot_accepts_tail
end AspisRefine.Parser
