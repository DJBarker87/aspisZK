import AspisFinalRange
import AspisCodecDecodePair

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe.verifier.candidate.one_tx

/-- Per-round certificate payload; surplus certificate bytes are not read. -/
def finalRoundBytes (certificate : Slice U8) (b : Nat) : Slice U8 :=
  Slice.from (certificate.val.slice (64*b) (64*b+64)) (by
    have := List.slice_length_le (64*b) (64*b+64) certificate.val
    have := certificate.property
    omega)

theorem final_round_offsets (b : Usize) (hb : b.val < 6) :
    (Usize.wrapping_mul 64#usize b).val = 64*b.val ∧
    (Usize.wrapping_add (Usize.wrapping_mul 64#usize b) 64#usize).val = 64*b.val+64 := by
  have hm : (Usize.wrapping_mul 64#usize b).val = 64*b.val := by
    apply geometry_small_mul
    change 64*b.val < 4294967296
    omega
  refine ⟨hm,?_⟩
  have ha : (Usize.wrapping_mul 64#usize b).val + (64#usize).val < 4294967296 := by
    rw [hm]; change 64*b.val+64 < 4294967296; omega
  simpa only [hm,UScalar.ofNatCore_val_eq] using geometry_small_add _ _ ha

/-- Rows 34..39: the cast loses no bits and the U8 addition does not wrap. -/
theorem final_round_tag_no_wrap (b : Usize) (hb : b.val < 6) :
    (UScalar.cast .U8 b).val = b.val ∧
    (U8.wrapping_add ROW_ROUND (UScalar.cast .U8 b)).val = 34+b.val := by
  have hc : (UScalar.cast .U8 b).val = b.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U8 b (by change b.val < 256; omega)
  refine ⟨hc,?_⟩
  have hr : ROW_ROUND = 34#u8 := by unfold ROW_ROUND; rfl
  rw [U8.wrapping_add_val_eq,UScalar.size_def,hr,hc]
  change (34+b.val)%256 = 34+b.val
  exact Nat.mod_eq_of_lt (by omega)

/-- Exact short-certificate abort of a live round; no transcript update. -/
theorem final_round_short {H : Type} (dig : aspis_core.digest.Digest32 H)
    (certificate : Slice U8) (it : core.ops.range.Range Usize)
    (t : aspis_r1_cost_probe.transcript.Transcript H)
    (current : aspis_core.field.wide_exact.WideExact)
    (r : Array aspis_core.field.QM31 6#usize)
    (hb : it.start.val < 6) (he : it.end = 6#usize)
    (hlen : certificate.val.length < 64*it.start.val+64) :
    final_rounds_loop.body dig certificate it t current r = Result.fail .panic := by
  obtain ⟨it',hi,hs,he'⟩ := Final.range_next_some it (by simpa [he] using hb)
  obtain ⟨hm,ha⟩ := final_round_offsets it.start hb
  have hbnd : ¬(64*it.start.val ≤ 64*it.start.val+64 ∧
      64*it.start.val+64 ≤ certificate.val.length) := by omega
  have hsiz : 384 < Usize.size := by scalar_tac
  have hm0 : 64*it.start.val < Usize.size := by
    omega
  have ha0 : 64*it.start.val+64 < Usize.size := by
    omega
  simp [final_rounds_loop.body,hi,bind_lift,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,hm,ha,Nat.mod_eq_of_lt hm0,Nat.mod_eq_of_lt ha0,show ¬64*it.start.val+64 ≤ certificate.val.length by omega]

/-- Noncanonical c0 rejects before scalar_k is called, preserving t exactly.
The read equality names this branch's canonical decoder outcome. -/
theorem final_round_bad_c0 {H : Type} (dig : aspis_core.digest.Digest32 H)
    (certificate : Slice U8) (it : core.ops.range.Range Usize)
    (t : aspis_r1_cost_probe.transcript.Transcript H)
    (current : aspis_core.field.wide_exact.WideExact)
    (r : Array aspis_core.field.QM31 6#usize)
    (hb : it.start.val < 6) (he : it.end = 6#usize)
    (hlen : 64*it.start.val+64 ≤ certificate.val.length)
    (bad : aspis_core.field.wide_exact.WideExact.from_le_bytes
      (codecTake 32 (finalRoundBytes certificate it.start.val)) = Result.ok none) :
    final_rounds_loop.body dig certificate it t current r =
      Result.ok (ControlFlow.done (.Err aspis_r1_cost_probe.verifier.Error.Parse,t)) := by
  obtain ⟨it',hi,hs,he'⟩ := Final.range_next_some it (by simpa [he] using hb)
  obtain ⟨hm,ha⟩ := final_round_offsets it.start hb
  have hbytes : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      certificate {start := (Usize.wrapping_mul 64#usize it.start), «end» := Usize.wrapping_add (Usize.wrapping_mul 64#usize it.start) 64#usize} =
      Result.ok (finalRoundBytes certificate it.start.val) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
      finalRoundBytes,hm,ha,hlen]
  have hlenb : (finalRoundBytes certificate it.start.val).val.length = 64 := by
    simp [finalRoundBytes,List.slice_length]; omega
  have hlo : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (finalRoundBytes certificate it.start.val) {«end» := 32#usize} =
      Result.ok (codecTake 32 (finalRoundBytes certificate it.start.val)) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
      codecTake,hlenb]
  simp only [core.slice.index.Slice.index] at hbytes hlo
  simp [final_rounds_loop.body,hi,bind_lift,hbytes,hlo,bad]

/-- Noncanonical c2 rejects before scalar_k is called, preserving t exactly.
The read equality names this branch's canonical decoder outcome. -/
theorem final_round_bad_c2 {H : Type} (dig : aspis_core.digest.Digest32 H)
    (certificate : Slice U8) (it : core.ops.range.Range Usize)
    (t : aspis_r1_cost_probe.transcript.Transcript H)
    (current : aspis_core.field.wide_exact.WideExact)
    (r : Array aspis_core.field.QM31 6#usize)
    (hb : it.start.val < 6) (he : it.end = 6#usize)
    (hlen : 64*it.start.val+64 ≤ certificate.val.length)
    (c0 : aspis_core.field.wide_exact.WideExact)
    (good : aspis_core.field.wide_exact.WideExact.from_le_bytes
      (codecTake 32 (finalRoundBytes certificate it.start.val)) = Result.ok (some c0))
    (bad : aspis_core.field.wide_exact.WideExact.from_le_bytes
      (codecPairRight (finalRoundBytes certificate it.start.val)) = Result.ok none) :
    final_rounds_loop.body dig certificate it t current r =
      Result.ok (ControlFlow.done (.Err aspis_r1_cost_probe.verifier.Error.Parse,t)) := by
  obtain ⟨it',hi,hs,he'⟩ := Final.range_next_some it (by simpa [he] using hb)
  obtain ⟨hm,ha⟩ := final_round_offsets it.start hb
  have hbytes : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      certificate {start := (Usize.wrapping_mul 64#usize it.start), «end» := Usize.wrapping_add (Usize.wrapping_mul 64#usize it.start) 64#usize} =
      Result.ok (finalRoundBytes certificate it.start.val) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
      finalRoundBytes,hm,ha,hlen]
  have hlenb : (finalRoundBytes certificate it.start.val).val.length = 64 := by
    simp [finalRoundBytes,List.slice_length]; omega
  have hlo : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (finalRoundBytes certificate it.start.val) {«end» := 32#usize} =
      Result.ok (codecTake 32 (finalRoundBytes certificate it.start.val)) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
      codecTake,hlenb]
  have hhi : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      (finalRoundBytes certificate it.start.val) {start := 32#usize} =
      Result.ok (codecPairRight (finalRoundBytes certificate it.start.val)) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      codecPairRight,Slice.drop,hlenb]
  simp only [core.slice.index.Slice.index] at hbytes hlo hhi
  simp [final_rounds_loop.body,hi,bind_lift,hbytes,hlo,good,hhi,bad]

#print axioms final_round_offsets
#print axioms final_round_tag_no_wrap
#print axioms final_round_short
#print axioms final_round_bad_c0
#print axioms final_round_bad_c2
end AspisRefine
