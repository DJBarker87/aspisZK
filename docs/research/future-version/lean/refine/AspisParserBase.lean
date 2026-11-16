import AspisParserSlices
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft

/-- Acceptance projection of P1-CODEC's four-byte model decoder theorem. -/
def CodecFact_M31_accepts : Prop :=
  ∀ a : Array U8 4#usize,
    (∃ x, aspis_core.field.M31.from_le_bytes a = .ok (some x)) ↔
      little (a.val.map modelByte) < 2147483647

theorem baseLimbRead_accepts
    (CodecFact_M31 : CodecFact_M31_accepts)
    (q : Slice U8) (s l : Usize) (hs : s.val < 4) (hl : l.val < 26)
    (hq : 608 ≤ q.val.length) :
    (∃ x, baseLimbRead q s l = .ok (some x)) ↔
      little (slice (modelBytes q) (s.val*120+4*l.val) 4) < 2147483647 := by
  have hm : (s.wrapping_mul 120#usize).val = s.val*120 :=
    usize_wrapping_mul_val_small _ _ (by simp; omega)
  have hm' : (l.wrapping_mul 4#usize).val = l.val*4 :=
    usize_wrapping_mul_val_small _ _ (by simp; omega)
  have ha : ((s.wrapping_mul 120#usize).wrapping_add (l.wrapping_mul 4#usize)).val =
      s.val*120+l.val*4 := by
    rw [usize_wrapping_add_val_small _ _ (by rw [hm,hm']; omega),hm,hm']
  have hz : (((s.wrapping_mul 120#usize).wrapping_add (l.wrapping_mul 4#usize)).wrapping_add 4#usize).val =
      s.val*120+l.val*4+4 := by
    rw [usize_wrapping_add_val_small _ _ (by rw [ha]; simp; omega),ha]
    rfl
  unfold baseLimbRead
  simp only [lift, bind_ok]
  rw [range_index _ _ _ (by rw [ha,hz]; omega) (by rw [hz]; omega)]
  rw [ha,hz]
  simp only [Nat.add_sub_cancel_left]
  have hlen : (byteSlice q (s.val*120+l.val*4) 4).val.length = 4 :=
    byteSlice_length _ _ _ (by omega)
  simp [core.array.TryFromArrayCopySlice.try_from, hlen, core.result.Result.unwrap]
  rw [CodecFact_M31]
  simp [byteSlice, modelBytes, slice, List.map_take, List.map_drop, Nat.mul_comm]

theorem scan_slot_base_accepts
    (CodecFact_M31 : CodecFact_M31_accepts)
    (q : Slice U8) (s : Usize) (hs : s.val < 4) (hq : 608 ≤ q.val.length) :
    verifier.candidate.scan_slot_base q s = .ok (.Ok ()) ↔
      limbRange (modelBytes q) (s.val*120) 26 := by
  unfold verifier.candidate.scan_slot_base
  rw [scan_slot_base_loop_accepts]
  constructor
  · intro ha j hj
    let l : Usize := Usize.ofNatCore j (by scalar_tac)
    have hh := ha l (by simp) (by simpa [l] using hj)
    exact (baseLimbRead_accepts CodecFact_M31 q s l hs (by simpa [l] using hj) hq).mp hh
  · intro ha l h0 hl
    apply (baseLimbRead_accepts CodecFact_M31 q s l hs (by simpa using hl) hq).mpr
    exact ha l.val (by simpa using hl)

#print axioms scan_slot_base_accepts
#print axioms baseLimbRead_accepts
end AspisRefine.Parser
