import AspisParserRecordAt
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft

/-- The complementary bounded-endpoint case: an unavailable framed interval
rejects cleanly before parse_record can inspect any header or field bytes. -/
theorem parse_record_at_short (bytes : Slice U8) (row : U8) (offset : Usize)
    (hrow : row.val<27)
    (hsmall : offset.val+5+(rowShape row.val).2≤65535)
    (hshort : bytes.val.length<offset.val+5+(rowShape row.val).2) :
    r1_wire.parse_record_at bytes row offset = .ok (.Err (r1_wire.Error.Length row)) := by
  obtain ⟨tag,size,hshape,_,hsize⟩ := row_shape_model row hrow
  let len := Usize.wrapping_add 5#usize size
  let next := Usize.wrapping_add offset len
  have hlen : len.val=5+size.val := usize_wrapping_add_val_small _ _ (by simp; omega)
  have hnext : next.val=offset.val+5+size.val := by
    dsimp [next]
    rw [usize_wrapping_add_val_small _ _ (by omega),hlen]
    omega
  have hg : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      bytes {start := offset,«end» := next} = .ok none := by
    simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,
      UScalar.le_equiv,show ¬ next.val≤bytes.val.length by omega]
  simp only [r1_wire.parse_record_at,hshape,bind_ok,core.option.Option.unwrap,
    Result.ofOption,lift]
  change (Aeneas.Std.bind (core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
    bytes {start := offset,«end» := next}) _) = _
  rw [hg]
  simp only [bind_ok]

#print axioms parse_record_at_short
end AspisRefine.Parser
