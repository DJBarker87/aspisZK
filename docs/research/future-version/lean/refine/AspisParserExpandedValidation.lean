import AspisParserPaddedCanonical

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
attribute [local instance] Classical.propDecidable

/-- The canonicality join for every full compact payload, through both pinned
functions. No canonicality premise, no codec hypothesis, no external contract.
The exact length premises are the caller's ordinary expansion widths. -/
theorem expand_values_validate_iff (encoded out : Slice U8) (blocks : Nat)
    (he : encoded.val.length = 16*blocks) (ho : out.val.length = 32*blocks)
    (row : U8) :
    ∃ v, compact.expand_values encoded out = .ok (.Ok (),v) ∧
      modelBytes v = expand blocks (modelBytes encoded) ∧
      (r1_wire.validate_record_fields row v = .ok (.Ok ()) ↔
        canonical (modelBytes encoded)) := by
  obtain ⟨v,hv,hvm⟩ := expand_values_result encoded out blocks he ho
  obtain ⟨hcl,hcs,hcm⟩ := valueChunks_spec encoded blocks he
  have hvals : v.val = paddedChunks (valueChunks encoded).chunks :=
    (map_modelByte_eq _ _).mp (hvm.trans hcm.symm)
  have hb : (paddedChunks (valueChunks encoded).chunks).length ≤ Usize.max := by
    rw [← hvals]
    exact v.property
  have hslice : v = Slice.from (paddedChunks (valueChunks encoded).chunks) hb := by
    apply Slice.ext
    simpa only [Slice.from_val] using hvals
  refine ⟨v,hv,hvm,?_⟩
  rw [hslice,validate_expanded_payload _ hcs hb row]
  have hc := chunksExact_canonical encoded 4 blocks (by decide) he
  rw [← hc]
  simp only [valueChunks,List.forall_mem_map,modelBytes,Slice.from_val]
  constructor
  · intro h c hm
    exact h ⟨c,hm⟩ (by simp)
  · intro h c hm
    exact h c.val c.property

/-- Below row fourteen, the existing model checks only header and length,
then retains the payload verbatim. It imposes no canonicality condition. -/
theorem semanticRows_below14 (fuel row : Nat)
    (b : AspisV8R19.DuplexFrames.Bytes) (hrow : row < 14) :
    semanticRows (fuel+1) row b =
      (do let (tag,size) := rowShape row
          if b.length < 5+size then none else do
            if b.take 5 ≠ (⟨tag%256,Nat.mod_lt _ (by decide)⟩ :: le32 size)
            then none else do
              let tail ← semanticRows fuel (row+1) (b.drop (5+size))
              some ((b.take 5 ++ slice b 5 size)::tail)) := by
  simp [semanticRows,show ¬ 14 ≤ row by omega]

/-- Exact source-side framing path for rows below fourteen.
The arbitrary payload never reaches validate_record_fields. -/
theorem parse_record_below14 (row : U8) (record : Slice U8) (hrow : row.val < 14) :
    r1_wire.parse_record row record =
      (do let o ← r1_wire.row_shape row
          match o with
          | none => .ok (.Err r1_wire.Error.InvalidRow)
          | some (tag,size) => do
              if Slice.len record != Usize.wrapping_add 5#usize size then
                .ok (.Err (r1_wire.Error.Length row))
              else do
                let t ← Slice.index_usize record 0#usize
                if t != tag then .ok (.Err (r1_wire.Error.Tag row)) else do
                  let b0 ← Slice.index_usize record 1#usize
                  let b1 ← Slice.index_usize record 2#usize
                  let b2 ← Slice.index_usize record 3#usize
                  let b3 ← Slice.index_usize record 4#usize
                  let n := core.num.U32.from_le_bytes (Array.make 4#usize [b0,b1,b2,b3])
                  if UScalar.cast .Usize n != size then .ok (.Err (r1_wire.Error.Length row))
                  else do
                    let p ← core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) record {start := 5#usize}
                    .ok (.Ok p)) := by
  have hr : ¬ 14#u8 ≤ row := by simp only [UScalar.le_equiv]; change ¬ 14 ≤ row.val; omega
  simp [r1_wire.parse_record,hr,lift]
  congr 1
  funext o
  cases o with
  | none => rfl
  | some p => rcases p with ⟨tag,size⟩; rfl

#print axioms expand_values_validate_iff
#print axioms semanticRows_below14
#print axioms parse_record_below14
end AspisRefine.Parser
