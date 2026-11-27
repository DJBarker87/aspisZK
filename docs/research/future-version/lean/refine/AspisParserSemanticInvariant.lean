import AspisParserSemanticRow
import AspisParserSemanticRoot

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
attribute [local instance] Classical.propDecidable
noncomputable section

/-- Stored width from the existing model's row shape. -/
def rowStored (row : Nat) : Nat :=
  if 14 ≤ row then (rowShape row).2 / 2 else (rowShape row).2

/-- The output payload of expansion, without adding a canonicality check. -/
def expandedRowPayload (encoded : Slice U8) (row src : Nat) :=
  if 14 ≤ row then expand ((rowShape row).2/32)
    (modelBytes (byteSlice encoded (src+5) (rowStored row)))
  else modelBytes (byteSlice encoded (src+5) (rowStored row))

theorem take_setSlice_prefix {α : Type} (b p : List α) (i n : Nat)
    (hn : n ≤ i) (hi : i ≤ b.length) :
    (b.setSlice! i p).take n = b.take n := by
  simp only [List.setSlice!]
  rw [List.take_append_of_le_length (by simp; omega)]
  rw [List.take_append_of_le_length (by simp; omega)]
  simp [List.take_take,Nat.min_eq_left hn]

/-- Every in-range row of the pinned outer expansion. This discharges the
shape premise of the two generic source helpers. Earlier output bytes (hence
root and earlier headers) are preserved; the current header is copied exactly;
both offsets advance by their correct stored/logical widths. -/
theorem semanticStep_row_invariant (encoded out : Slice U8) (row : U8)
    (iter : core.ops.range.Range U8) (src dst : Usize)
    (hrow : row.val < 27)
    (he : encoded.val.length = 7015) (ho : out.val.length = 13831)
    (hs : src.val+5+rowStored row.val ≤ 7015)
    (hd : dst.val+5+(rowShape row.val).2 ≤ 13831) :
    ∃ v src2 dst2,
      semanticStep encoded out row iter src dst = .ok (.cont (iter,v,src2,dst2)) ∧
      src2.val = src.val+5+rowStored row.val ∧
      dst2.val = dst.val+5+(rowShape row.val).2 ∧
      v.val.length = out.val.length ∧
      modelBytes v = ((modelBytes out).setSlice! dst.val
        (modelBytes (byteSlice encoded src.val 5))).setSlice! (dst.val+5)
          (expandedRowPayload encoded row.val src.val) ∧
      (modelBytes v).take dst.val = (modelBytes out).take dst.val := by
  obtain ⟨tag,size,hshape,htag,hsize⟩ := row_shape_model row hrow
  let blocks := (rowShape row.val).2/32
  have hm : size.val = 32*blocks := by
    rw [hsize]
    dsimp [blocks]
    unfold rowShape
    split_ifs <;> norm_num
  have main : ∃ v src2 dst2,
      semanticStep encoded out row iter src dst = .ok (.cont (iter,v,src2,dst2)) ∧
      src2.val = src.val+5+rowStored row.val ∧
      dst2.val = dst.val+5+(rowShape row.val).2 ∧
      v.val.length = out.val.length ∧
      modelBytes v = ((modelBytes out).setSlice! dst.val
        (modelBytes (byteSlice encoded src.val 5))).setSlice! (dst.val+5)
          (expandedRowPayload encoded row.val src.val) := by
    by_cases hc : 14 ≤ row.val
    · have hstored : rowStored row.val = 16*blocks := by
        simp only [rowStored,if_pos hc]
        rw [← hsize,hm]
        omega
      obtain ⟨v,s,d,hv,hsv,hdv,hl,hvm⟩ := semanticStep_compact encoded out row tag
        iter src dst size blocks hshape hc hm he ho
        (by rw [hstored] at hs; exact hs) (by omega)
      refine ⟨v,s,d,hv,by omega,by omega,hl,?_⟩
      simpa only [expandedRowPayload,if_pos hc,hstored,blocks] using hvm
    · obtain ⟨v,s,d,hv,hsv,hdv,hl,hvv⟩ := semanticStep_plain encoded out row tag
        iter src dst size hshape (by omega) he ho
        (by simpa [rowStored,hc,← hsize] using hs) (by omega)
      refine ⟨v,s,d,hv,?_,by omega,hl,?_⟩
      · simpa [rowStored,hc,hsize] using hsv
      · simp only [modelBytes,hvv,List.map_setSlice!]
        simp only [expandedRowPayload,rowStored,if_neg hc]
        rw [hsize]
        rfl
  obtain ⟨v,s,d,hv,hsv,hdv,hl,hvm⟩ := main
  refine ⟨v,s,d,hv,hsv,hdv,hl,hvm,?_⟩
  rw [hvm,take_setSlice_prefix _ _ _ _ (by omega) (by simp [modelBytes,ho]; omega),
    take_setSlice_prefix _ _ _ _ (by omega) (by simp [modelBytes,ho]; omega)]

#print axioms take_setSlice_prefix
#print axioms semanticStep_row_invariant
end
end AspisRefine.Parser
