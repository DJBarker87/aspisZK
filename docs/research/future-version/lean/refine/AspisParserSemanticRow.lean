import AspisParserRowShapes

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft

/-- Source helper for a compact row: exact header and payload writes, exact
advanced offsets, and preservation of the output length. Shape is an evaluated
source operation here, not an assumed semantic refinement. -/
theorem semanticStep_compact (encoded out : Slice U8) (row tag : U8)
    (iter : core.ops.range.Range U8) (src dst size : Usize) (blocks : Nat)
    (hshape : r1_wire.row_shape row = .ok (some (tag,size)))
    (hrow : 14 ≤ row.val) (hsize : size.val = 32*blocks)
    (he : encoded.val.length = 7015) (ho : out.val.length = 13831)
    (hs : src.val+5+16*blocks ≤ 7015) (hd : dst.val+5+32*blocks ≤ 13831) :
    ∃ v src2 dst2,
      semanticStep encoded out row iter src dst = .ok (.cont (iter,v,src2,dst2)) ∧
      src2.val = src.val+5+16*blocks ∧ dst2.val = dst.val+5+32*blocks ∧
      v.val.length = out.val.length ∧
      modelBytes v = ((modelBytes out).setSlice! dst.val
        (modelBytes (byteSlice encoded src.val 5))).setSlice! (dst.val+5)
          (expand blocks (modelBytes (byteSlice encoded (src.val+5) (16*blocks)))) := by
  let src1 := Usize.wrapping_add src 5#usize
  let dst1 := Usize.wrapping_add dst 5#usize
  have hs1 : src1.val = src.val+5 := usize_wrapping_add_val_small _ _ (by simp; omega)
  have hd1 : dst1.val = dst.val+5 := usize_wrapping_add_val_small _ _ (by simp; omega)
  obtain ⟨out1,hcopy,hcopyv⟩ := copyRange_result encoded out src src1 dst dst1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hlen : out1.val.length = out.val.length := by simp [hcopyv]
  obtain ⟨stored,hdiv,hdivv⟩ := result_of_spec _ _
    (Usize.div_spec size (y := 2#usize) (by decide))
  have hst : stored.val = 16*blocks := by
    change stored.val = size.val / 2 at hdivv
    rw [hsize] at hdivv
    omega
  let src2 := Usize.wrapping_add src1 stored
  let dst2 := Usize.wrapping_add dst1 size
  have hs2 : src2.val = src.val+5+16*blocks := by
    dsimp [src2]
    rw [usize_wrapping_add_val_small _ _ (by rw [hs1,hst]; omega),hs1,hst]
  have hd2 : dst2.val = dst.val+5+32*blocks := by
    dsimp [dst2]
    rw [usize_wrapping_add_val_small _ _ (by rw [hd1,hsize]; omega),hd1,hsize]
  obtain ⟨v,hv,hvm⟩ := expandRange_result encoded out1 src1 src2 dst1 dst2 blocks
    (by omega) (by omega) (by omega) (by omega)
  have hcl : compact.compact_row row = .ok true := by
    simp [compact.compact_row,UScalar.le_equiv,hrow]
  refine ⟨v,src2,dst2,?_,hs2,hd2,?_,?_⟩
  · simp [semanticStep,hshape,hcl,hcopy,hdiv,hv,src1,dst1,src2,dst2,
      core.result.Result.Insts.CoreOpsTry.branch]
  · have hh := congrArg List.length hvm
    simpa [modelBytes,hlen] using hh
  · rw [hvm]
    have hm : modelBytes out1 = (modelBytes out).setSlice! dst.val
        (modelBytes (byteSlice encoded src.val 5)) := by
      simp only [modelBytes,hcopyv,List.map_setSlice!]
      rw [show src1.val-src.val = 5 by omega]
    rw [hm,hs1,hd1]

/-- Source helper for an uncompressed row, including zero-length rows. -/
theorem semanticStep_plain (encoded out : Slice U8) (row tag : U8)
    (iter : core.ops.range.Range U8) (src dst size : Usize)
    (hshape : r1_wire.row_shape row = .ok (some (tag,size)))
    (hrow : row.val < 14)
    (he : encoded.val.length = 7015) (ho : out.val.length = 13831)
    (hs : src.val+5+size.val ≤ 7015) (hd : dst.val+5+size.val ≤ 13831) :
    ∃ v src2 dst2,
      semanticStep encoded out row iter src dst = .ok (.cont (iter,v,src2,dst2)) ∧
      src2.val = src.val+5+size.val ∧ dst2.val = dst.val+5+size.val ∧
      v.val.length = out.val.length ∧
      v.val = (out.val.setSlice! dst.val (byteSlice encoded src.val 5).val).setSlice!
        (dst.val+5) (byteSlice encoded (src.val+5) size.val).val := by
  let src1 := Usize.wrapping_add src 5#usize
  let dst1 := Usize.wrapping_add dst 5#usize
  have hs1 : src1.val = src.val+5 := usize_wrapping_add_val_small _ _ (by simp; omega)
  have hd1 : dst1.val = dst.val+5 := usize_wrapping_add_val_small _ _ (by simp; omega)
  obtain ⟨out1,hcopy,hcopyv⟩ := copyRange_result encoded out src src1 dst dst1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hlen : out1.val.length = out.val.length := by simp [hcopyv]
  let src2 := Usize.wrapping_add src1 size
  let dst2 := Usize.wrapping_add dst1 size
  have hs2 : src2.val = src.val+5+size.val := by
    dsimp [src2]
    rw [usize_wrapping_add_val_small _ _ (by rw [hs1]; omega),hs1]
  have hd2 : dst2.val = dst.val+5+size.val := by
    dsimp [dst2]
    rw [usize_wrapping_add_val_small _ _ (by rw [hd1]; omega),hd1]
  obtain ⟨v,hv,hvv⟩ := copyRange_result encoded out1 src1 src2 dst1 dst2
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcl : compact.compact_row row = .ok false := by
    simp [compact.compact_row,UScalar.le_equiv,show ¬14 ≤ row.val by omega]
  refine ⟨v,src2,dst2,?_,hs2,hd2,?_,?_⟩
  · simp [semanticStep,hshape,hcl,hcopy,hv,src1,dst1,src2,dst2]
  · simp [hvv,hlen]
  · simp only [hvv,hcopyv,hs1,hd1,hs2,
      show src.val+5+size.val-(src.val+5)=size.val by omega,
      show src.val+5-src.val=5 by omega]

#print axioms semanticStep_compact
#print axioms semanticStep_plain
end AspisRefine.Parser
