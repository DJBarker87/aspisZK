import AspisParserSemanticLoop
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
attribute [local instance] Classical.propDecidable
noncomputable section

/-- Symbolic length of expansion: no field values or concrete cells reduce. -/
theorem model_expand_length (b : AspisV8R19.DuplexFrames.Bytes) (blocks : Nat)
    (h : 16*blocks≤b.length) : (expand blocks b).length=32*blocks := by
  induction blocks with
  | zero => simp [expand]
  | succ blocks ih =>
    have hs : (slice b (16*blocks) 16).length=16 := by
      simp only [slice,List.length_take,List.length_drop]
      omega
    simp only [expand,List.range_succ,List.map_append,List.map_singleton,
      List.flatten_append,List.flatten_singleton,List.length_append,List.length_replicate]
    change (expand blocks b).length + ((slice b (16*blocks) 16).length+16)=32*(blocks+1)
    rw [ih (by omega),hs]
    omega

theorem expandedRowPayload_length (encoded : Slice U8) (row src : Nat)
    (h : src+5+rowStored row≤encoded.val.length) :
    (expandedRowPayload encoded row src).length=(rowShape row).2 := by
  have hb : (byteSlice encoded (src+5) (rowStored row)).val.length=rowStored row :=
    byteSlice_length _ _ _ (by omega)
  by_cases hc : 14≤row
  · have hm : (rowShape row).2=32*((rowShape row).2/32) := by
      unfold rowShape
      split_ifs <;> norm_num
    have hs : rowStored row=16*((rowShape row).2/32) := by
      simp only [rowStored,if_pos hc]
      rw [hm]
      omega
    simp only [expandedRowPayload,if_pos hc]
    rw [model_expand_length _ _ (by simp only [modelBytes,List.length_map]; rw [hb]; omega)]
    exact hm.symm
  · simp only [expandedRowPayload,if_neg hc,modelBytes,List.length_map,hb]
    simp only [rowStored,if_neg hc]

/-- A bounded write completely determines the prefix through its endpoint. -/
theorem take_setSlice_end {α : Type} (b p : List α) (i : Nat)
    (h : i+p.length≤b.length) :
    (b.setSlice! i p).take (i+p.length)=b.take i++p := by
  have hi : i≤b.length := by omega
  have hp : p.length≤b.length-i := by omega
  simp only [List.setSlice!,Nat.min_eq_left hp,List.take_length]
  have hl : (b.take i++p).length=i+p.length := by simp; omega
  rw [← hl,List.take_left]

/-- The header and payload writes have disjoint adjacent intervals. -/
theorem take_two_writes_end {α : Type} (b header payload : List α) (i : Nat)
    (h : i+header.length+payload.length≤b.length) :
    ((b.setSlice! i header).setSlice! (i+header.length) payload).take
      (i+header.length+payload.length)=b.take i++header++payload := by
  rw [take_setSlice_end _ _ _ (by simp; omega),take_setSlice_end _ _ _ (by omega)]

/-- One emitted row determines the full output prefix through its logical end. -/
theorem semanticStep_row_frame_prefix (encoded out : Slice U8) (row : U8)
    (iter : core.ops.range.Range U8) (src dst : Usize)
    (hrow : row.val<27) (he : encoded.val.length=7015) (ho : out.val.length=13831)
    (hs : src.val+5+rowStored row.val≤7015)
    (hd : dst.val+5+(rowShape row.val).2≤13831) :
    ∃ v s d, semanticStep encoded out row iter src dst=.ok (.cont (iter,v,s,d)) ∧
      s.val=src.val+5+rowStored row.val ∧ d.val=dst.val+5+(rowShape row.val).2 ∧
      v.val.length=13831 ∧
      (modelBytes v).take d.val=(modelBytes out).take dst.val ++
        modelBytes (byteSlice encoded src.val 5) ++ expandedRowPayload encoded row.val src.val := by
  obtain ⟨v,s,d,hv,hsv,hdv,hl,hvm,hpre⟩ := semanticStep_row_invariant
    encoded out row iter src dst hrow he ho hs hd
  have hh : (modelBytes (byteSlice encoded src.val 5)).length=5 := by
    simp only [modelBytes,List.length_map]
    exact byteSlice_length _ _ _ (by omega)
  have hp := expandedRowPayload_length encoded row.val src.val (by omega)
  refine ⟨v,s,d,hv,hsv,hdv,by omega,?_⟩
  rw [hvm,hdv]
  have ht := take_two_writes_end (modelBytes out)
    (modelBytes (byteSlice encoded src.val 5)) (expandedRowPayload encoded row.val src.val)
    dst.val (by rw [hh,hp]; simp only [modelBytes,List.length_map,ho]; omega)
  simpa only [hh,hp] using ht

#print axioms model_expand_length
#print axioms expandedRowPayload_length
#print axioms take_setSlice_end
#print axioms take_two_writes_end
#print axioms semanticStep_row_frame_prefix
end
end AspisRefine.Parser
