import AspisParserSemanticCollection
import AspisParserPrefixChecks
import AspisParserExpandedValidation
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
attribute [local instance] Classical.propDecidable
noncomputable section

theorem u8_successor_val (row : U8) (h : row.val<27) :
    (U8.wrapping_add row 1#u8).val=row.val+1 := by
  rw [U8.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  have hh : 27 < UScalar.size UScalarTy.U8 := UScalar.hSize 27#u8
  change row.val+1 < _
  omega

theorem compact_header_length (encoded : Slice U8) (row : Nat)
    (he : encoded.val.length=7015) (hr : row<27) :
    (((modelBytes encoded).drop (semanticSrc row)).take 5).length=5 := by
  obtain ⟨hs,hd,hse,hde,h32⟩ := semantic_offsets_step row hr
  simp only [List.length_take,List.length_drop,modelBytes,List.length_map,he]
  omega

/-- Direct use of the emitted below-fourteen path: no field validator is
called and no payload canonicality condition is imposed. -/
theorem parse_record_plain_header (row : U8) (frame : Slice U8)
    (hr : row.val<14) (hl : frame.val.length=5+(rowShape row.val).2) :
    r1_wire.parse_record row frame=.ok (.Ok (byteSlice frame 5 (rowShape row.val).2)) ↔
      (modelBytes frame).take 5=
        (⟨(rowShape row.val).1%256,Nat.mod_lt _ (by decide)⟩ :: le32 (rowShape row.val).2) := by
  have h := parse_record_accepts row frame (by omega) hl
  rw [parse_record_below14 row frame hr] at h ⊢
  simpa only [show ¬14≤row.val by omega,false_implies,and_true] using h

/-- The compact row's logical payload is exactly what the emitted validator
receives; its validation condition is canonicality on the stored limbs. -/
theorem expanded_frame_check (encoded : Slice U8) (row : U8) (frame : Slice U8)
    (he : encoded.val.length=7015) (hr : row.val<27)
    (hf : modelBytes frame=compactRowFrame encoded row.val) :
    ((modelBytes frame).take 5 =
      (⟨(rowShape row.val).1%256,Nat.mod_lt _ (by decide)⟩ :: le32 (rowShape row.val).2) ∧
      (14≤row.val → r1_wire.validate_record_fields row
        (byteSlice frame 5 (rowShape row.val).2)=.ok (.Ok ()))) ↔
      compactRowCheck encoded row.val := by
  have hh := compact_header_length encoded row.val he hr
  have hhead : (modelBytes frame).take 5=
      ((modelBytes encoded).drop (semanticSrc row.val)).take 5 := by
    rw [hf,compactRowFrame,List.take_append_of_le_length (by omega)]
    simp only [List.take_take,Nat.min_self]
  rw [hhead]
  unfold compactRowCheck
  by_cases hc : 14≤row.val
  · have hm : (rowShape row.val).2=32*((rowShape row.val).2/32) := by
      unfold rowShape
      split_ifs <;> norm_num
    have hs : rowStored row.val=16*((rowShape row.val).2/32) := by
      simp only [rowStored,if_pos hc]
      rw [hm]
      omega
    obtain ⟨hss,hds,hse,hde,h32⟩ := semantic_offsets_step row.val hr
    let payload := byteSlice encoded (semanticSrc row.val+5) (rowStored row.val)
    have hp : payload.val.length=16*((rowShape row.val).2/32) := by
      dsimp [payload]
      rw [byteSlice_length _ _ _ (by omega),hs]
    have hpm : modelBytes payload=compactRowPayload encoded row.val := by
      simp only [payload,modelBytes_byteSlice,compactRowPayload]
    have hpl : (expand ((rowShape row.val).2/32) (compactRowPayload encoded row.val)).length=
        (rowShape row.val).2 := by
      rw [← hpm,model_expand_length _ _ (by simp only [modelBytes,List.length_map,hp]; omega),← hm]
    have hout : modelBytes (byteSlice frame 5 (rowShape row.val).2)=
        expand ((rowShape row.val).2/32) (modelBytes payload) := by
      rw [modelBytes_byteSlice,hf]
      simp only [slice,compactRowFrame,if_pos hc,List.drop_append,hh,
        List.drop_eq_nil_of_le (by omega :
          (((modelBytes encoded).drop (semanticSrc row.val)).take 5).length≤5),
        Nat.sub_self,List.drop_zero,List.nil_append,← hpm]
      rw [← hpm] at hpl
      simpa only [hpl] using (List.take_length (l := expand ((rowShape row.val).2/32) (modelBytes payload)))
    have hol : (byteSlice frame 5 (rowShape row.val).2).val.length=
        32*((rowShape row.val).2/32) := by
      have hl := congrArg List.length hout
      have hml : (modelBytes (byteSlice frame 5 (rowShape row.val).2)).length=
          (byteSlice frame 5 (rowShape row.val).2).val.length := List.length_map _
      rw [hml] at hl
      rw [← hpm] at hpl
      rw [hpl] at hl
      omega
    obtain ⟨v,hv,hvm,hvalid⟩ := expand_values_validate_iff payload
      (byteSlice frame 5 (rowShape row.val).2) ((rowShape row.val).2/32) hp hol row
    have hveq : v=byteSlice frame 5 (rowShape row.val).2 := by
      apply Slice.ext
      apply (map_modelByte_eq _ _).mp
      exact hvm.trans hout.symm
    subst v
    rw [hvalid,hpm]
  · obtain ⟨hss,hds,hse,hde,h32⟩ := semantic_offsets_step row.val hr
    have hp : (compactRowPayload encoded row.val).length=(rowShape row.val).2 := by
      have hstored : rowStored row.val=(rowShape row.val).2 := by simp [rowStored,hc]
      simp only [compactRowPayload,slice,List.length_take,List.length_drop,
        modelBytes,List.length_map,he]
      rw [hstored] at hss
      omega
    have hlen : frame.val.length=5+(rowShape row.val).2 := by
      have h := congrArg List.length hf
      simp only [modelBytes,List.length_map,compactRowFrame,if_neg hc,List.length_append] at h
      change frame.val.length=5+(rowShape row.val).2
      have hh' : (List.take 5 (List.drop (semanticSrc row.val) (modelBytes encoded))).length=5 := hh
      simp only [modelBytes] at hh' hp
      rw [hh',hp] at h
      exact h
    have hparse := parse_record_accepts row frame hr hlen
    have hplain := parse_record_plain_header row frame (by omega) hlen
    rw [hhead] at hparse hplain
    exact (hparse.symm.trans hplain).trans (by simp only [hc,false_implies,and_true])

/-- Source checks and source frame values joined to model checks/frames. -/
theorem wire_compact_collection (encoded bytes : Slice U8) (fuel : Nat) (row : U8)
    (he : encoded.val.length=7015) (hr : row.val+fuel=27)
    (hf : ∀ n<27, modelBytes (byteSlice bytes (semanticDst n) (5+(rowShape n).2))=
      compactRowFrame encoded n) :
    (wireChecks bytes fuel row ↔ compactChecks encoded fuel row.val) ∧
    (wireFrames bytes fuel row).map modelBytes=compactFrames encoded fuel row.val := by
  induction fuel generalizing row with
  | zero => simp [wireChecks,compactChecks,wireFrames,compactFrames]
  | succ fuel ih =>
    have hrow : row.val<27 := by omega
    have hs := u8_successor_val row hrow
    obtain ⟨hc,hfs⟩ := ih (U8.wrapping_add row 1#u8) (by rw [hs]; omega)
    rw [hs] at hc hfs
    have hcheck := expanded_frame_check encoded row (wireFrame bytes row) he hrow (hf _ hrow)
    constructor
    · simpa only [wireChecks,wireRowCheck,compactChecks,hs] using and_congr hcheck hc
    · simp only [wireFrames,compactFrames,List.map_cons,hfs,wireFrame,hf _ hrow]

#print axioms u8_successor_val
#print axioms compact_header_length
#print axioms parse_record_plain_header
#print axioms expanded_frame_check
#print axioms wire_compact_collection
end
end AspisRefine.Parser
