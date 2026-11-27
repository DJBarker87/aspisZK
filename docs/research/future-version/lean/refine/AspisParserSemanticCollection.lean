import AspisParserSemanticFrames
import AspisParserModelRows
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
noncomputable section

/-- All produced record intervals, together with preservation of the prefix
before the current row. No framing or canonicality condition is assumed. -/
theorem expand_semantic_loop_frames (iter : core.ops.range.Range U8)
    (encoded out : Slice U8) (src dst : Usize)
    (hend : iter.end=27#u8) (hr : iter.start.val≤27)
    (he : encoded.val.length=7015) (ho : out.val.length=13831)
    (hs : src.val=semanticSrc iter.start.val) (hd : dst.val=semanticDst iter.start.val) :
    ∃ v, compact.expand_semantic_loop iter encoded out src dst=.ok (.Ok (),v) ∧
      v.val.length=13831 ∧ (modelBytes v).take dst.val=(modelBytes out).take dst.val ∧
      ∀ n, iter.start.val≤n → n<27 →
        modelBytes (byteSlice v (semanticDst n) (5+(rowShape n).2))=compactRowFrame encoded n := by
  by_cases hlt : iter.start.val<27
  · obtain ⟨r',hn,hrs,hre⟩ := range_u8_some iter (by simpa [hend] using hlt)
    obtain ⟨hss,hds,hse,hde,h32⟩ := semantic_offsets_step iter.start.val hlt
    obtain ⟨out1,s,d,hstep,hsv,hdv,hl,hprefix⟩ := semanticStep_row_frame_prefix
      encoded out iter.start r' src dst hlt he ho (by omega) (by omega)
    have hs' : s.val=semanticSrc r'.start.val := by rw [hrs,hss]; omega
    have hd' : d.val=semanticDst r'.start.val := by rw [hrs,hds]; omega
    obtain ⟨v,hv,hvl,hvp,hframes⟩ := expand_semantic_loop_frames r' encoded out1 s d
      (hre.trans hend) (by omega) he hl hs' hd'
    have hframe : modelBytes (byteSlice encoded src.val 5) ++
        expandedRowPayload encoded iter.start.val src.val=compactRowFrame encoded iter.start.val := by
      simp only [expandedRowPayload,modelBytes_byteSlice,hs,compactRowFrame,compactRowPayload,slice]
    have hcPrefix : (modelBytes v).take d.val=(modelBytes out).take dst.val ++
        compactRowFrame encoded iter.start.val := by
      rw [hvp,hprefix,List.append_assoc,hframe]
    have hi : dst.val≤(modelBytes out).length := by simp only [modelBytes,List.length_map,ho]; omega
    have hp : (modelBytes v).take dst.val=(modelBytes out).take dst.val := by
      have h := congrArg (List.take dst.val) hcPrefix
      rw [List.take_take,Nat.min_eq_left (show dst.val≤d.val by omega)] at h
      rw [List.take_append_of_le_length (by simp only [List.length_take]; omega)] at h
      simpa only [List.take_take,Nat.min_self] using h
    have hslice : slice (modelBytes v) dst.val (5+(rowShape iter.start.val).2)=
        compactRowFrame encoded iter.start.val := by
      have h := congrArg (List.drop dst.val) hcPrefix
      simp only [List.drop_take,List.drop_append,List.length_take,Nat.min_eq_left hi,
        Nat.sub_self,List.take_zero,List.drop_zero,List.nil_append,hdv,
        Nat.add_sub_cancel_left] at h
      have ha : dst.val+5+(rowShape iter.start.val).2-dst.val=5+(rowShape iter.start.val).2 := by omega
      simpa only [ha,slice] using h
    refine ⟨v,?_,hvl,hp,?_⟩
    · unfold compact.expand_semantic_loop
      rw [loop.eq_1]
      dsimp only
      rw [expand_semantic_body_factor,hn]
      simpa [hstep,compact.expand_semantic_loop] using hv
    · intro n hn hlt'
      by_cases hnEq : n=iter.start.val
      · subst n
        rw [modelBytes_byteSlice,← hd]
        exact hslice
      · exact hframes n (by rw [hrs]; omega) hlt'
  · have hr27 : iter.start.val=27 := by omega
    have hsrc : src.val=encoded.val.length := by simp [hs,hr27,semanticSrc,he]
    have hdst : dst.val=out.val.length := by simp [hd,hr27,semanticDst,ho]
    refine ⟨out,?_,ho,rfl,?_⟩
    · unfold compact.expand_semantic_loop
      rw [loop.eq_1]
      dsimp only
      rw [expand_semantic_body_factor,range_u8_none iter (by simp [hend,hr27])]
      simp [hsrc,hdst]
    · intro n hn hlt'
      omega
termination_by 27-iter.start.val
decreasing_by omega

/-- The complete emitted expansion collects every model logical frame,
without imposing the model parser's later acceptance checks. -/
theorem expand_semantic_frames (encoded out : Slice U8)
    (he : encoded.val.length=7015) (ho : out.val.length=13831) :
    ∃ v, compact.expand_semantic encoded out=.ok (.Ok (),v) ∧ v.val.length=13831 ∧
      (modelBytes v).take 32=(modelBytes encoded).take 32 ∧
      ∀ n<27, modelBytes (byteSlice v (semanticDst n) (5+(rowShape n).2))=
        compactRowFrame encoded n := by
  obtain ⟨out1,hroot,hrootv⟩ := expand_semantic_root encoded out he ho
  have hl : out1.val.length=13831 := by simp [hrootv,he,ho]
  obtain ⟨v,hv,hvl,hvp,hframes⟩ := expand_semantic_loop_frames
    {start := 0#u8,«end» := compact.SEMANTIC_ROWS} encoded out1 32#usize 32#usize
    (by simp [compact.SEMANTIC_ROWS]) (by decide) he hl (by rfl) (by rfl)
  refine ⟨v,hroot.trans hv,hvl,?_,?_⟩
  · change (modelBytes v).take 32=(modelBytes out1).take 32 at hvp
    rw [hvp]
    simp [modelBytes,hrootv,he,List.map_append,List.map_take,List.map_drop,List.take_append]
  · intro n hn
    exact hframes n (by simp) hn

#print axioms expand_semantic_loop_frames
#print axioms expand_semantic_frames
end
end AspisRefine.Parser
