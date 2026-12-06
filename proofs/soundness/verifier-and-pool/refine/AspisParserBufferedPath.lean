import AspisParserBufferJoin
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
noncomputable section

/-- Successful parsing cut at the scratch-buffer interface of prepare_packed,
including its actual split callback, deref_mut callback and Vec.index reads.
Allocation is an external resource operation before this cut; public transcript
and cryptographic verification follow Prefix.parse after this cut. -/
def packedBufferedParsePath (proof : Slice U8) (source : verifier.View × r1_wire.Prefix) : Prop :=
  verifier.candidate.one_tx.parse_packed_shape proof=.ok (.Ok ()) ∧
  verifier.candidate.canonical_scan proof=.ok (.Ok ()) ∧
  ∃ scratch : alloc.vec.Vec U8, ∃ semanticOut y1Out back encoded compactY1 semantic y1 semanticFinal y1Final,
    scratch.val.length=14759 ∧
    core.slice.Slice.split_at_mut (alloc.vec.Vec.deref_mut scratch).1 13831#usize=
      .ok ((semanticOut,y1Out),back) ∧
    packedSemanticRead proof=.ok encoded ∧ packedY1Read proof=.ok compactY1 ∧
    compact.expand_semantic encoded semanticOut=.ok (.Ok (),semantic) ∧
    compact.expand_values compactY1 y1Out=.ok (.Ok (),y1) ∧
    (let joined := (alloc.vec.Vec.deref_mut scratch).2 (back (semantic,y1));
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        joined {«end» := 13831#usize}=.ok semanticFinal ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        joined {start := 13831#usize}=.ok y1Final) ∧
    verifier.candidate.wide_view proof semanticFinal y1Final=.ok (.Ok source.1) ∧
    r1_wire.Prefix.parse source.1.semantic=.ok (.Ok source.2)

/-- Output widths follow from the actual calls, not from a caller invariant. -/
theorem packed_expansion_output_lengths
    (proof encoded compactY1 semanticOut y1Out semantic y1 : Slice U8)
    (hp : proof.val.length=55815)
    (hread : packedSemanticRead proof=.ok encoded)
    (hyread : packedY1Read proof=.ok compactY1)
    (hso : semanticOut.val.length=13831) (hyo : y1Out.val.length=928)
    (hexp : compact.expand_semantic encoded semanticOut=.ok (.Ok (),semantic))
    (hyexp : compact.expand_values compactY1 y1Out=.ok (.Ok (),y1)) :
    semantic.val.length=13831 ∧ y1.val.length=928 := by
  obtain ⟨he,hy⟩ := packed_reads proof (by omega)
  rw [he] at hread
  rw [hy] at hyread
  have hencoded : byteSlice proof 16 7015=encoded := by simpa using hread
  have hyencoded : byteSlice proof 7031 464=compactY1 := by simpa using hyread
  subst encoded
  subst compactY1
  obtain ⟨v,hv,hvl,hroot⟩ := expand_semantic_result (byteSlice proof 16 7015) semanticOut
    (byteSlice_length _ _ _ (by omega)) hso
  rw [hexp] at hv
  have hv' : semantic=v := by simpa using hv
  obtain ⟨w,hw,hwm⟩ := expand_values_result (byteSlice proof 7031 464) y1Out 29
    (byteSlice_length _ _ _ (by omega)) hyo
  rw [hyexp] at hw
  have hw' : y1=w := by simpa using hw
  refine ⟨by rw [hv']; exact hvl,?_⟩
  have hlen := model_expand_length (modelBytes (byteSlice proof 7031 464)) 29 (by
    simp only [modelBytes,List.length_map]
    rw [byteSlice_length _ _ _ (by omega)])
  have h := congrArg List.length hwm
  simp only [modelBytes,List.length_map] at h hlen
  rw [hlen] at h
  rw [hw']
  exact h

/-- The detailed buffered cut and the stage relation have exactly the same
successful source data; buffer plumbing imposes no byte-dependent condition. -/
theorem packed_buffered_path_iff
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix) :
    packedBufferedParsePath proof source ↔ packedParsePath proof source := by
  constructor
  · rintro ⟨hh,hs,scratch,semanticOut,y1Out,back,encoded,compactY1,semantic,y1,
      semanticFinal,y1Final,hl,hsp,hread,hyread,hexp,hyexp,hindex,hview,hparse⟩
    have hp := packed_header_length Contract_sliceArrayNe proof hh
    obtain ⟨so,yo,b,hsp',hso,hyo,hsv,hyv,hjoin⟩ := packed_buffer_join scratch hl
    rw [hsp] at hsp'
    have heq : ((semanticOut,y1Out),back)=((so,yo),b) := by simpa using hsp'
    obtain ⟨hpairs,hb⟩ := Prod.mk.inj heq
    obtain ⟨hsem,hyi⟩ := Prod.mk.inj hpairs
    subst so
    subst yo
    subst b
    obtain ⟨hsl,hyl⟩ := packed_expansion_output_lengths proof encoded compactY1 semanticOut
      y1Out semantic y1 hp hread hyread hso hyo hexp hyexp
    obtain ⟨hi,hy⟩ := hjoin semantic y1 hsl hyl
    dsimp only at hindex
    have his : semantic=semanticFinal := by rw [hi] at hindex; simpa using hindex.1
    have hys : y1=y1Final := by rw [hy] at hindex; simpa using hindex.2
    subst semanticFinal
    subst y1Final
    exact ⟨hh,hs,encoded,compactY1,semanticOut,y1Out,semantic,y1,
      hread,hyread,hso,hyo,hexp,hyexp,hview,hparse⟩
  · rintro ⟨hh,hs,encoded,compactY1,semanticOut,y1Out,semantic,y1,
      hread,hyread,hso,hyo,hexp,hyexp,hview,hparse⟩
    have hp := packed_header_length Contract_sliceArrayNe proof hh
    have hb : (semanticOut.val++y1Out.val).length≤Usize.max := by
      have hmax := proof.property
      rw [hp] at hmax
      simp only [List.length_append,hso,hyo]
      omega
    let scratch : alloc.vec.Vec U8 := alloc.vec.Vec.from (semanticOut.val++y1Out.val) hb
    have hl : scratch.val.length=14759 := by simp [scratch,hso,hyo]
    have hscratch : scratch.val=semanticOut.val++y1Out.val := by simp [scratch]
    obtain ⟨so,yo,back,hsp,hsol,hyol,hsv,hyv,hjoin⟩ := packed_buffer_join scratch hl
    have hsoe : so=semanticOut := by
      apply Slice.ext
      rw [hsv,hscratch]
      have ht : (semanticOut.val++y1Out.val).take semanticOut.val.length=semanticOut.val := List.take_left
      simpa only [hso] using ht
    have hyoe : yo=y1Out := by
      apply Slice.ext
      rw [hyv,hscratch]
      simpa only [← hso] using (List.drop_left (l₁ := semanticOut.val) (l₂ := y1Out.val))
    subst so
    subst yo
    obtain ⟨hsl,hyl⟩ := packed_expansion_output_lengths proof encoded compactY1 semanticOut
      y1Out semantic y1 hp hread hyread hso hyo hexp hyexp
    exact ⟨hh,hs,scratch,semanticOut,y1Out,back,encoded,compactY1,semantic,y1,semantic,y1,
      hl,hsp,hread,hyread,hexp,hyexp,hjoin semantic y1 hsl hyl,hview,hparse⟩

/-- All-input packed parser equivalence, including the concrete buffer
split/rejoin path, with only the named external equality contract. -/
theorem packed_buffered_parse_iff
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (proof : Slice U8) (p : Parsed) :
    (∃ source, packedBufferedParsePath proof source ∧ abstractPackedParsed proof source=p) ↔
      AspisOneTx.parseSummed (modelBytes proof)=some p := by
  simp_rw [packed_buffered_path_iff Contract_sliceArrayNe]
  exact packed_parse_path_iff Contract_sliceArrayNe proof p

#print axioms packed_expansion_output_lengths
#print axioms packed_buffered_path_iff
#print axioms packed_buffered_parse_iff
end
end AspisRefine.Parser
