import AspisParserPrepareStages
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
noncomputable section

/-- Successful allocation has the requested length, even though reservation
itself is opaque. No allocation-success contract is assumed. -/
theorem filled_scratch_length (scratch : alloc.vec.Vec U8) :
    aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8 =
      .ok (.Ok scratch) → scratch.val.length=14759 := by
  intro ha
  unfold aspis_core.r0.heap.filled at ha
  rw [bind_eq_ok_iff] at ha
  obtain ⟨⟨r,out⟩,hr,ha⟩ := ha
  cases r with
  | Err e =>
      simp [core.result.Result.map_err,
        aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError,
        aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at ha
  | Ok u =>
      obtain ⟨v,hv,hval⟩ := result_of_spec _ _
        (alloc.vec.Vec.resize_spec core.marker.CopyU8.cloneInst out 14759#usize 0#u8 rfl)
      simp [core.result.Result.map_err,
        aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError,
        core.result.Result.Insts.CoreOpsTry.branch,hv] at ha
      subst scratch
      rw [hval,List.resize_length]
      rfl

/-- The buffered parser cut with the scratch fixed to the vector actually
returned by allocation. It contains only emitted stage equations. -/
def packedAllocatedParsePath (proof : Slice U8) (scratch : alloc.vec.Vec U8)
    (source : verifier.View × r1_wire.Prefix) : Prop :=
  verifier.candidate.one_tx.parse_packed_shape proof=.ok (.Ok ()) ∧
  verifier.candidate.canonical_scan proof=.ok (.Ok ()) ∧
  ∃ semanticOut y1Out back encoded compactY1 semantic y1 semanticFinal y1Final,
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

theorem allocated_cut_buffered (proof : Slice U8) (scratch : alloc.vec.Vec U8)
    (source : verifier.View × r1_wire.Prefix) :
    packedAllocatedParsePath proof scratch source → packedBufferedParsePath proof source := by
  rintro ⟨hh,hs,h⟩
  exact ⟨hh,hs,scratch,h⟩

/-- Every actual scratch of the allocated length realizes the model parser
cut. No contents invariant on the initial scratch is needed. -/
theorem allocated_cut_parse_iff
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (proof : Slice U8) (scratch : alloc.vec.Vec U8) (hl : scratch.val.length=14759)
    (p : Parsed) :
    (∃ source, packedAllocatedParsePath proof scratch source ∧
      abstractPackedParsed proof source=p) ↔
      AspisOneTx.parseSummed (modelBytes proof)=some p := by
  constructor
  · rintro ⟨source,hcut,ha⟩
    exact (packed_buffered_parse_iff Contract_sliceArrayNe proof p).mp
      ⟨source,allocated_cut_buffered proof scratch source hcut,ha⟩
  · intro hm
    rw [parseSummed_source_checks_codec_closed Contract_sliceArrayNe] at hm
    obtain ⟨hh,hs,hr,hwire⟩ := hm
    have hp := packed_header_length Contract_sliceArrayNe proof hh
    obtain ⟨so,yo,back,hsp,hso,hyo,hsv,hyv,hjoin⟩ := packed_buffer_join scratch hl
    obtain ⟨hread,hyread⟩ := packed_reads proof (by omega)
    obtain ⟨semantic,hexp,hsl,hroot,hrows⟩ :=
      packed_expand_prefix_semanticRows proof so (by omega) hso
    obtain ⟨y1,hyexp,hym⟩ := expand_values_result (byteSlice proof 7031 464) yo 29
      (byteSlice_length _ _ _ (by omega)) hyo
    obtain ⟨view,hview,hsem,hy1⟩ := wide_view_result proof semantic y1 hp
      ((canonical_scan_iff codecFact_M31_accepts codecFact_QM31_accepts_prefix
        codecFact_WideExact_accepts_exact proof hp).mp hs)
    obtain ⟨parsed,hparse,hrecords⟩ := (hrows p.semantic).mpr hr
    obtain ⟨hsl',hyl⟩ := packed_expansion_output_lengths proof
      (byteSlice proof 16 7015) (byteSlice proof 7031 464) so yo semantic y1
      hp hread hyread hso hyo hexp hyexp
    refine ⟨(view,parsed),⟨hh,hs,so,yo,back,byteSlice proof 16 7015,
      byteSlice proof 7031 464,semantic,y1,semantic,y1,hl,hsp,hread,hyread,
      hexp,hyexp,hjoin semantic y1 hsl hyl,hview,?_⟩,?_⟩
    · simpa only [hsem] using hparse
    · cases p
      simp only [abstractPackedParsed,Parsed.mk.injEq] at *
      exact ⟨hwire.symm,hrecords⟩

/-- Exact continuation result, including both error layers and output g.
The cut's vector is the one passed to the executable buffer stage. -/
theorem allocated_buffer_run (proof : Slice U8) (scratch : alloc.vec.Vec U8)
    (source : verifier.View × r1_wire.Prefix)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (next : verifier.View → Result (core.result.Result verifier.Prepared verifier.Error ×
      Array aspis_core.field.wide_exact.WideExact 29#usize)) :
    packedAllocatedParsePath proof scratch source →
      preparePackedBufferRun proof g scratch next=next source.1 := by
  rintro ⟨hh,hs,so,yo,back,encoded,compactY1,semantic,y1,sf,yf,
    hl,hsp,hread,hyread,hexp,hyexp,hi,hview,hparse⟩
  unfold packedSemanticRead at hread
  rw [offset_y1] at hread
  simp only [bind_ok,uncurry] at hread
  unfold packedY1Read at hyread
  rw [offset_y1,offset_inactive] at hyread
  simp only [bind_ok,uncurry] at hyread
  unfold preparePackedBufferRun
  simp only [lift,bind_ok,uncurry]
  simp only [alloc.vec.Vec.deref_mut] at hsp hi ⊢
  try dsimp only
  rw [hsp]
  simp only [bind_ok,uncurry]
  try dsimp only
  rw [offset_y1]
  simp only [bind_ok,uncurry]
  rw [hread]
  simp only [bind_ok]
  rw [hexp]
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  try dsimp only
  rw [offset_inactive]
  simp only [bind_ok,uncurry]
  rw [hyread]
  simp only [bind_ok]
  rw [hyexp]
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  try dsimp only
  rw [hi.1]
  simp only [bind_ok,uncurry]
  rw [hi.2]
  simp only [bind_ok,uncurry]
  rw [hview]
  simp only [bind_ok]

#print axioms filled_scratch_length
#print axioms allocated_cut_buffered
#print axioms allocated_cut_parse_iff
#print axioms allocated_buffer_run
end
end AspisRefine.Parser
