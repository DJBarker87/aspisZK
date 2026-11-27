import AspisParserAllocatedCut
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
noncomputable section

/-- Literal continuation after the allocated parser cut. -/
def preparePackedAfterPrefix {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (source : verifier.View × r1_wire.Prefix) : Result (core.result.Result verifier.Prepared verifier.Error ×
      Array aspis_core.field.wide_exact.WideExact 29#usize) := do
  let r5 ←
    semanticAfterPrefix inst «public» hash source.2
  let r6 ←
    core.result.Result.map_err
      (aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError
      inst) r5 ()
  let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
  match cf4 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note hook
      aspis_r1_cost_probe.verifier.Phase.Semantic
    aspis_r1_cost_probe.verifier.Prepared.new
      inst val2 source.1 hash g
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r7 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        aspis_r1_cost_probe.verifier.Prepared (core.convert.FromSame
        aspis_r1_cost_probe.verifier.Error) residual
    .ok (r7, g)

/-- Named success predicate on the emitted cryptographic continuation.
It retains the exact prepared value and output scratch array. -/
def PackedContinuationAccepts {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (gin : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (source : verifier.View × r1_wire.Prefix) (prepared : verifier.Prepared)
    (gout : Array aspis_core.field.wide_exact.WideExact 29#usize) : Prop :=
  preparePackedAfterPrefix inst «public» hash hook gin source=.ok (.Ok prepared,gout)

/-- Caller admission is separate from prepare_packed, which never executes
these two checks. This is the domain boundary, not a success assumption. -/
def PackedCallerAdmitted (proof : Slice U8) : Prop :=
  verifier.candidate.one_tx.parse_packed_shape proof=.ok (.Ok ()) ∧
  verifier.candidate.canonical_scan proof=.ok (.Ok ())

theorem prepare_view_prefix {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (source : verifier.View × r1_wire.Prefix) :
    r1_wire.Prefix.parse source.1.semantic=.ok (.Ok source.2) →
      preparePackedView inst «public» hash hook g source.1=
        preparePackedAfterPrefix inst «public» hash hook g source := by
  intro hp
  unfold preparePackedView
  rw [verify_unobserved_prefix_factor,hp]
  simp only [bind_ok]
  rfl

/-- The full prepare helper equals its continuation on an actual allocated
parser trace. No continuation success is assumed. -/
theorem prepare_packed_allocated_cut {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix) :
    aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8=.ok (.Ok scratch) →
    packedAllocatedParsePath proof scratch source →
      verifier.candidate.one_tx.prepare_packed inst «public» proof hash hook g=
        preparePackedAfterPrefix inst «public» hash hook g source := by
  intro ha hc
  rw [prepare_packed_stages,ha]
  simp only [bind_ok]
  rw [allocated_buffer_run proof scratch source g _ hc]
  obtain ⟨hh,hs,so,yo,back,enc,cy,sem,y,sf,yf,hl,hsp,hr,hyr,he,hye,hi,hv,hp⟩ := hc
  exact prepare_view_prefix inst «public» hash hook g source hp

/-- Model success supplies a parser trace for the *actual* allocation and
transports every possible continuation result unchanged. -/
theorem prepare_packed_model_cut {H : Type}
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (scratch : alloc.vec.Vec U8) (p : Parsed) :
    aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8=.ok (.Ok scratch) →
    AspisOneTx.parseSummed (modelBytes proof)=some p →
      ∃ source, packedAllocatedParsePath proof scratch source ∧
        abstractPackedParsed proof source=p ∧
        verifier.candidate.one_tx.prepare_packed inst «public» proof hash hook g=
          preparePackedAfterPrefix inst «public» hash hook g source := by
  intro ha hm
  obtain ⟨source,hc,hab⟩ := (allocated_cut_parse_iff Contract_sliceArrayNe proof scratch
    (filled_scratch_length scratch ha) p).mpr hm
  exact ⟨source,hc,hab,prepare_packed_allocated_cut inst «public» proof hash hook g scratch source ha hc⟩

/-- Successful View continuation necessarily passed Prefix.parse. -/
theorem prepare_view_success_prefix {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (g gout : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (v : verifier.View) (prepared : verifier.Prepared) :
    preparePackedView inst «public» hash hook g v=.ok (.Ok prepared,gout) →
      ∃ p, r1_wire.Prefix.parse v.semantic=.ok (.Ok p) := by
  intro h
  unfold preparePackedView at h
  rw [bind_eq_ok_iff] at h
  obtain ⟨r,hv,h⟩ := h
  rw [verify_unobserved_prefix_factor,bind_eq_ok_iff] at hv
  obtain ⟨rp,hp,hv⟩ := hv
  cases rp with
  | Ok p => exact ⟨p,hp⟩
  | Err e =>
    have heq : r=.Err e := by simpa using hv.symm
    subst r
    simp [core.result.Result.map_err,
      verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError,
      verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h

/-- Successful raw execution, on the caller-admitted domain, supplies the
allocated parser trace. No model or cryptographic success is assumed. -/
theorem buffer_success_cut {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (g gout : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (scratch : alloc.vec.Vec U8) (prepared : verifier.Prepared)
    (hl : scratch.val.length=14759) :
    PackedCallerAdmitted proof →
    preparePackedBufferRun proof g scratch (preparePackedView inst «public» hash hook g)=
      .ok (.Ok prepared,gout) →
      ∃ source, packedAllocatedParsePath proof scratch source := by
  rintro ⟨hh,hs⟩ h
  unfold preparePackedBufferRun at h
  simp only [lift,bind_ok,uncurry,alloc.vec.Vec.deref_mut,offset_y1,offset_inactive] at h
  rw [bind_eq_ok_iff] at h
  obtain ⟨⟨⟨so,yo⟩,back⟩,hsp,h⟩ := h
  try simp only [uncurry] at h
  rw [bind_eq_ok_iff] at h
  obtain ⟨encoded,hread,h⟩ := h
  try simp only [uncurry] at h
  rw [bind_eq_ok_iff] at h
  obtain ⟨⟨r,semantic⟩,hexp,h⟩ := h
  try simp only [uncurry] at h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      verifier.Error.Insts.CoreConvertFromCodecError,
      verifier.Error.Insts.CoreConvertFromCodecError.from] at h
  | Ok u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry] at h
    rw [bind_eq_ok_iff] at h
    obtain ⟨cy,hyread,h⟩ := h
    try simp only [uncurry] at h
    rw [bind_eq_ok_iff] at h
    obtain ⟨⟨r,y1⟩,hyexp,h⟩ := h
    try simp only [uncurry] at h
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        verifier.Error.Insts.CoreConvertFromCodecError,
        verifier.Error.Insts.CoreConvertFromCodecError.from] at h
    | Ok u =>
      cases u
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry] at h
      rw [bind_eq_ok_iff] at h
      obtain ⟨sf,his,h⟩ := h
      try simp only [uncurry] at h
      rw [bind_eq_ok_iff] at h
      obtain ⟨yf,hiy,h⟩ := h
      try simp only [uncurry] at h
      rw [bind_eq_ok_iff] at h
      obtain ⟨r,hview,h⟩ := h
      try simp only [uncurry] at h
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
      | Ok v =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry] at h
        obtain ⟨p,hparse⟩ := prepare_view_success_prefix inst «public» hash hook g gout v prepared h
        refine ⟨(v,p),hh,hs,so,yo,back,encoded,cy,semantic,y1,sf,yf,
          hl,hsp,?_,?_,hexp,hyexp,⟨his,hiy⟩,hview,hparse⟩
        · unfold packedSemanticRead
          simpa only [offset_y1,bind_ok] using hread
        · unfold packedY1Read
          simpa only [offset_y1,offset_inactive,bind_ok] using hyread

/-- Exact emitted success iff on the caller's admitted parser domain.
The continuation condition is a named predicate in the conclusion, not an
assumption. The output array is independently quantified from the input. -/
theorem prepare_packed_ok_iff {H : Type}
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (gin gout : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (prepared : verifier.Prepared) :
    PackedCallerAdmitted proof →
    (verifier.candidate.one_tx.prepare_packed inst «public» proof hash hook gin=
      .ok (.Ok prepared,gout) ↔
      ∃ scratch p source,
        aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8=.ok (.Ok scratch) ∧
        AspisOneTx.parseSummed (modelBytes proof)=some p ∧
        packedAllocatedParsePath proof scratch source ∧
        abstractPackedParsed proof source=p ∧
        PackedContinuationAccepts inst «public» hash hook gin source prepared gout) := by
  intro hadmit
  constructor
  · intro h
    rw [prepare_packed_stages,bind_eq_ok_iff] at h
    obtain ⟨r,ha,h⟩ := h
    cases r with
    | Err e => simp at h
    | Ok scratch =>
      obtain ⟨source,hc⟩ := buffer_success_cut inst «public» proof hash hook gin gout scratch
        prepared (filled_scratch_length scratch ha) hadmit h
      refine ⟨scratch,abstractPackedParsed proof source,source,ha,?_,hc,rfl,?_⟩
      · exact (allocated_cut_parse_iff Contract_sliceArrayNe proof scratch
          (filled_scratch_length scratch ha) _).mp ⟨source,hc,rfl⟩
      · change preparePackedAfterPrefix inst «public» hash hook gin source=.ok (.Ok prepared,gout)
        rw [← prepare_packed_allocated_cut inst «public» proof hash hook gin scratch source ha hc]
        rw [prepare_packed_stages,ha]
        simpa only [bind_ok] using h
  · rintro ⟨scratch,p,source,ha,hm,hc,hab,hcrypto⟩
    rw [prepare_packed_allocated_cut inst «public» proof hash hook gin scratch source ha hc]
    exact hcrypto

/-- Exact behaviour outside caller admission: retain the literal allocation /
buffer / continuation execution. In particular no model rejection is inserted. -/
theorem prepare_packed_outside_admission {H : Type}
    (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    ¬ PackedCallerAdmitted proof →
    verifier.candidate.one_tx.prepare_packed inst «public» proof hash hook g=
      (do
        let r ← aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8
        match r with
        | .Ok scratch =>
          preparePackedBufferRun proof g scratch (preparePackedView inst «public» hash hook g)
        | .Err _ => .ok (.Err verifier.Error.Allocation,g)) := by
  intro _
  exact prepare_packed_stages inst «public» proof hash hook g

#print axioms prepare_view_prefix
#print axioms prepare_packed_allocated_cut
#print axioms prepare_packed_model_cut
#print axioms prepare_view_success_prefix
#print axioms buffer_success_cut
#print axioms prepare_packed_ok_iff
#print axioms prepare_packed_outside_admission
end
end AspisRefine.Parser
