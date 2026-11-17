import AspisCampaignReachedCaller

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine AspisRefine.Parser
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind

/-- Digest-free literal allocation-buffer/parser front, stopping at Prefix.parse. -/
def bufferFront (proof : Slice U8) (val : alloc.vec.Vec U8) :
    Result (core.result.Result (verifier.View × r1_wire.Prefix) verifier.Error) := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val)
  let ((semantic, y1), split_at_mut_back) ←
    core.slice.Slice.split_at_mut s 13831#usize
  let i3 ← aspis_r1_cost_probe.compact.OFF_Y1
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) proof
      { start := aspis_r1_cost_probe.compact.OFF_SEMANTIC, «end» := i3 }
  let (r2, semantic1) ←
    aspis_r1_cost_probe.compact.expand_semantic s1 semantic
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i4 ← aspis_r1_cost_probe.compact.OFF_INACTIVE
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
        { start := i3, «end» := i4 }
    let (r3, y11) ← aspis_r1_cost_probe.compact.expand_values s2 y1
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s3 := split_at_mut_back (semantic1, y11)
      let val1 := deref_mut_back s3
      let s4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) val1 { «end» := 13831#usize }
      let s5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) val1 { start := 13831#usize }
      let r4 ← aspis_r1_cost_probe.verifier.candidate.wide_view proof s4 s5
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf3 with
      | core.ops.control_flow.ControlFlow.Continue v =>
        let rp ← r1_wire.Prefix.parse v.semantic
        match rp with
        | .Ok p => .ok (.Ok (v,p))
        | .Err _ => .ok (.Err verifier.Error.Semantic)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (verifier.View × r1_wire.Prefix) (core.convert.FromSame
            aspis_r1_cost_probe.verifier.Error) residual
        .ok r5
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (verifier.View × r1_wire.Prefix)
          aspis_r1_cost_probe.verifier.Error.Insts.CoreConvertFromCodecError
          residual
      .ok r4
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (verifier.View × r1_wire.Prefix)
        aspis_r1_cost_probe.verifier.Error.Insts.CoreConvertFromCodecError
        residual
    .ok r3

theorem buffer_front_cut (proof : Slice U8) (scratch : alloc.vec.Vec U8)
    (source : verifier.View × r1_wire.Prefix)
    (cut : packedAllocatedParsePath proof scratch source) :
    bufferFront proof scratch = .ok (.Ok source) := by

  obtain ⟨hh,hs,so,yo,back,encoded,compactY1,semantic,y1,sf,yf,
    hl,hsp,hread,hyread,hexp,hyexp,hi,hview,hparse⟩ := cut
  unfold packedSemanticRead at hread
  rw [offset_y1] at hread
  simp only [bind_ok,uncurry] at hread
  unfold packedY1Read at hyread
  rw [offset_y1,offset_inactive] at hyread
  simp only [bind_ok,uncurry] at hyread
  unfold bufferFront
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
  rw [hparse]
  simp only [bind_ok]

def callerFront (proof : Slice U8) :
    Result (core.result.Result (verifier.View × r1_wire.Prefix) verifier.Error) := do
  let r ← aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8
  match r with
  | .Err _ => .ok (.Err verifier.Error.Allocation)
  | .Ok scratch => bufferFront proof scratch

/-- The model-image parser theorem supplies the reached cut for the actual
allocated vector. Allocation success is derived inside this local implication. -/
theorem caller_front_success_cut
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (pub : SourcePublic) (proof : Slice U8) (input : OraclePortStoredExperimentC4.Input)
    (image : Stage2.InputImage pub proof input) (source : verifier.View × r1_wire.Prefix)
    (h : callerFront proof = .ok (.Ok source)) :
    ∃ scratch, packedAllocatedParsePath proof scratch source := by
  obtain ⟨mpub,parsed,hpub,hparse,stored,statement,same⟩ := image
  unfold callerFront at h
  obtain ⟨r,ha,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    have he := Result.ok_injective h
    cases he
  | Ok scratch =>
    change bufferFront proof scratch = .ok (.Ok source) at h
    obtain ⟨source',hc,hab⟩ := (allocated_cut_parse_iff ContractNe proof scratch
      (filled_scratch_length scratch ha) parsed).mpr hparse
    rw [buffer_front_cut proof scratch source' hc] at h
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    exact ⟨scratch,he ▸ hc⟩

abbrev CallerPrefixOut := core.result.Result
  (verifier.View × r1_semantic.Verified Unit × OpeningOut) verifier.Error

def attachView (v : verifier.View) (r : SemanticOpeningOut) : CallerPrefixOut :=
  match r with
  | .Err e => .Err e
  | .Ok (sem,opening) => .Ok (v,sem,opening)

def callerPrefix (inst : aspis_core.digest.Digest32 Unit)
    (pub : SourcePublic) (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook) : Result CallerPrefixOut := do
  let r ← callerFront proof
  match r with
  | .Err e => .ok (.Err e)
  | .Ok source =>
    let r ← semanticOpeningPrefix inst pub hook source
    .ok (attachView source.1 r)

def callerCode (pub : SourcePublic) (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook) :
    DigCode CallerPrefixOut := do
  let r ← .ofResult (callerFront proof)
  match r with
  | .Err e => .done (.Err e)
  | .Ok source =>
    let r ← semanticOpeningCode pub hook source
    .done (attachView source.1 r)

theorem callerCode_source (inst : aspis_core.digest.Digest32 Unit)
    (pub : SourcePublic) (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook) :
    (callerCode pub proof hook).run inst = callerPrefix inst pub proof hook := by
  unfold callerCode callerPrefix
  simp only [Bind.bind,DigCode.run_bind,DigCode.run_ofResult]
  apply congrArg (Aeneas.Std.bind _)
  funext r
  cases r <;> simp only [DigCode.run,DigCode.run_bind,semanticOpeningCode_source]

private theorem full_done_replay {α : Type} (H J : Oracle) (a : α) :
    eval J (DigCode.done a).program = eval H (DigCode.done a).program := rfl

/-- Exact factorisation of the emitted prepare_packed at this boundary on
its model-image branch, retaining the actual query/rho continuation. -/
theorem caller_prefix_source_cut
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (inst : aspis_core.digest.Digest32 Unit) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input) (image : Stage2.InputImage pub proof input)
    (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    verifier.candidate.one_tx.prepare_packed inst pub proof () hook g = (do
      let r ← callerPrefix inst pub proof hook
      match r with
      | .Err e => .ok (.Err e,g)
      | .Ok (v,sem,opening) => afterOpening inst sem v g opening) := by
  obtain ⟨mpub,parsed,hpub,hparse,stored,statement,same⟩ := image
  rw [prepare_packed_stages]
  unfold callerPrefix callerFront
  simp only [bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok]
  apply reached_bind
  intro r ha
  cases r with
  | Err e => simp only [bind_ok]
  | Ok scratch =>
    obtain ⟨source,cut,hab⟩ := (allocated_cut_parse_iff ContractNe proof scratch
      (filled_scratch_length scratch ha) parsed).mpr hparse
    change preparePackedBufferRun proof g scratch (preparePackedView inst pub () hook g) = _
    rw [allocated_buffer_run proof scratch source g _ cut]
    have hbuf := buffer_front_cut proof scratch source cut
    simp only [hbuf,bind_ok]
    have hpath := (packed_buffered_path_iff ContractNe proof source).mp
      (allocated_cut_buffered proof scratch source cut)
    obtain ⟨_,_,so,yo,sf,yf,sem,y1,_,_,_,_,_,_,_,hp⟩ := hpath
    rw [prepare_view_prefix inst pub () hook g source hp,reached_caller_cut]
    simp only [bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok]
    apply congrArg (Aeneas.Std.bind _)
    funext r
    cases r with
    | Err e => rfl
    | Ok pair =>
      rcases pair with ⟨sem,opening⟩
      rfl

/-- The one round-14 deliverable on the admitted MODEL-IMAGE branch: no
allocation, parse, semantic, sampler or opening success is a hypothesis.
The native caller prefix's ordered log and complete Result are reconstructed
from exactly the same model log on every outcome, and the model log/verdict
itself replays unchanged. R9-INPUT-TOTAL is deliberately outside this domain. -/
theorem reached_verifier_model_prefix_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (admitted : PackedCallerAdmitted proof)
    (image : Stage2.InputImage pub proof input)
    (hook : verifier.candidate.one_tx.Hook) (H : Oracle) :
    let J := replayOracle (SourceObservations.modelRun D input H).1
    eval J (callerCode pub proof hook).program = eval H (callerCode pub proof hook).program ∧
      callerPrefix (dig J) pub proof hook = callerPrefix (dig H) pub proof hook ∧
      SourceObservations.modelRun D input J = SourceObservations.modelRun D input H ∧
      ∀ g : Array aspis_core.field.wide_exact.WideExact 29#usize,
        verifier.candidate.one_tx.prepare_packed (dig H) pub proof () hook g = (do
          let r ← callerPrefix (dig H) pub proof hook
          match r with
          | .Err e => .ok (.Err e,g)
          | .Ok (v,sem,opening) => afterOpening (dig H) sem v g opening) := by
  let J := replayOracle (SourceObservations.modelRun D input H).1
  have he : eval J (callerCode pub proof hook).program = eval H (callerCode pub proof hook).program := by
    unfold callerCode
    simp only [Bind.bind]
    apply reached_eval_pure H J
    intro r hr
    cases r with
    | Err e => exact full_done_replay H J _
    | Ok source =>
      obtain ⟨scratch,cut⟩ := caller_front_success_cut ContractNe pub proof input image source hr
      apply reached_eval_bind H J
      · exact (reached_caller_model_prefix_replay ContractNe D pub proof input scratch source image cut hook H).1
      · intro r hout
        exact full_done_replay H J _
  refine ⟨he,?_,model_run_replay D input H,?_⟩
  · have hv := congrArg Prod.snd he
    simpa only [DigCode.eval_value,callerCode_source] using hv
  · intro g
    exact caller_prefix_source_cut ContractNe (dig H) pub proof input image hook g

set_option pp.fullNames true
#check @reached_verifier_model_prefix_replay
#print axioms buffer_front_cut
#print axioms caller_front_success_cut
#print axioms callerCode_source
#print axioms caller_prefix_source_cut
#print axioms full_done_replay
#print axioms reached_verifier_model_prefix_replay
end AspisCampaign.SemanticCode
end
