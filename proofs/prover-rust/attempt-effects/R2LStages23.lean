import R2LExitsStagesSemantic
import R2LMaterialCursorInitial
import R2LMaterialSeedModel

noncomputable section
namespace PTOP.R2L.Stages
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Material
set_option autoImplicit false

/-! ## Stage 2: Mask seed + `SeedExpander` rejection-sampler loop vs `HonestPrelude.stream false` -/

/-- Whole Stage 2 equality for any oracle `H`, context `ctx`, nonzero `root`, and sample count `n`:
wiring `maskSeedProgram` into `SeedExpander.new` and `maskCursorStream n` yields BOTH the exact
whole oracle query list and the exact sampled M31 values + final cursor of
`HonestPrelude.stream H false (answer H (maskFrame ctx root)) n initial` (including exhaustion). -/
theorem stage2_mask_whole_eq (platform : I1.PlatformWord64) (H : Hash)
    (ctx : Context) (root : State) (hroot : nonzero root) (n : Nat) :
    let seedFrame := maskFrame ctx root
    let mseed := answer H seedFrame
    let st := stream H false mseed n initial
    eval H (maskSeedProgram (sourceState ctx.binding)
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
      (sourceState root) fun seedRes =>
        match seedRes with
        | .Err _ => .done (ok (none, initial))
        | .Ok seed =>
          resultProgram (SeedExpander.new oracleDigest H seed) fun exp0 =>
            maskCursorStream n exp0 fun pair =>
              .done (ok (scalarListView pair.1, maskCursorView pair.2))) =
      (reads H (seedFrame :: st.trace), ok (st.value, st.cursor)) := by
  dsimp only
  rw [mask_seed_model_program, if_pos hroot]
  simp only [eval]
  have hnew : SeedExpander.new oracleDigest H
      (sourceState (H (ExtraFrame.maskSeed ctx.binding ctx.digest ctx.nonce root).address)) =
      ok { hash := H,
           seed := sourceState (H (ExtraFrame.maskSeed ctx.binding ctx.digest ctx.nonce root).address),
           counter := 0#u64,
           block := Array.repeat 32#usize 0#u8,
           word := 8#usize } := mask_expander_new oracleDigest H _
  rw [hnew, result_program_ok]
  have hat : MaskCursorAt H (answer H (maskFrame ctx root))
      { hash := H,
        seed := sourceState (H (ExtraFrame.maskSeed ctx.binding ctx.digest ctx.nonce root).address),
        counter := 0#u64,
        block := Array.repeat 32#usize 0#u8,
        word := 8#usize } initial :=
    mask_initial_at H (answer H (maskFrame ctx root)) _ hnew
  rw [mask_stream_model platform H (answer H (maskFrame ctx root)) n _ initial hat _
    (fun value t => .done (ok (value, t)))
    (fun r st value t hcur hlist => by
      rw [scalar_list_view_matches r value hlist,
          mask_cursor_view_matches H (answer H (maskFrame ctx root)) st t hcur])]
  rw [eval_bind, streamCode_eval]
  simp only [eval, reads, answer, List.map_cons, List.cons_append, List.append_nil]
  rfl

/-- Stage 2 at the exact pool-v1 count `21375` used by `HonestPrelude.material`. -/
theorem stage2_material_21375_whole_eq (platform : I1.PlatformWord64) (H : Hash)
    (ctx : Context) (root : State) (hroot : nonzero root) :
    let seedFrame := maskFrame ctx root
    let mseed := answer H seedFrame
    let st := stream H false mseed 21375 initial
    eval H (maskSeedProgram (sourceState ctx.binding)
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
      (sourceState root) fun seedRes =>
        match seedRes with
        | .Err _ => .done (ok (none, initial))
        | .Ok seed =>
          resultProgram (SeedExpander.new oracleDigest H seed) fun exp0 =>
            maskCursorStream 21375 exp0 fun pair =>
              .done (ok (scalarListView pair.1, maskCursorView pair.2))) =
      (reads H (seedFrame :: st.trace), ok (st.value, st.cursor)) :=
  stage2_mask_whole_eq platform H ctx root hroot 21375

/-! ## Stage 3: `dSeed` + `Profile21SourceExpander` rejection-sampler loop vs `HonestPrelude.stream true` -/

/-- Whole Stage 3 equality for any oracle `H`, context `ctx`, `reserved` secrets originating from
`root`, and sample count `n`: wiring `dSeedProgram` into `Profile21SourceExpander.new` and
`sourceCursorStream n` yields BOTH the exact whole oracle query list and the exact sampled M31
values + final cursor of `HonestPrelude.stream H true dSeed n initial` (including exhaustion). -/
theorem stage3_source_d_whole_eq (platform : I1.PlatformWord64) (H : Hash)
    (ctx : Context) (root : State)
    (attempt : StateOnlyAttemptSecrets) (reserved : ReservedStateOnlyAttemptSecrets)
    (expected : U64)
    (row : ZeroizingNewAsRef32)
    (origin : ReservedSeedOrigin oracleDigest attempt H (sourceState ctx.binding)
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) reserved)
    (hbind : reserved.precommit_binding = sourceState ctx.binding)
    (hval : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) = ok (.Ok ()))
    (hfac : (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)).layout_factor_fingerprint = expected)
    (hroot : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (Array.to_slice (sourceState root)))
    (exp0 : Profile21SourceExpander Hash)
    (hnew : Profile21SourceExpander.new oracleDigest H
      (sourceState (answer H (.dSeed (answer H (bindingFrame ctx)) (answer H (sourceFrame ctx root))))) =
      ok exp0)
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) exp0.seed =
      ok (sourceState (answer H (.dSeed (answer H (bindingFrame ctx)) (answer H (sourceFrame ctx root))))))
    (n : Nat) :
    let af := bindingFrame ctx
    let df := ExtraFrame.dSeed (answer H af) (answer H (sourceFrame ctx root))
    let dseed := answer H df
    let st := stream H true dseed n initial
    eval H (dSeedProgram reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
      expected fun dseedRes =>
        match dseedRes with
        | .Err _ => .done (ok (none, initial))
        | .Ok dseedBytes =>
          resultProgram (Profile21SourceExpander.new oracleDigest H dseedBytes) fun exp =>
            sourceCursorStream n exp fun pair =>
              .done (ok (scalarListView pair.1, sourceCursorView pair.2))) =
      (reads H ([af, df] ++ st.trace), ok (st.value, st.cursor)) := by
  dsimp only
  have hsrc : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.source_mask_seed =
      ok (Array.to_slice (sourceState (answer H (sourceFrame ctx root)))) :=
    reserved_source_seed_model row H attempt ctx.binding ctx.digest ctx.nonce root
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) reserved origin
      (contextEncoding (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)))
      (context_encode_source _) (context_model_bytes ctx.digest ctx.nonce) hroot
  rw [d_seed_model_program reserved
    (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
    expected ctx.binding ctx.digest ctx.nonce (answer H (sourceFrame ctx root))
    (contextEncoding (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)))
    hbind hval hfac (context_encode_source _) (context_model_bytes ctx.digest ctx.nonce) hsrc]
  simp only [eval]
  have hnew' : Profile21SourceExpander.new oracleDigest H
      (sourceState (H (ExtraFrame.dSeed (H (ExtraFrame.attemptBinding ctx.binding ctx.digest ctx.nonce).address)
        (answer H (sourceFrame ctx root))).address)) = ok exp0 := hnew
  rw [hnew', result_program_ok]
  have hat : SourceCursorAt H
      (answer H (.dSeed (answer H (bindingFrame ctx)) (answer H (sourceFrame ctx root))))
      exp0 initial :=
    source_initial_at H _ exp0 hnew hderef
  rw [source_stream_model platform H _ n exp0 initial hat _
    (fun value t => .done (ok (value, t)))
    (fun r st value t hcur hlist => by
      rw [scalar_list_view_matches r value hlist,
          source_cursor_view_matches H _ st t hcur])]
  rw [eval_bind, streamCode_eval]
  simp only [eval, reads, answer, List.map_append, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_nil]
  rfl

/-- Stage 3 at the exact pool-v1 count `4096` (`1024 * 4` M31s) used by `HonestPrelude.material`. -/
theorem stage3_material_4096_whole_eq (platform : I1.PlatformWord64) (H : Hash)
    (ctx : Context) (root : State)
    (attempt : StateOnlyAttemptSecrets) (reserved : ReservedStateOnlyAttemptSecrets)
    (expected : U64)
    (row : ZeroizingNewAsRef32)
    (origin : ReservedSeedOrigin oracleDigest attempt H (sourceState ctx.binding)
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) reserved)
    (hbind : reserved.precommit_binding = sourceState ctx.binding)
    (hval : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) = ok (.Ok ()))
    (hfac : (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)).layout_factor_fingerprint = expected)
    (hroot : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (Array.to_slice (sourceState root)))
    (exp0 : Profile21SourceExpander Hash)
    (hnew : Profile21SourceExpander.new oracleDigest H
      (sourceState (answer H (.dSeed (answer H (bindingFrame ctx)) (answer H (sourceFrame ctx root))))) =
      ok exp0)
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) exp0.seed =
      ok (sourceState (answer H (.dSeed (answer H (bindingFrame ctx)) (answer H (sourceFrame ctx root)))))) :
    let af := bindingFrame ctx
    let df := ExtraFrame.dSeed (answer H af) (answer H (sourceFrame ctx root))
    let dseed := answer H df
    let st := stream H true dseed 4096 initial
    eval H (dSeedProgram reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
      expected fun dseedRes =>
        match dseedRes with
        | .Err _ => .done (ok (none, initial))
        | .Ok dseedBytes =>
          resultProgram (Profile21SourceExpander.new oracleDigest H dseedBytes) fun exp =>
            sourceCursorStream 4096 exp fun pair =>
              .done (ok (scalarListView pair.1, sourceCursorView pair.2))) =
      (reads H ([af, df] ++ st.trace), ok (st.value, st.cursor)) :=
  stage3_source_d_whole_eq platform H ctx root attempt reserved expected row origin
    hbind hval hfac hroot exp0 hnew hderef 4096

#print axioms stage2_mask_whole_eq
#print axioms stage2_material_21375_whole_eq
#print axioms stage3_source_d_whole_eq
#print axioms stage3_material_4096_whole_eq
end PTOP.R2L.Stages
end
