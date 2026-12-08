import R2LMaterialContext

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- Exact Rust Try sequencing without erasing any outer Result outcome. -/
def tryValue {A B E : Type} (r : core.result.Result A E)
    (next : A → Result (core.result.Result B E)) : Result (core.result.Result B E) := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue value => next value
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      B (core.convert.FromSame E) residual

theorem tryValue_match {A B E : Type} (r : core.result.Result A E)
    (next : A → Result (core.result.Result B E)) :
    tryValue r next = match r with
      | .Ok value => next value
      | .Err error => ok (.Err error) := by
  unfold tryValue
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- Finite operational specification of D derivation. The two digest phases
remain in source order, with the exact zeroizing seed callback and expander
constructor. After sampling, the first inactive coordinate is replaced by the
negative sum of the other inactive coordinates. The final mem.take and every
error/effect remain explicit computations, not an assumed contents law. -/
def zeroFactorD {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : ReservedStateOnlyAttemptSecrets) (hash : H)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (expected : U64) (masks : Aeneas.Std.Array U16 64#usize) :
    Result (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) := do
  let r ← ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self context
  tryValue r fun _ =>
    if context.layout_factor_fingerprint != expected then
      ok (.Err .Layout)
    else do
      let binding ← pool_v1_private_attempt_binding_with_digest dg hash self.precommit_binding context
      let seed ← zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        self.source_mask_seed
      let bytes ← dg.digest hash (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 3#usize
        [POOL_V1_D_SEED_DOMAIN, Aeneas.Std.Array.to_slice binding, seed]))
      let expander ← Profile21SourceExpander.new dg hash bytes
      let values := alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize
      let (r1, _, sampled) ← sampleValues dg 1024 expander values
      tryValue r1 fun _ => do
        let active ← expandActive masks 1024 (Aeneas.Std.Array.repeat 1024#usize false) 0#usize 0#u32
        let dependent ← firstInactive active 1024 1024#usize 0#usize
        if dependent = 1024#usize then ok (.Err .Layout) else do
          let sum ← inactiveSum (alloc.vec.Vec.deref sampled) active dependent 1024
            aspis_core.field.QM31.ZERO 0#usize
          let replacement ← aspis_core.field.QM31.sub aspis_core.field.QM31.ZERO sum
          let (_, writeBack) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31) sampled dependent
          let updated := writeBack replacement
          let (result, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) updated
          ok (.Ok result)

/-- Complete exact emitted D equation, generic over the digest and all seeds,
contexts, fingerprints and masks. Only PlatformWord64 is retained. -/
theorem derive_d {H : Type} (platform : I1.PlatformWord64)
    (dg : aspis_core.digest.Digest32 H) (self : ReservedStateOnlyAttemptSecrets) (hash : H)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (expected : U64) (masks : Aeneas.Std.Array U16 64#usize) :
    ReservedStateOnlyAttemptSecrets.derive_pool_v1_zero_factor_d dg self hash context expected masks =
      zeroFactorD dg self hash context expected masks := by
  unfold ReservedStateOnlyAttemptSecrets.derive_pool_v1_zero_factor_d zeroFactorD tryValue
  simp only [trace_rows platform, source_d, active_masks platform, first_inactive platform,
    inactive_sum platform, lift, bind_tc_eq, bind_ok]
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext checked
  cases checked <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  all_goals first | rfl | skip
  split <;> first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext binding
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext seed
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext bytes
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext expander
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext sample
  rcases sample with ⟨sampledResult, discarded, sampled⟩
  simp only [uncurry_apply_pair]
  cases sampledResult <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_eq, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  all_goals first | rfl | skip

#print axioms tryValue_match
#print axioms derive_d
end PTOP.R2L.Material
end
