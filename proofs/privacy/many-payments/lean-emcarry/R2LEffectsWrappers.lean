import R2LEffectsTapeShape

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- The no-more-draws source branch is independent of wrapper/entropy behavior. -/
theorem sampler_body_exhausted {T : Type} (inst : EntropySource T)
    (nonce : Array U8 32#usize) (iter next : core.ops.range.Range Usize) (state : T)
    (ended : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (none,next)) :
    StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop.body inst nonce iter state =
      ok (ControlFlow.done (.Err .RepeatedZeroBlock, state)) := by
  simp only [StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop.body,
    ended, bind_tc_eq, bind_ok, Aeneas.Std.uncurry]

/-- On one actual OS-error draw, preserve its payload and updated entropy state.
No root/salt wrapper is created and no following draw is reached. -/
theorem sampler_body_os_error {T : Type} (inst : EntropySource T)
    (nonce : Array U8 32#usize) (iter next : core.ops.range.Range Usize)
    (state state' : T) (i : Usize) (error : getrandom_1.error.Error) (out : Slice U8)
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row64 : ZeroizingArrayRow 64#usize wrap64)
    (step : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (some i,next))
    (fill : inst.fill state (Array.to_slice_mut (Array.repeat 64#usize 0#u8)).1 =
      ok (.Err error,state',out)) :
    StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop.body inst nonce iter state =
      ok (ControlFlow.done (.Err (.Os error), state')) := by
  simp only [StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop.body,
    step, bind_tc_eq, bind_ok, Aeneas.Std.uncurry, row64.new_eq, row64.as_mut_eq, fill]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    StateOnlyAttemptEntropyError.Insts.CoreConvertFromError,
    StateOnlyAttemptEntropyError.Insts.CoreConvertFromError.from]

#print axioms sampler_body_exhausted
#print axioms sampler_body_os_error
end PTOP.R2L
end
