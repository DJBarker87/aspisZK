import R2LEffectsWrappers
import R2LEffectsNonzero
import R2LEffectsSlices

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep
open aspis_prover.state_only_entropy PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 400000
attribute [local instance] Classical.propDecidable

theorem array_mut_slice {n : Usize} (a : Array U8 n) :
    (Array.to_slice_mut a).1 = a.to_slice := rfl

def wrappedSecrets (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (nonce : Array U8 32#usize) (root salt : State) : StateOnlyAttemptSecrets :=
  ⟨nonce,wrap32 (sourceState root),wrap32 (sourceState salt)⟩

/-- One successful fill is accepted iff both of its halves are nonzero. A zero
in either half rejects the WHOLE pair; the updated entropy state is preserved. -/
theorem sampler_body_filled {T : Type} (inst : EntropySource T)
    (nonce : Array U8 32#usize) (iter next : core.ops.range.Range Usize)
    (state state' : T) (i : Usize) (root salt : State)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64)
    (step : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (some i,next))
    (fill : inst.fill state (Array.to_slice_mut (Array.repeat 64#usize 0#u8)).1 =
      ok (.Ok (),state',(sourcePair root salt).to_slice)) :
    StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop.body inst nonce iter state =
      if nonzero root ∧ nonzero salt then
        ok (ControlFlow.done (.Ok (wrappedSecrets wrap32 nonce root salt), state'))
      else ok (ControlFlow.cont (next,state')) := by
  simp only [StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop.body,
    step, bind_tc_eq, bind_ok, Aeneas.Std.uncurry, row64.new_eq, row64.as_mut_eq, fill,
    core.result.Result.Insts.CoreOpsTry.branch, row32.new_eq, row32.deref_mut_eq,
    lift, array_back_slice, row64.deref_eq, sourcePair_index_first, sourcePair_index_second,
    row32.deref_eq]
  simp only [array_mut_slice, copy_equal_array_slices, bind_tc_eq, bind_ok,
    array_back_slice, row32.deref_eq, sourceState_ne_zero]
  by_cases hr : nonzero root <;> by_cases hs : nonzero salt <;>
    simp [hr,hs,wrappedSecrets]

#print axioms sampler_body_filled
end PTOP.R2L
end
