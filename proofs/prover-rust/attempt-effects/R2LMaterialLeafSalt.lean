import R2LMaterialDeriveD

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Ordered salt derivation, including validation, binding and the opaque seed
access. The leaf index is encoded little endian before the six-part digest. -/
def leafSalt {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : ReservedStateOnlyAttemptSecrets) (hash : H)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (tag : U8) (index : U32) :
    Result (core.result.Result (Aeneas.Std.Array U8 32#usize) StateOnlyMaskBuildError) := do
  let checked ← ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self context
  tryValue checked fun _ => do
    let binding ← pool_v1_private_attempt_binding_with_digest dg hash self.precommit_binding context
    let seed ← zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.leaf_salt_seed
    let salt ← dg.digest hash (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 6#usize
      [LEAF_SALT_DOMAIN, Aeneas.Std.Array.to_slice binding, Aeneas.Std.Array.to_slice self.mask_nonce,
       Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [tag]),
       Aeneas.Std.Array.to_slice (core.num.U32.to_le_bytes index), seed]))
    ok (.Ok salt)

/-- Complete emitted salt equation; no returningness or contents law is added. -/
theorem derive_leaf_salt {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : ReservedStateOnlyAttemptSecrets) (hash : H)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (tag : U8) (index : U32) :
    ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest dg self hash context tag index =
      leafSalt dg self hash context tag index := by
  unfold ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest leafSalt tryValue
  simp only [lift, bind_tc_eq, bind_ok]
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext checked
  cases checked <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  all_goals first | rfl | skip

#print axioms derive_leaf_salt
end PTOP.R2L.Material
end
