import R2LMaterialBinding

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Exact legacy fingerprint whitelist from the emitted validator. -/
def legacyContext (context : aspis_core.state_only_hiding.StateOnlyHidingContext) : Result Bool :=
  if context.mask_layout_fingerprint =
      aspis_core.state_only_hiding.PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT
  then match context.layout_factor_fingerprint with
    | 2974012453224067339#uscalar => ok true
    | 1731042625218380614#uscalar => ok true
    | _ => ok false
  else ok false

/-- Exact forest fingerprint pair, before any source context comparison. -/
def forestContext (context : aspis_core.state_only_hiding.StateOnlyHidingContext) : Result Bool :=
  if context.mask_layout_fingerprint =
      aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
  then ok (context.layout_factor_fingerprint =
      aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1)
  else ok false

/-- Pure final decision, isolated from opaque equality callbacks. -/
theorem context_either (legacy forest : Bool) :
    (if legacy then ok (core.result.Result.Ok ()) else
      if forest then ok (core.result.Result.Ok ()) else
      ok (core.result.Result.Err StateOnlyMaskBuildError.Layout)) =
    ok (if legacy || forest then core.result.Result.Ok () else
      core.result.Result.Err StateOnlyMaskBuildError.Layout) := by
  cases legacy <;> cases forest <;> rfl

/-- Full emitted validator equation. Source comparisons remain computations,
including all outer failures; no equality/success law is assumed for them. -/
theorem validate_context (self : ReservedStateOnlyAttemptSecrets)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) :
    ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self context = (do
      let legacy ← legacyContext context
      let forest ← forestContext context
      let different ← core.cmp.PartialEq.ne.trait_default
        aspis_core.state_only_hiding.StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext
        context self.reserved_context
      if different then ok (core.result.Result.Err StateOnlyMaskBuildError.Layout) else do
        let nonceDifferent ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
          context.mask_nonce self.mask_nonce
        if nonceDifferent then ok (core.result.Result.Err StateOnlyMaskBuildError.Layout) else
          ok (if legacy || forest then core.result.Result.Ok () else
            core.result.Result.Err StateOnlyMaskBuildError.Layout)) := by
  unfold ReservedStateOnlyAttemptSecrets.validate_pool_v1_context legacyContext forestContext
  simp only [context_either]
  with_unfolding_all rfl

#print axioms context_either
#print axioms validate_context
end PTOP.R2L.Material
end
