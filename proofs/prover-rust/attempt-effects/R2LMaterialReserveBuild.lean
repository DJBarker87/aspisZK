import R2LMaterialForestBuild

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- Source-seed framing after material construction. The private entropy is
zeroized only after its digest and the new zeroizing seed constructor return. -/
def finishReserved {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : StateOnlyAttemptSecrets) (hash : H) (binding : Aeneas.Std.Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) :
    Result ReservedStateOnlyAttemptSecrets := do
  let encoded ← aspis_core.state_only_hiding.StateOnlyHidingContext.encode context
  let seed ← zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
    (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
    (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
    self.field_mask_entropy
  let bytes ← dg.digest hash (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize
    [POOL_V1_SOURCE_SEED_DOMAIN, Aeneas.Std.Array.to_slice binding, Aeneas.Std.Array.to_slice encoded, seed]))
  let sourceSeed ← zeroize.Zeroizing.new
    (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) bytes
  let _ ← zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
    (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
    self.field_mask_entropy
  ok {mask_nonce := self.mask_nonce, precommit_binding := binding, reserved_context := context, leaf_salt_seed := self.leaf_salt_seed, source_mask_seed := sourceSeed}

/-- Reservation occurs in the external store before material construction. The
internal PreReservedNonce is checked separately; every later Rust error keeps
that external updated store, and every outer outcome remains in Result. -/
def reserveBuild {H S : Type} (dg : aspis_core.digest.Digest32 H)
    (ns : StateOnlyMaskNonceStore S) (self : StateOnlyAttemptSecrets) (hash : H)
    (binding : Aeneas.Std.Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) (store : S) :
    Result ((core.result.Result (ReservedStateOnlyAttemptSecrets × StateOnlyMaskMaterial) StateOnlyMaskBuildError) × S) := do
  let different ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 context.mask_nonce self.mask_nonce
  if different then ok (.Err .Layout, store)
  else if context.mask_layout_fingerprint !=
      aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1 then
    ok (.Err .Layout, store)
  else if context.layout_factor_fingerprint !=
      aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 then
    ok (.Err .Layout, store)
  else do
    let (reserved, stored) ← ns.reserve store context.statement_digest context.mask_nonce
    if reserved then do
      let entropy ← zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        self.field_mask_entropy
      let (r, pre) ← buildForest dg PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        hash binding context entropy {statement_digest := context.statement_digest, mask_nonce := context.mask_nonce, consumed := false}
      tryKept r stored fun material =>
        if pre.consumed then do
          let secrets ← finishReserved dg self hash binding context
          ok (.Ok (secrets, material), stored)
        else ok (.Err .ReusedMaskNonce, stored)
    else ok (.Err .ReusedMaskNonce, stored)

theorem reserve_build {H S : Type} (platform : I1.PlatformWord64)
    (dg : aspis_core.digest.Digest32 H) (ns : StateOnlyMaskNonceStore S)
    (self : StateOnlyAttemptSecrets) (hash : H) (binding : Aeneas.Std.Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) (store : S) :
    StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
      dg ns self hash binding context store = reserveBuild dg ns self hash binding context store := by
  unfold StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
    reserveBuild finishReserved
  simp only [build_forest platform, lift, bind_tc_eq, bind_ok, tryKept_match]
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext different
  cases different <;> simp only [Bool.false_eq_true, Bool.true_eq, ite_false, ite_true]
  all_goals first | rfl | skip
  split <;> first | rfl | skip
  split <;> first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext pair
  rcases pair with ⟨reserved, stored⟩
  simp only [uncurry_apply_pair]
  cases reserved <;> simp only [Bool.false_eq_true, Bool.true_eq, ite_false, ite_true]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext entropy
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext pair
  rcases pair with ⟨r, pre⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  all_goals first | rfl | skip
  split <;> first | rfl | skip
  simp only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok]

#print axioms reserve_build
end PTOP.R2L.Material
end
