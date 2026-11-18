import AspisPoolHashEmptyRoots2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash2
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1
open aspis_statement.pool_v1.pair_forest_accounts

 theorem canonical_loop (digest : Digest12) (hc : CanonicalWords11 digest) (i : Usize)
    (hi : i.val ≤ 8) : digest_is_canonical_loop digest i ⦃ fun b => b = true ⦄ := by
  unfold digest_is_canonical_loop
  apply loop.spec_decr_nat (fun j => 8 - j.val) (fun j : Usize => j.val ≤ 8)
    (fun b => b = true)
  · intro j hj
    unfold digest_is_canonical_loop.body aspis_core.field.P
    step*
    all_goals (simp_all [Array.to_slice,Slice.len]; scalar_tac)
  · exact hi

 theorem canonical_check (digest : Digest12) (hc : CanonicalWords11 digest) :
    digest_is_canonical digest = .ok true := by
  obtain ⟨b,he,rfl⟩ := spec_result (canonical_loop digest hc 0#usize (by scalar_tac))
  exact he

 theorem profile_canonical_check (digest : Digest12) (hc : CanonicalWords11 digest) :
    aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical digest = .ok true := by
  have same : aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical digest =
      digest_is_canonical digest := by
    unfold aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical digest_is_canonical
      aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop digest_is_canonical_loop
    congr 1
  rw [same,canonical_check digest hc]

 def zeroDigest : Digest12 := Array.repeat 8#usize aspis_core.field.M31.ZERO

 theorem zero_canonical : CanonicalWords11 zeroDigest := by
  intro x hx
  have he : x = 0#u32 := by simpa [zeroDigest,Array.repeat,aspis_core.field.M31.ZERO] using hx
  subst x
  decide

 def singleLeaf (commitment : Digest12) :
    aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1 :=
  ⟨commitment,aspis_core.field.M31.ZERO,zeroDigest,aspis_core.field.M31.ZERO⟩

 theorem single_validate (commitment : Digest12) (hc : CanonicalWords11 commitment) :
    aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.validate
      (singleLeaf commitment) = .ok (.Ok ()) := by
  unfold aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.validate
  simp only [singleLeaf,profile_canonical_check commitment hc,
    profile_canonical_check zeroDigest zero_canonical,bind_ok,ite_true]
  simp only [aspis_core.field.M31.ZERO,aspis_core.field.M31.ONE,aspis_core.field.P,
    aspis_core.field.M31.sub,aspis_core.field.M31.mul,aspis_core.field.reduce_u64,
    aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.second_sentinel,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_SECOND_SENTINEL_LANE,
    core.cmp.PartialEq.ne.trait_default,aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
    zeroDigest]
  rfl

 theorem single_output_success : SingleOutputGoal12 := by
  intro commitment hc
  have hv := single_validate commitment hc
  refine ⟨singleLeaf commitment,?_,?_⟩
  · unfold aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output
    have same : Array.repeat 8#usize aspis_core.field.M31.ZERO = zeroDigest := rfl
    rw [same]
    change (do
      let r ← aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.validate (singleLeaf commitment)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => .ok (core.result.Result.Ok (singleLeaf commitment))
      | .Break residual => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1
          (core.convert.FromSame aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafErrorV1) residual) = _
    simp only [hv,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  · obtain ⟨out,he,ho⟩ := tree_parent_success commitment zeroDigest hc zero_canonical
    refine ⟨out,?_,ho⟩
    unfold aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest
    simp only [hv,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    change (do
      let a ← aspis_statement.pool_v1.format.pool_v1_tree_parent commitment zeroDigest
      .ok (core.result.Result.Ok a)) = _
    rw [he,bind_ok]

#print axioms canonical_loop
#print axioms canonical_check
#print axioms profile_canonical_check
#print axioms zero_canonical
#print axioms single_validate
#print axioms single_output_success
end AspisRefine.PoolHash2
end
