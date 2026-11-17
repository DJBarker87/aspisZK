import AspisPaymentFrontierCanonical
import AspisPaymentFrontierImage
import AspisPaymentCodecTypes

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std AspisRefine.Pool

/-- The two native tree-digest checks use the same symbolic loop action. -/
theorem tree_digest_agreement (a : Array U32 8#usize) :
    AspisX2.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical a =
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical a := by
  unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
    AspisX2.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop
    AspisX2.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop
  apply congrArg (fun step => loop step 0#usize)
  funext i
  unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop.body
    AspisX2.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop.body
    AspisX1.aspis_core.field.P AspisX2.aspis_core.field.P
  rfl

/-- Equal capacity computations, without evaluating a concrete power. -/
theorem pair_capacity_agreement :
    AspisX2.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY =
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY := by
  unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
    AspisX2.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
    AspisX2.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
  rfl

/-- A checked node at every bounded index suffices for the Pool's frontier validator. -/
theorem pool_frontier_validation_complete (a : Array (Array U32 8#usize) 20#usize)
    (hc : ∀ j : Fin 20, AspisX2.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      (frontierAt a j) = .ok true) (i : Usize) (hi : i.val ≤ 20) :
    AspisX2.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop a i = .ok (.Ok ()) := by
  have hl : a.val.length = 20 := by have := a.property; scalar_tac
  have hlen : Slice.len (Array.to_slice a) = 20#usize := by
    apply UScalar.val_eq_imp
    simp [Array.to_slice,Slice.len,Slice.length,hl]
  by_cases hlt : i.val < 20
  · have hlt' : i < 20#usize := by simpa only [UScalar.lt_equiv,UScalar.ofNatCore_val_eq] using hlt
    have hidx : Array.index_usize a i = .ok (frontierAt a ⟨i.val,hlt⟩) := by
      simp [Array.index_usize,frontierAt,hl,hlt]
    unfold AspisX2.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop
    rewrite [loop.eq_1]
    simp only [AspisX2.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop.body,
      Aeneas.Std.lift,Aeneas.Std.bind_ok,hlen,hlt',ite_true,hidx,hc ⟨i.val,hlt⟩]
    have hn := (frontier_indices i hlt).2.2.2
    have hnext := pool_frontier_validation_complete a hc
      (Usize.wrapping_add i 1#usize) (by omega)
    unfold AspisX2.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop at hnext
    simpa only [AspisX2.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop.body,
      Aeneas.Std.lift,Aeneas.Std.bind_ok,hlen] using hnext
  · have hlt' : ¬ i < 20#usize := by simpa only [UScalar.lt_equiv,UScalar.ofNatCore_val_eq] using hlt
    unfold AspisX2.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop
    rewrite [loop.eq_1]
    simp only [AspisX2.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop.body,
      Aeneas.Std.lift,Aeneas.Std.bind_ok,hlen,hlt',ite_false]
termination_by 20-i.val
decreasing_by
  have hn := (frontier_indices i hlt).2.2.2
  omega

/-- The source validator's success supplies every Pool-side afterstate check. -/
theorem afterstate_validation_transport
    (a : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (h : AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate a = .ok (.Ok ())) :
    AspisX2.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate
      (poolPoolV1PairVerifiedAfterstateV1 a) = .ok (.Ok ()) := by
  have hd := afterstate_validation_digests a h
  have hr := (tree_digest_agreement a.next_root).trans hd.1
  have hc : ∀ j : Fin 20, AspisX2.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      (frontierAt a.next_frontier j) = .ok true := by
    intro j
    exact (tree_digest_agreement _).trans (hd.2 j)
  have hf := pool_frontier_validation_complete a.next_frontier hc 0#usize (by scalar_tac)
  unfold AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate at h
  by_cases hz : a.next_pair_index = 0#u64
  · simp only [hz,ite_true] at h
    simp at h
  · simp only [hz,ite_false] at h
    obtain ⟨cap,hcap,h⟩ := bind_ok_inv _ _ _ h
    by_cases hgt : a.next_pair_index > cap
    · simp only [hgt,ite_true] at h
      simp at h
    · unfold AspisX2.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate
      simp only [poolPoolV1PairVerifiedAfterstateV1,hz,hgt,ite_false,
        pair_capacity_agreement,hcap,hr,hf,Aeneas.Std.bind_ok,ite_true]

#print axioms tree_digest_agreement
#print axioms pair_capacity_agreement
#print axioms pool_frontier_validation_complete
#print axioms afterstate_validation_transport
end AspisRefine.Payment.Codecs
