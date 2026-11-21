import AspisPoolHashAfterstateReverse4
import AspisPoolHashWithdrawalRequest4

set_option autoImplicit false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment.Codecs
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3

theorem snapshot_frontier_valid4 (a : Array (Array U32 8#usize) 20#usize)
    (hc : ∀ j : Fin 20, AspisX2.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      (frontierAt a j) = .ok true) (i : Usize) (hi : i.val ≤ 20) :
    aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop a i = .ok (.Ok ()) := by
  have hl : a.val.length = 20 := by have := a.property; scalar_tac
  have hlen : Slice.len (Array.to_slice a) = 20#usize := by
    apply UScalar.val_eq_imp
    simp [Array.to_slice,Slice.len,Slice.length,hl]
  by_cases hlt : i.val < 20
  · have hlt' : i < 20#usize := by simpa only [UScalar.lt_equiv,UScalar.ofNatCore_val_eq] using hlt
    have hidx : Array.index_usize a i = .ok (frontierAt a ⟨i.val,hlt⟩) := by
      simp [Array.index_usize,frontierAt,hl,hlt]
    unfold aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop
    rewrite [loop.eq_1]
    simp only [aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop.body,
      Aeneas.Std.lift,Aeneas.Std.bind_ok,hlen,hlt',ite_true,hidx,hc ⟨i.val,hlt⟩]
    have hn := (frontier_indices i hlt).2.2.2
    have hnext := snapshot_frontier_valid4 a hc
      (Usize.wrapping_add i 1#usize) (by omega)
    unfold aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop at hnext
    simpa only [aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop.body,
      Aeneas.Std.lift,Aeneas.Std.bind_ok,hlen] using hnext
  · have hlt' : ¬ i < 20#usize := by simpa only [UScalar.lt_equiv,UScalar.ofNatCore_val_eq] using hlt
    unfold aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop
    rewrite [loop.eq_1]
    simp only [aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop.body,
      Aeneas.Std.lift,Aeneas.Std.bind_ok,hlen,hlt',ite_false]
termination_by 20-i.val
decreasing_by
  have hn := (frontier_indices i hlt).2.2.2
  omega


theorem canonical_frontier_checks4 (f : Frontier12) (canonical : CanonicalNodes12 f) :
    ∀ j : Fin 20, aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical (frontierAt f j) = .ok true := by
  intro j
  apply profile_canonical_check
  apply canonical
  unfold frontierAt
  exact List.getElem_mem _

theorem afterstate_valid4 (a : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (positive : 0 < a.next_pair_index.val) (bound : a.next_pair_index.val ≤ 1048576)
    (root : CanonicalWords11 a.next_root) (nodes : CanonicalNodes12 a.next_frontier) :
    aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate a = .ok (.Ok ()) := by
  have scan := pool_frontier_validation_complete a.next_frontier (canonical_frontier_checks4 _ nodes) 0#usize (by scalar_tac)
  have nonzero : a.next_pair_index ≠ 0#u64 := by scalar_tac
  have bounded : ¬a.next_pair_index > 1048576#u64 := by scalar_tac
  unfold aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate
  simp only [nonzero,ite_false,pair_capacity_value3,bind_ok,bounded,
    profile_canonical_check _ root,ite_true,scan]

theorem afterstate_encode_success4 (a : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (valid : aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate a = .ok (.Ok ())) :
    ∃ image : Array U8 688#usize,
      aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1 a = .ok (.Ok image) := by
  let native : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1 :=
    ⟨a.next_pair_index,a.next_root,a.next_frontier⟩
  have covered : poolPoolV1PairVerifiedAfterstateV1 native = a := by cases a; rfl
  have valid2 : aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate (poolPoolV1PairVerifiedAfterstateV1 native) = .ok (.Ok ()) := by
    simpa only [covered] using valid
  have encoded := afterstate_encode_transport native (afterstate_validation_reverse4 native valid2)
  exact ⟨_,by simpa only [covered] using encoded⟩

theorem snapshot_valid4 (s : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (pool : s.pool.val ≠ List.replicate 32 0#u8) (deployment : s.deployment_domain.val ≠ List.replicate 32 0#u8)
    (sequence : s.sequence = s.next_pair_index) (bound : s.next_pair_index.val < 1048576)
    (root : CanonicalWords11 s.current_root) (nodes : CanonicalNodes12 s.frontier) :
    aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1 s = .ok (.Ok ()) := by
  have scan := snapshot_frontier_valid4 s.frontier (canonical_frontier_checks4 _ nodes) 0#usize (by scalar_tac)
  have bounded : ¬s.next_pair_index ≥ 1048576#u64 := by scalar_tac
  unfold aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1
  simp only [nonzero_compare3 _ pool,nonzero_compare3 _ deployment,bind_ok,Bool.false_eq_true,
    ite_false,sequence,bne_self_eq_false,pair_capacity_value3,bounded,profile_canonical_check _ root,
    ite_true,scan]

#print axioms snapshot_frontier_valid4
#print axioms canonical_frontier_checks4
#print axioms afterstate_valid4
#print axioms afterstate_encode_success4
#print axioms snapshot_valid4
end AspisRefine.PoolHash4
