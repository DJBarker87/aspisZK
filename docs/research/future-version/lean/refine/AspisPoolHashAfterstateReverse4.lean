import AspisPaymentResultAgreement
import AspisPoolHashFrontierIter4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisRefine.Pool AspisRefine.Payment.Codecs
open AspisRefine.PoolHash1 AspisRefine.PoolHash3

open AspisX2 aspis_statement.pool_v1.pair_terminal in
theorem pool_frontier_validation_next4 (a : Array (Array U32 8#usize) 20#usize)
    (i : Usize) (hi : i.val < 20)
    (h : validate_verified_afterstate_loop a i = .ok (.Ok ())) :
    aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      (a.val[i.val]'(by have := a.property; scalar_tac)) = .ok true ∧
    validate_verified_afterstate_loop a (Usize.wrapping_add i 1#usize) = .ok (.Ok ()) := by
  have hl : a.val.length = 20 := by have := a.property; scalar_tac
  have hindex : Array.index_usize a i = .ok (a.val[i.val]'(by omega)) := by
    simp [Array.index_usize,hl,hi]
  have hlen : Slice.len (Array.to_slice a) = 20#usize := by
    apply UScalar.val_eq_imp
    simp [Array.to_slice,Slice.len,Slice.length,hl]
  have hlt : i < 20#usize := by
    simpa only [UScalar.lt_equiv,UScalar.ofNatCore_val_eq] using hi
  unfold validate_verified_afterstate_loop at h
  rw [loop.eq_1] at h
  simp only [validate_verified_afterstate_loop.body,Aeneas.Std.lift,Aeneas.Std.bind_ok,
    hlen,hlt,ite_true,Aeneas.Std.bind_assoc] at h
  rw [hindex] at h
  simp only [Aeneas.Std.bind_ok] at h
  obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | false => simp at h
  | true =>
    simp only [ite_true,Aeneas.Std.lift,Aeneas.Std.bind_ok] at h
    refine ⟨hb,?_⟩
    unfold validate_verified_afterstate_loop
    simpa only [validate_verified_afterstate_loop.body,Aeneas.Std.lift,Aeneas.Std.bind_ok,hlen] using h

theorem afterstate_frontier_reverse4 (a : Array (Array U32 8#usize) 20#usize)
    (i : Usize) (hi : i.val ≤ 20)
    (h : AspisX2.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop a i = .ok (.Ok ())) :
    AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop a i = .ok (.Ok ()) := by
  have hl : a.val.length = 20 := by simp
  have hlen : Slice.len (Array.to_slice a) = 20#usize := by
    apply UScalar.eq_of_val_eq
    simp [Array.to_slice,Slice.len,hl]
  by_cases small : i.val < 20
  · have lt : i < 20#usize := by scalar_tac
    have read : Array.index_usize a i = .ok (frontierAt a ⟨i.val,small⟩) := by
      simp [Array.index_usize,frontierAt,hl,small]
    obtain ⟨canonical,rest⟩ := pool_frontier_validation_next4 a i small h
    have next := (frontier_indices i small).2.2.2
    have rest1 := afterstate_frontier_reverse4 a (Usize.wrapping_add i 1#usize) (by omega) rest
    have canonical1 := (tree_digest_agreement (frontierAt a ⟨i.val,small⟩)).symm.trans canonical
    have body : AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop.body a i =
        .ok (.cont (Usize.wrapping_add i 1#usize)) := by
      unfold AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop.body
      simp [lift,bind_ok,hlen,lt,small,read,canonical1,bind_tc_eq]
    unfold AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop
    rw [loop.eq_1,body,bind_ok]
    exact rest1
  · have lt : ¬ i < 20#usize := by scalar_tac
    unfold AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop
    rw [loop.eq_1]
    simp only [AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop.body,
      lift,bind_ok,hlen,lt,ite_false]
termination_by 20-i.val
decreasing_by
  have := (frontier_indices i small).2.2.2
  omega

theorem afterstate_validation_reverse4
    (a : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (h : AspisX2.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate
      (poolPoolV1PairVerifiedAfterstateV1 a) = .ok (.Ok ())) :
    AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate a = .ok (.Ok ()) := by
  unfold AspisX2.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate at h
  simp only [poolPoolV1PairVerifiedAfterstateV1] at h
  split at h
  · simp at h
  · rename_i nonzero
    obtain ⟨cap,hcap,h⟩ := bind_ok_inv _ _ _ h
    split at h
    · simp at h
    · rename_i bounded
      obtain ⟨b,hroot,h⟩ := bind_ok_inv _ _ _ h
      cases b with
      | false => simp at h
      | true =>
        simp only [ite_true] at h
        have scan := afterstate_frontier_reverse4 a.next_frontier 0#usize (by scalar_tac) h
        have root := (tree_digest_agreement a.next_root).symm.trans hroot
        have cap1 := pair_capacity_agreement.symm.trans hcap
        unfold AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate
        simp only [nonzero,ite_false,cap1,bind_ok,bounded,root,ite_true,scan]

#print axioms pool_frontier_validation_next4
#print axioms afterstate_frontier_reverse4
#print axioms afterstate_validation_reverse4
end AspisRefine.PoolHash4
