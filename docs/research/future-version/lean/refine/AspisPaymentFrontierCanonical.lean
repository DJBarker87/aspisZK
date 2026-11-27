import AspisPaymentFrontierStep
import AspisPaymentDigestAgreement
import Mathlib.Tactic.FinCases

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std AspisX1 AspisRefine.Pool
open aspis_statement.pool_v1.pair_terminal

/-- One successful native frontier-validation step checks this node and
continues to the next bounded index. -/
theorem frontier_validation_next (a : Array (Array U32 8#usize) 20#usize)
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

#print axioms frontier_validation_next

/-- Every node is checked on successful native frontier validation. -/
theorem frontier_validation_all (a : Array (Array U32 8#usize) 20#usize)
    (h : validate_verified_afterstate_loop a 0#usize = .ok (.Ok ())) :
    ∀ i : Fin 20, aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      (a.val[i.val]'(by have := a.property; scalar_tac)) = .ok true := by
  obtain ⟨h0,h⟩ := frontier_validation_next a 0#usize (by scalar_tac) h
  rw [usize_add_eq 0#usize 1#usize 1#usize (by scalar_tac)] at h
  obtain ⟨h1,h⟩ := frontier_validation_next a 1#usize (by scalar_tac) h
  rw [usize_add_eq 1#usize 1#usize 2#usize (by scalar_tac)] at h
  obtain ⟨h2,h⟩ := frontier_validation_next a 2#usize (by scalar_tac) h
  rw [usize_add_eq 2#usize 1#usize 3#usize (by scalar_tac)] at h
  obtain ⟨h3,h⟩ := frontier_validation_next a 3#usize (by scalar_tac) h
  rw [usize_add_eq 3#usize 1#usize 4#usize (by scalar_tac)] at h
  obtain ⟨h4,h⟩ := frontier_validation_next a 4#usize (by scalar_tac) h
  rw [usize_add_eq 4#usize 1#usize 5#usize (by scalar_tac)] at h
  obtain ⟨h5,h⟩ := frontier_validation_next a 5#usize (by scalar_tac) h
  rw [usize_add_eq 5#usize 1#usize 6#usize (by scalar_tac)] at h
  obtain ⟨h6,h⟩ := frontier_validation_next a 6#usize (by scalar_tac) h
  rw [usize_add_eq 6#usize 1#usize 7#usize (by scalar_tac)] at h
  obtain ⟨h7,h⟩ := frontier_validation_next a 7#usize (by scalar_tac) h
  rw [usize_add_eq 7#usize 1#usize 8#usize (by scalar_tac)] at h
  obtain ⟨h8,h⟩ := frontier_validation_next a 8#usize (by scalar_tac) h
  rw [usize_add_eq 8#usize 1#usize 9#usize (by scalar_tac)] at h
  obtain ⟨h9,h⟩ := frontier_validation_next a 9#usize (by scalar_tac) h
  rw [usize_add_eq 9#usize 1#usize 10#usize (by scalar_tac)] at h
  obtain ⟨h10,h⟩ := frontier_validation_next a 10#usize (by scalar_tac) h
  rw [usize_add_eq 10#usize 1#usize 11#usize (by scalar_tac)] at h
  obtain ⟨h11,h⟩ := frontier_validation_next a 11#usize (by scalar_tac) h
  rw [usize_add_eq 11#usize 1#usize 12#usize (by scalar_tac)] at h
  obtain ⟨h12,h⟩ := frontier_validation_next a 12#usize (by scalar_tac) h
  rw [usize_add_eq 12#usize 1#usize 13#usize (by scalar_tac)] at h
  obtain ⟨h13,h⟩ := frontier_validation_next a 13#usize (by scalar_tac) h
  rw [usize_add_eq 13#usize 1#usize 14#usize (by scalar_tac)] at h
  obtain ⟨h14,h⟩ := frontier_validation_next a 14#usize (by scalar_tac) h
  rw [usize_add_eq 14#usize 1#usize 15#usize (by scalar_tac)] at h
  obtain ⟨h15,h⟩ := frontier_validation_next a 15#usize (by scalar_tac) h
  rw [usize_add_eq 15#usize 1#usize 16#usize (by scalar_tac)] at h
  obtain ⟨h16,h⟩ := frontier_validation_next a 16#usize (by scalar_tac) h
  rw [usize_add_eq 16#usize 1#usize 17#usize (by scalar_tac)] at h
  obtain ⟨h17,h⟩ := frontier_validation_next a 17#usize (by scalar_tac) h
  rw [usize_add_eq 17#usize 1#usize 18#usize (by scalar_tac)] at h
  obtain ⟨h18,h⟩ := frontier_validation_next a 18#usize (by scalar_tac) h
  rw [usize_add_eq 18#usize 1#usize 19#usize (by scalar_tac)] at h
  obtain ⟨h19,h⟩ := frontier_validation_next a 19#usize (by scalar_tac) h
  rw [usize_add_eq 19#usize 1#usize 20#usize (by scalar_tac)] at h
  intro i
  fin_cases i <;> assumption

#print axioms frontier_validation_all
/-- Successful native afterstate validation checks the root and every frontier node. -/
theorem afterstate_validation_digests (a : PoolV1PairVerifiedAfterstateV1)
    (h : validate_verified_afterstate a = .ok (.Ok ())) :
    aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical a.next_root = .ok true ∧
    ∀ i : Fin 20, aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      (a.next_frontier.val[i.val]'(by have := a.next_frontier.property; scalar_tac)) = .ok true := by
  unfold validate_verified_afterstate at h
  split at h
  · simp at h
  · obtain ⟨capacity,hcapacity,h⟩ := bind_ok_inv _ _ _ h
    split at h
    · simp at h
    · obtain ⟨b,hroot,h⟩ := bind_ok_inv _ _ _ h
      cases b with
      | false => simp at h
      | true =>
        simp only [ite_true] at h
        exact ⟨hroot,frontier_validation_all a.next_frontier h⟩

#print axioms afterstate_validation_digests
end AspisRefine.Payment.Codecs
