import AspisPaymentFrontierDecodeStep

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std AspisRefine.Pool AspisX2
open aspis_statement.pool_v1.pair_terminal
attribute [local irreducible] frontierImage frontierAt digestEncoderBytes

/-- The decoder fills its suffix while preserving the already reconstructed prefix. -/
theorem frontier_decode_suffix (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize)
    (hc : ∀ j : Fin 20, aspis_statement.pool_v1.payment_relation.digest_is_canonical
      (frontierAt a j) = .ok true)
    (state : Array (Array U32 8#usize) 20#usize) (i : Usize) (hi : i.val ≤ 20)
    (hp : ∀ j : Fin 20, j.val < i.val → state[j.val]! = a[j.val]!) :
    decode_afterstate_frontier_v1_loop (Array.to_slice (frontierImage a bytes)) state i =
      .ok (.Ok a) := by
  have hs : state.val.length = 20 := by have := state.property; scalar_tac
  have ha : a.val.length = 20 := by have := a.property; scalar_tac
  by_cases hlt : i.val < 20
  · have hn := (frontier_indices i hlt).2.2.2
    unfold decode_afterstate_frontier_v1_loop
    rewrite [loop.eq_1]
    dsimp only
    rewrite [frontier_decode_step a bytes state i hlt (hc ⟨i.val,hlt⟩)]
    simp only [Aeneas.Std.bind_ok]
    change decode_afterstate_frontier_v1_loop (Array.to_slice (frontierImage a bytes))
      (Aeneas.Std.Array.set state i (frontierAt a ⟨i.val,hlt⟩))
      (Usize.wrapping_add i 1#usize) = _
    apply frontier_decode_suffix a bytes hc _ _ (by omega)
    intro j hj
    by_cases he : i.val = j.val
    · rewrite [Array.getElem!_Nat_set_eq _ _ _ _ ⟨he,by change j.val < state.val.length; omega⟩]
      unfold frontierAt
      simp only [Array.getElem!_Nat_eq]
      have hja : j.val < a.val.length := by omega
      simpa only [he,getElem!_pos,hja]
    · rewrite [Array.getElem!_Nat_set_ne _ _ _ _ he]
      exact hp j (by omega)
  · have heq : state = a := by
      apply Aeneas.Std.Array.ext
      apply List.ext_getElem
      · rw [hs,ha]
      · intro j hj hj2
        have he := hp ⟨j,by omega⟩ (by omega)
        simpa only [Array.getElem!_Nat_eq,getElem!_pos,hj,hj2] using he
    subst state
    have hfalse : ¬ i < aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH := by
      simpa only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH,
        UScalar.lt_equiv,UScalar.ofNatCore_val_eq] using hlt
    unfold decode_afterstate_frontier_v1_loop
    rewrite [loop.eq_1]
    simp only [decode_afterstate_frontier_v1_loop.body,hfalse,ite_false,Aeneas.Std.bind_ok]
termination_by 20-i.val
decreasing_by
  have hn := (frontier_indices i hlt).2.2.2
  omega

/-- All twenty digests are recovered, independently of the decoder's zero seed. -/
theorem frontier_decode_image (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize)
    (hc : ∀ j : Fin 20, aspis_statement.pool_v1.payment_relation.digest_is_canonical
      (frontierAt a j) = .ok true) :
    decode_afterstate_frontier_v1 (Array.to_slice (frontierImage a bytes)) = .ok (.Ok a) := by
  unfold decode_afterstate_frontier_v1
  apply frontier_decode_suffix a bytes hc _ 0#usize (by scalar_tac)
  intro j hj
  simp only [UScalar.ofNatCore_val_eq] at hj
  omega

#print axioms frontier_decode_suffix
#print axioms frontier_decode_image
end AspisRefine.Payment.Codecs
