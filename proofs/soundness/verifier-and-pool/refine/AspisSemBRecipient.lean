import AspisSemBRecipientStep
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

theorem semB_recipient_loop (high : aspis_core.field.QM31)
    (opened : Array aspis_core.field.QM31 16#usize) (expected : Array aspis_core.field.M31 8#usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (a : Array aspis_core.field.QM31 2#usize)
    (g : Usize) (hp : PreparedInv p high)
    (co : ∀ j, CanonQM31 (arrayAt opened j)) (ce : ∀ j, CanonM31 (arrayAt expected j))
    (ca : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ out, optional_recipient_packed_selector_tensor_loop opened expected p a g=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=if g.val≤j.val then
        semBDigestCell high opened expected ⟨j.val,by have := j.isLt; scalar_tac⟩
        else absQM31 (arrayAt a j)) := by
  by_cases hg : g.val<2
  · obtain ⟨b,hb,cb,eb⟩ := semB_recipient_step high opened expected p a g hg hp co ce ca
    let next := Usize.wrapping_add g 1#usize
    have en : next.val=g.val+1 := semB_add g 1#usize (by scalar_tac)
    obtain ⟨out,ho,cout,eo⟩ := semB_recipient_loop high opened expected p b next hp co ce cb
    refine ⟨out,?_,cout,?_⟩
    · unfold optional_recipient_packed_selector_tensor_loop
      rw [loop.eq_1]
      simp only [hb,bind_ok]
      exact ho
    · intro j
      rw [eo,eb,en]
      by_cases he : g.val+1≤j.val
      · simp only [if_pos he,if_pos (by omega : g.val≤j.val)]
      · rw [if_neg he]
        by_cases hj : j.val=g.val
        · rw [if_pos hj,if_pos (by omega : g.val≤j.val)]
          congr 1
          apply Fin.ext
          exact hj.symm
        · rw [if_neg hj,if_neg (by omega : ¬g.val≤j.val)]
  · refine ⟨a,?_,ca,?_⟩
    · have div2 : UScalar.div aspis_statement.poseidon2.DIGEST_ELEMS 4#usize=.ok 2#usize := by
        obtain ⟨v,hv,ev⟩ := UScalar.div_spec aspis_statement.poseidon2.DIGEST_ELEMS
          (y:=4#usize) (by scalar_tac)
        have e : v=2#usize := by
          apply UScalar.val_eq_imp
          simpa [aspis_statement.poseidon2.DIGEST_ELEMS] using ev
        simpa only [e,HDiv.hDiv] using hv
      unfold optional_recipient_packed_selector_tensor_loop
      rw [loop.eq_1]
      simp only [optional_recipient_packed_selector_tensor_loop.body,HDiv.hDiv,div2,bind_ok,
        show ¬g<2#usize from hg,ite_false]
    · intro j
      rw [if_neg (by have hj : j.val<2 := j.isLt; omega)]
termination_by 2-g.val
decreasing_by rw [en]; omega

/-- Presence, rather than variant, controls the recipient contribution.
All canonical Option inputs succeed; the absent branch returns two zeros. -/
theorem SemBFact_optional_recipient_packed_selector_tensor
    (recipient : Option (Array aspis_core.field.M31 8#usize))
    (opened : Array aspis_core.field.QM31 16#usize) (high : aspis_core.field.QM31)
    (ch : CanonQM31 high) (co : ∀ j, CanonQM31 (arrayAt opened j))
    (ce : ∀ expected, recipient=some expected → ∀ j, CanonM31 (arrayAt expected j)) :
    ∃ out, optional_recipient_packed_selector_tensor recipient opened high=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 2, absQM31 (arrayAt out j)=match recipient with
        | none => 0
        | some expected => semBDigestCell high opened expected j) := by
  cases recipient with
  | none =>
    refine ⟨Array.repeat 2#usize aspis_core.field.QM31.ZERO,rfl,?_,?_⟩
    · intro j
      simpa only [arrayAt,Array.repeat,Array.from_val,List.getElem_replicate] using qm31_zero_canon
    · intro j
      simp only [arrayAt,Array.repeat,Array.from_val,List.getElem_replicate,absQM31_zero]
  | some expected =>
    obtain ⟨p,hp,cp⟩ := prepared_new_invariant high ch
    have ca (j : Fin (2#usize).val) : CanonQM31 (arrayAt
        (Array.repeat 2#usize aspis_core.field.QM31.ZERO) j) := by
      simpa only [arrayAt,Array.repeat,Array.from_val,List.getElem_replicate] using qm31_zero_canon
    obtain ⟨out,ho,cout,eo⟩ := semB_recipient_loop high opened expected p _ 0#usize cp co (ce expected rfl) ca
    refine ⟨out,?_,cout,?_⟩
    · simp only [optional_recipient_packed_selector_tensor,hp,bind_ok,ho]
    · intro j
      simpa only [arrayAt,semBDigestCell,show (0#usize).val=0 from by scalar_tac,if_pos (Nat.zero_le _)] using
        eo ⟨j.val,by have := j.isLt; scalar_tac⟩

#print axioms semB_recipient_loop
#print axioms SemBFact_optional_recipient_packed_selector_tensor
end AspisRefine.Semantic
