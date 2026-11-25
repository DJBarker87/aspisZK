import CanonicalSource7
import TuplePadding6
namespace I2
open Aeneas.Data.Coinductive
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_forest_trace
local instance : Inhabited aspis_statement.pool_v1.pair_trace.PoolV1PairTupleLimbV1 := ⟨.Zero⟩
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

unseal Result

theorem spec_return7 {α : Type} (m : Result α) (post : α → Prop)
    (h : m ⦃ post ⦄) : ∃ x, m = ok x ∧ post x := by
  cases m with
  | ret x => exact ⟨x,rfl,(spec_ok x).mp h⟩
  | div => simp at h
  | vis eff k => simp at h

theorem tuple_value_returns7 (platform : I1.PlatformWord64) trace tuple
    (value : Nat → aspis_core.field.M31)
    (hlimb : ∀ i : Usize, i.val < 16 →
      tuple_limb_value trace tuple.limbs[i.val]! = ok (value i.val)) :
    ∃ out, tuple_value trace tuple = ok out ∧ ∀ k, k < 16 → out[k]! = value k := by
  have total : tuple_value trace tuple ⦃ out => ∀ k, k < 16 → out[k]! = value k ⦄ := by
    unfold tuple_value tuple_value_loop
    apply loop.spec_decr_nat (fun s => 16-s.2.val)
      (fun s => s.2.val ≤ 16 ∧ ∀ k, k < s.2.val → s.1[k]! = value k)
    · rintro ⟨values,i⟩ ⟨hi,old⟩
      dsimp only at hi old ⊢
      unfold tuple_value_loop.body
      by_cases hlt : i < 16#usize
      · have ib : i.val < 16 := hlt
        simp only [hlt,↓reduceIte]
        apply spec_bind (Array.index_usize_spec tuple.limbs i (by simpa [Array.length] using ib))
        intro limb hread
        have eq : limb = tuple.limbs[i.val]! := by
          rw [Array.getElem!_Nat_eq]
          have b : i.val < tuple.limbs.val.length := by simpa [Array.length] using ib
          rw [List.getElem!_of_getElem? (List.getElem?_eq_getElem b)]
          exact hread
        rw [eq,hlimb i ib]
        simp only [bind_ok]
        obtain ⟨next,hnext,_⟩ := spec_return7 _ _ (Array.update_spec values i (value i.val) (by simpa [Array.length] using ib))
        rw [hnext]
        simp only [lift,bind_ok,spec_ok]
        have step := wrap_add_small platform i 1#usize (by simp; omega)
        change (i.wrapping_add 1#usize).val = i.val+1 at step
        refine ⟨⟨by rw [step]; omega,?_⟩,by rw [step]; omega⟩
        intro k hk
        rw [step] at hk
        by_cases he : k = i.val
        · subst k
          have written := update_read_written values next i (value i.val) (by simpa [Array.length] using ib) hnext
          exact written
        · exact (update_read_frame values next i (value i.val) k (by omega) hnext).trans (old k (by omega))
      · simp only [hlt,↓reduceIte,spec_ok]
        intro k hk
        exact old k (by change ¬i.val < 16 at hlt; omega)
    · exact ⟨by simp,by intro k hk; simp at hk⟩
  exact spec_return7 _ _ total

#print axioms tuple_value_returns7
end I2
