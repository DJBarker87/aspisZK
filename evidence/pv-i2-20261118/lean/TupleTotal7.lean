import TupleAttach7
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_forest_trace
local instance : Inhabited aspis_statement.pool_v1.pair_trace.PoolV1PairTupleLimbV1 := ⟨.Zero⟩
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem tuple_value_exists7 (platform : I1.PlatformWord64) trace tuple
    (hlimb : ∀ i : Usize, i.val < 16 → ∃ x,
      tuple_limb_value trace tuple.limbs[i.val]! = ok x) :
    ∃ out, tuple_value trace tuple = ok out := by
  have total : tuple_value trace tuple ⦃ _ => True ⦄ := by
    unfold tuple_value tuple_value_loop
    apply loop.spec_decr_nat (fun s => 16-s.2.val) (fun s => s.2.val ≤ 16)
    · rintro ⟨values,i⟩ hi
      dsimp only at hi ⊢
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
        obtain ⟨x,hx⟩ := hlimb i ib
        rw [eq,hx]
        simp only [bind_ok]
        apply spec_bind (Array.update_spec values i x (by simpa [Array.length] using ib))
        intro next _
        simp only [lift,bind_ok,spec_ok]
        have step := wrap_add_small platform i 1#usize (by simp; omega)
        change (i.wrapping_add 1#usize).val = i.val+1 at step
        constructor <;> rw [step] <;> omega
      · simp only [hlt,↓reduceIte,spec_ok]
    · simp
  obtain ⟨out,hout,_⟩ := spec_return7 _ _ total
  exact ⟨out,hout⟩

theorem tuple_cells_value_exists7 (platform : I1.PlatformWord64) (c : I1.Compilation)
    (hcan : I1.CanonicalCompilation c) (row start : Usize) tweak tuple
    (hr : row.val < 1024) (hs : start.val ≤ 8)
    (h : aspis_statement.pool_v1.pair_forest_trace.tuple_cells row start 8#usize tweak = ok tuple) :
    ∃ out, tuple_value c.trace tuple = ok out :=
  tuple_value_exists7 platform c.trace tuple
    (tuple_cells_limb_returns7 platform c hcan row start tweak tuple hr hs h)

#print axioms tuple_value_exists7
#print axioms tuple_cells_value_exists7
end I2
