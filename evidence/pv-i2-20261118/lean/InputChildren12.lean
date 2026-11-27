import CompilerSelected12
import RecordsPair12
import TupleReturns7
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem array_index_known12 {α : Type} [Inhabited α] {n : Usize}
    (a : Aeneas.Std.Array α n) (i : Usize) x (hi : i.val < a.length)
    (hx : a[i.val]! = x) : Aeneas.Std.Array.index_usize a i = ok x := by
  obtain ⟨v,hv,_⟩ := spec_return7 _ _ (Array.index_usize_spec a i hi)
  have he : v=x := (index_read a i v hv).trans hx
  simpa only [he] using hv

theorem input_children12 (platform : I1.PlatformWord64) input w p d
    (pair : RecordsPair12 input w) (hd : input_leaf_r w p = ok d)
    (selected : d = if input.pair.selected_second then input.pair.pair_leaf.second_commitment else input.pair.pair_leaf.first_commitment) :
    ∃ left, children w p 4#usize = ok (left,w.pair_second) := by
  obtain ⟨second,bit,sib⟩ := pair
  let other := if input.pair.selected_second then input.pair.pair_leaf.first_commitment else input.pair.pair_leaf.second_commitment
  have hsib : Array.index_usize w.sibs 0#usize = ok other :=
    array_index_known12 w.sibs 0#usize other (by simp [Array.length]) (by simpa [other] using sib)
  have hbit : Array.index_usize w.bits 0#usize = ok (core.convert.num.FromU32Bool.from input.pair.selected_second) :=
    array_index_known12 w.bits 0#usize _ (by simp [Array.length]) (by simpa only [show (0#usize).val=0 from rfl] using bit)
  have boolean : bit_b w 0#usize = ok input.pair.selected_second := by
    unfold bit_b
    rw [hbit]
    cases input.pair.selected_second <;> simp [core.convert.num.FromU32Bool.from,bind_ok]
  have sub : Usize.wrapping_sub 4#usize 4#usize = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [wrap_sub_small platform 4#usize 4#usize (by decide)]
    rfl
  have cur0 : tree_cur_r w p 0#usize = input_leaf_r w p := by
    unfold tree_cur_r
    simp only [↓reduceIte]
  have child : children w p 4#usize =
      ok (if input.pair.selected_second then (other,d) else (d,other)) := by
    unfold children
    simp only [show 4#usize ≤ 4#usize from (by decide),show 4#usize ≤ 24#usize from (by decide),
      ↓reduceIte,lift,bind_ok,sub]
    rw [cur0,hd]
    simp only [bind_ok]
    rw [hsib]
    simp only [bind_ok]
    rw [boolean]
    simp only [bind_ok]
    cases hb : input.pair.selected_second <;> simp only [ordered_r,hb,Bool.false_eq_true,↓reduceIte]
  cases hb : input.pair.selected_second
  · refine ⟨d,?_⟩
    have oe : other=input.pair.pair_leaf.second_commitment := by simp only [other,hb,Bool.false_eq_true,↓reduceIte]
    simpa only [hb,Bool.false_eq_true,↓reduceIte,oe,second] using child
  · refine ⟨other,?_⟩
    have de : d=input.pair.pair_leaf.second_commitment := by simpa only [hb,↓reduceIte] using selected
    simpa only [hb,↓reduceIte,de,second] using child

#print axioms input_children12
end I2
