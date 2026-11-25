import NativeRegistry6
import CopyCellReadback
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem div_read (a b q : Usize) (hb : b.val ≠ 0) (h : a / b = ok q) :
    q.val = a.val / b.val := by
  obtain ⟨v,hv,vv,_⟩ := UScalar.div_bv_spec a (y := b) hb
  have eq := Result.ok_injective (hv.symm.trans h)
  simpa only [eq] using vv

theorem rem_read (a b r : Usize) (hb : b.val ≠ 0) (h : a % b = ok r) :
    r.val = a.val % b.val := by
  have spec := UScalar.rem_spec a (y := b) hb
  rw [h] at spec
  exact (Aeneas.Std.WP.spec_ok r).mp spec

theorem vec_index_read {α : Type} [Inhabited α] (v : alloc.vec.Vec α) i x
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    i.val < v.val.length ∧ x = v.val[i.val]! := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i y he
    change v.val[i.val]? = some y at he
    have bound : i.val < v.val.length := by
      by_contra hn
      have none : v.val[i.val]? = none := List.getElem?_eq_none (by omega)
      rw [none] at he
      contradiction
    exact ⟨bound, (Result.ok_injective h).symm.trans (List.getElem!_of_getElem? he).symm⟩

#print axioms div_read
#print axioms rem_read
#print axioms vec_index_read
end I2
