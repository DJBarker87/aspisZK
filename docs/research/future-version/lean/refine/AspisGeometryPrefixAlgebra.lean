import AspisGeometryPrefix

namespace AspisRefine
open AspisV8R15.ExactTowerBase

theorem geometry_prefix_product (xs : List M31Exact) (p : M31Exact) :
    (geometryPrefixes xs p).2 = p * xs.prod := by
  induction xs generalizing p with
  | nil => simp [geometryPrefixes]
  | cons x xs ih => simp [geometryPrefixes, ih, mul_assoc]

theorem geometry_prefix_length (xs : List M31Exact) (p : M31Exact) :
    (geometryPrefixes xs p).1.length = xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [geometryPrefixes, ih]

/-- Prefix i excludes x_i, as required by the backward pass. -/
theorem geometry_prefix_entry (xs : List M31Exact) (p : M31Exact) (i : Nat)
    (hi : i < xs.length) :
    (geometryPrefixes xs p).1[i]? = some (p * (xs.take i).prod) := by
  induction xs generalizing p i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [geometryPrefixes]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simpa [geometryPrefixes, List.take_succ_cons, mul_assoc] using ih (p*x) i hi'

theorem geometry_prod_ne_zero (xs : List M31Exact) (h : ∀ x ∈ xs, x ≠ 0) :
    xs.prod ≠ 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (h x (by simp)) (ih (by intro y hy; exact h y (by simp [hy])))

/-- The value written at index i in the Montgomery backward pass is the
per-element inverse whenever all denominators are nonzero. -/
theorem geometry_batch_inverse_entry (xs : List M31Exact) (i : Nat)
    (hi : i < xs.length) (hn : ∀ x ∈ xs, x ≠ 0) :
    (xs.prod)⁻¹ * (xs.drop (i+1)).prod * (xs.take i).prod = xs[i]⁻¹ := by
  have hp : (xs.take i).prod ≠ 0 := geometry_prod_ne_zero _ (by
    intro x hx; exact hn x (List.mem_of_mem_take hx))
  have hs : (xs.drop (i+1)).prod ≠ 0 := geometry_prod_ne_zero _ (by
    intro x hx; exact hn x (List.mem_of_mem_drop hx))
  have hx : xs[i] ≠ 0 := hn _ (List.getElem_mem hi)
  have he : xs.prod = (xs.take i).prod * xs[i] * (xs.drop (i+1)).prod := by
    have hd := List.take_append_drop i xs
    have ht := List.drop_eq_getElem_cons hi
    calc
      xs.prod = (xs.take i ++ xs.drop i).prod := congrArg List.prod hd.symm
      _ = _ := by rw [List.prod_append, ht, List.prod_cons]; ring
  rw [he]
  field_simp

#print axioms geometry_prefix_product
#print axioms geometry_prefix_length
#print axioms geometry_prefix_entry
#print axioms geometry_prod_ne_zero
#print axioms geometry_batch_inverse_entry
end AspisRefine
