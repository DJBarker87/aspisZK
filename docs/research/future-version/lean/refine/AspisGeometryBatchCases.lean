import AspisGeometryBatch

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

theorem geometry_prod_zero_of_mem (xs : List M31Exact) (hz : (0 : M31Exact) ∈ xs) :
    xs.prod = 0 := by
  induction xs with
  | nil => simp at hz
  | cons x xs ih =>
    simp only [List.mem_cons] at hz
    rcases hz with hx | hx
    · rw [List.prod_cons, ← hx, zero_mul]
    · rw [List.prod_cons, ih hx, mul_zero]

/-- The other branch of the partial batch operation: a zero denominator
makes the actual emitted product inversion abort with assertionFailure.
for_range guards against this before calling the batch helper. -/
theorem geometry_batch_zero_aborts (flat : Slice aspis_core.field.M31)
    (cf : ∀ x ∈ flat.val, CanonM31 x)
    (hz : ∃ x ∈ flat.val, absM31 x = 0) :
    (do
      let (prefixes,product) ← aspis_r1_cost_probe.verifier.batch_prefix_products flat
      aspis_r1_cost_probe.verifier.batch_suffix_inverses flat
        (alloc.vec.Vec.deref prefixes) product) = Result.fail .assertionFailure := by
  obtain ⟨prefixes,product,hp,cp,cpp,ep⟩ := geometry_prefix_products_refines flat cf
  have he := congrArg Prod.snd ep
  have hzprod : absM31 product = 0 := by
    rw [geometry_prefix_product, one_mul] at he
    change absM31 product = (flat.val.map absM31).prod at he
    rw [he]
    apply geometry_prod_zero_of_mem
    obtain ⟨x,hx,ex⟩ := hz
    exact List.mem_map.mpr ⟨x,hx,ex⟩
  have hzero : product = aspis_core.field.M31.ZERO :=
    absM31_injective_on product _ cp m31_zero_canon (by rw [hzprod, absM31_zero])
  have hi : aspis_core.field.M31.inv product = Result.fail .assertionFailure := by
    rw [hzero, m31_inv_zero_fails]
  have hrun : aspis_r1_cost_probe.verifier.batch_suffix_inverses flat
      (alloc.vec.Vec.deref prefixes) product = Result.fail .assertionFailure := by
    simp only [aspis_r1_cost_probe.verifier.batch_suffix_inverses, hi, bind_fail]
  rw [hp, bind_ok]
  exact hrun

#print axioms geometry_prod_zero_of_mem
#print axioms geometry_batch_zero_aborts
end AspisRefine
