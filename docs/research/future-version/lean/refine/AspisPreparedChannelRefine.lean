import AspisChannelAccumulateRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- The representation invariant determines a unique prepared state for x. -/
theorem prepared_invariant_unique (p q : aspis_core.field.PreparedQm31Multiplier)
    (x : aspis_core.field.QM31) (hp : PreparedInv p x) (hq : PreparedInv q x) : p = q := by
  obtain ⟨_,s0,s1,a,b,s2,cs0,cs1,ca,cb,cs2,es0,es1,ea,eb,es2,ep⟩ := hp
  obtain ⟨_,t0,t1,c,d,t2,ct0,ct1,cc,cd,ct2,et0,et1,ec,ed,et2,eq⟩ := hq
  have h0 := absM31_injective_on s0 t0 cs0 ct0 (es0.trans et0.symm)
  have h1 := absM31_injective_on s1 t1 cs1 ct1 (es1.trans et1.symm)
  have ha := absM31_injective_on a c ca cc (ea.trans ec.symm)
  have hb := absM31_injective_on b d cb cd (eb.trans ed.symm)
  have h2 := absM31_injective_on s2 t2 cs2 ct2 (by simpa only [ha,hb,et2] using es2)
  cases p
  cases q
  simp_all

/-- Every arbitrary state satisfying the invariant is the result of new.
This is a proved consequence of canonical residue injectivity. -/
theorem prepared_invariant_new (p : aspis_core.field.PreparedQm31Multiplier)
    (x : aspis_core.field.QM31) (hp : PreparedInv p x) :
    aspis_core.field.PreparedQm31Multiplier.new x = Result.ok p := by
  obtain ⟨q,hq,cq⟩ := prepared_new_invariant x hp.1
  exact (prepared_invariant_unique q p x cq hp) ▸ hq

/-- new establishes the invariant for its actual returned value. -/
theorem prepared_new_establishes (p : aspis_core.field.PreparedQm31Multiplier)
    (x : aspis_core.field.QM31) (hx : CanonQM31 x)
    (h : aspis_core.field.PreparedQm31Multiplier.new x = Result.ok p) : PreparedInv p x := by
  obtain ⟨q,hq,cq⟩ := prepared_new_invariant x hx
  have he : q = p := Result.ok_injective (hq.symm.trans h)
  exact he ▸ cq

/-- Prepared channel loops use exactly the same pointwise wrapping update.
No arithmetic property of a prepared state is assumed in this source identity. -/
theorem prepared_channel_loop_eq
    (left : Array aspis_core.field.PreparedQm31Multiplier 3#usize) (index : Usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (hi : Array.index_usize left index = Result.ok p)
    (iter : core.ops.range.Range Usize) (sums : Array (Array U64 3#usize) 3#usize)
    (right : Array (Array aspis_core.field.M31 3#usize) 3#usize) (component : Usize) :
    aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0 iter left sums index right component =
      aspis_core.field.qm31_accumulate_product_channels_loop0_loop0 iter sums p.components right component := by
  unfold aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0
    aspis_core.field.qm31_accumulate_product_channels_loop0_loop0
  congr 1
  funext state
  rcases state with ⟨iter,sums⟩
  simp [aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0.body,
    aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body, hi]

theorem prepared_channel_sweep_eq
    (left : Array aspis_core.field.PreparedQm31Multiplier 3#usize) (index : Usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (hi : Array.index_usize left index = Result.ok p)
    (iter : core.ops.range.Range Usize) (sums : Array (Array U64 3#usize) 3#usize)
    (right : Array (Array aspis_core.field.M31 3#usize) 3#usize) :
    aspis_core.field.qm31_sum_products3_prepared_loop0_loop0 iter left sums index right =
      aspis_core.field.qm31_accumulate_product_channels_loop0 iter sums p.components right := by
  unfold aspis_core.field.qm31_sum_products3_prepared_loop0_loop0
    aspis_core.field.qm31_accumulate_product_channels_loop0
  congr 1
  funext state
  rcases state with ⟨iter,sums⟩
  simp [aspis_core.field.qm31_sum_products3_prepared_loop0_loop0.body,
    aspis_core.field.qm31_accumulate_product_channels_loop0.body,
    prepared_channel_loop_eq left index p hi]

#print axioms prepared_invariant_unique
#print axioms prepared_invariant_new
#print axioms prepared_new_establishes
#print axioms prepared_channel_loop_eq
#print axioms prepared_channel_sweep_eq
end AspisRefine
