import AspisQM31InverseRefine

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisWideTower

/-- Canonicalization is total on raw u32 representatives, preserving residues. -/
theorem wide_canonical_limb (x : aspis_core.field.M31) :
    ∃ z, x % aspis_core.field.P = Result.ok z ∧ CanonM31 z ∧ absM31 z = absM31 x := by
  let z : U32 := ⟨BitVec.umod x.bv aspis_core.field.P.bv⟩
  have hz : x % aspis_core.field.P = Result.ok z := by
    change UScalar.rem x aspis_core.field.P = _
    simp [UScalar.rem, emitted_P_val, P, z]
  have hv : z.val = x.val % aspis_core.field.P.val := by
    have hs := U32.rem_spec x (y := aspis_core.field.P) (by rw [emitted_P_val]; decide)
    simpa only [hz, WP.spec_ok] using hs
  refine ⟨z, hz, ?_, ?_⟩
  · change z.val < P
    rw [hv, emitted_P_val]
    exact Nat.mod_lt _ (by decide)
  · simp [absM31, hv, emitted_P_val, ZMod.natCast_mod]

theorem wide_canonical_qm31 (x : aspis_core.field.QM31) :
    ∃ z, aspis_core.field.wide_exact.canonical_qm31 x = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x := by
  obtain ⟨a, ha, ca, ea⟩ := wide_canonical_limb x.c0.a
  obtain ⟨b, hb, cb, eb⟩ := wide_canonical_limb x.c0.b
  obtain ⟨c, hc, cc, ec⟩ := wide_canonical_limb x.c1.a
  obtain ⟨d, hd, cd, ed⟩ := wide_canonical_limb x.c1.b
  refine ⟨⟨⟨a,b⟩,⟨c,d⟩⟩, ?_, ⟨⟨ca,cb⟩,⟨cc,cd⟩⟩, ?_⟩
  · simp only [aspis_core.field.wide_exact.canonical_qm31,
      aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call,
      ha, hb, hc, hd, bind_ok]
  · ext <;> simp [absQM31, absCM31, ea, eb, ec, ed]

theorem wide_new_refines (a b : aspis_core.field.QM31) :
    ∃ z, aspis_core.field.wide_exact.WideExact.new a b = Result.ok z ∧
      CanonE z ∧ absE z = (⟨absQM31 a, absQM31 b⟩ : WideExact) := by
  obtain ⟨c, hc, cc, ec⟩ := wide_canonical_qm31 a
  obtain ⟨d, hd, cd, ed⟩ := wide_canonical_qm31 b
  refine ⟨⟨c,d⟩, ?_, ⟨cc,cd⟩, ?_⟩
  · simp only [aspis_core.field.wide_exact.WideExact.new, hc, hd, bind_ok]
  · simp [absE, ec, ed]

theorem wide_from_qm31_refines (x : aspis_core.field.QM31) :
    ∃ z, aspis_core.field.wide_exact.WideExact.from_qm31 x = Result.ok z ∧
      CanonE z ∧ absE z = algebraMap QM31Exact WideExact (absQM31 x) := by
  obtain ⟨a, ha, ca, ea⟩ := wide_canonical_qm31 x
  refine ⟨⟨a,aspis_core.field.QM31.ZERO⟩, ?_, ⟨ca,qm31_zero_canon⟩, ?_⟩
  · simp only [aspis_core.field.wide_exact.WideExact.from_qm31, ha, bind_ok]
  · ext <;> simp [absE, ea, absQM31_zero]

theorem wide_add_refines (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (hy : CanonE y) :
    ∃ z, aspis_core.field.wide_exact.WideExact.add x y = Result.ok z ∧
      CanonE z ∧ absE z = absE x + absE y := by
  obtain ⟨a, ha, ca, ea⟩ := qm31_add_refines x.c0 y.c0 hx.1 hy.1
  obtain ⟨b, hb, cb, eb⟩ := qm31_add_refines x.c1 y.c1 hx.2 hy.2
  refine ⟨⟨a,b⟩, ?_, ⟨ca,cb⟩, ?_⟩
  · simp only [aspis_core.field.wide_exact.WideExact.add, ha, hb, bind_ok]
  · ext <;> simp [absE, ea, eb]

theorem wide_sub_refines (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (hy : CanonE y) :
    ∃ z, aspis_core.field.wide_exact.WideExact.sub x y = Result.ok z ∧
      CanonE z ∧ absE z = absE x - absE y := by
  obtain ⟨a, ha, ca, ea⟩ := qm31_sub_refines x.c0 y.c0 hx.1 hy.1
  obtain ⟨b, hb, cb, eb⟩ := qm31_sub_refines x.c1 y.c1 hx.2 hy.2
  refine ⟨⟨a,b⟩, ?_, ⟨ca,cb⟩, ?_⟩
  · simp only [aspis_core.field.wide_exact.WideExact.sub, ha, hb, bind_ok]
  · ext <;> simp [absE, ea, eb]

/-- This uses WideTower.wideU, not the distinct CM31 constant qm31R. -/
theorem wide_mul_u_refines (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ z, aspis_core.field.wide_exact.mul_u x = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x * wideU := by
  obtain ⟨a, ha, ca, ea⟩ := cm31_mul_by_r_refines x.c1 hx.2
  refine ⟨⟨a,x.c0⟩, ?_, ⟨ca,hx.1⟩, ?_⟩
  · simp only [aspis_core.field.wide_exact.mul_u, ha, bind_ok]
  · ext <;> simp [absQM31, wideU, ea] <;> ring

theorem wide_mul_refines (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (hy : CanonE y) :
    ∃ z, aspis_core.field.wide_exact.WideExact.mul x y = Result.ok z ∧
      CanonE z ∧ absE z = absE x * absE y := by
  obtain ⟨ac, hac, cac, eac⟩ := qm31_mul_refines x.c0 y.c0 hx.1 hy.1
  obtain ⟨bd, hbd, cbd, ebd⟩ := qm31_mul_refines x.c1 y.c1 hx.2 hy.2
  obtain ⟨s, hs, cs, es⟩ := qm31_add_refines x.c0 x.c1 hx.1 hx.2
  obtain ⟨t, ht, ct, et⟩ := qm31_add_refines y.c0 y.c1 hy.1 hy.2
  obtain ⟨cross, hcross, ccross, ecross⟩ := qm31_mul_refines s t cs ct
  obtain ⟨u, hu, cu, eu⟩ := wide_mul_u_refines bd cbd
  obtain ⟨a, ha, ca, ea⟩ := qm31_add_refines ac u cac cu
  obtain ⟨v, hv, cv, ev⟩ := qm31_sub_refines cross ac ccross cac
  obtain ⟨b, hb, cb, eb⟩ := qm31_sub_refines v bd cv cbd
  refine ⟨⟨a,b⟩, ?_, ⟨ca,cb⟩, ?_⟩
  · simp only [aspis_core.field.wide_exact.WideExact.mul, hac, hbd, hs, ht,
      hcross, hu, ha, hv, hb, bind_ok]
  · ext <;> simp [absE, ea, eb, ev, eu, ecross, es, et, eac, ebd] <;> ring

theorem wide_mul_qm31_refines (x : aspis_core.field.wide_exact.WideExact)
    (y : aspis_core.field.QM31) (hx : CanonE x) :
    ∃ z, aspis_core.field.wide_exact.WideExact.mul_qm31 x y = Result.ok z ∧
      CanonE z ∧ absE z = absE x * algebraMap QM31Exact WideExact (absQM31 y) := by
  obtain ⟨r, hr, cr, er⟩ := wide_canonical_qm31 y
  obtain ⟨a, ha, ca, ea⟩ := qm31_mul_refines x.c0 r hx.1 cr
  obtain ⟨b, hb, cb, eb⟩ := qm31_mul_refines x.c1 r hx.2 cr
  refine ⟨⟨a,b⟩, ?_, ⟨ca,cb⟩, ?_⟩
  · simp only [aspis_core.field.wide_exact.WideExact.mul_qm31, hr, ha, hb, bind_ok]
  · ext <;> simp [absE, ea, eb, er]

theorem wide_mul_m31_refines (x : aspis_core.field.wide_exact.WideExact)
    (y : aspis_core.field.M31) (hx : CanonE x) :
    ∃ z, aspis_core.field.wide_exact.WideExact.mul_m31 x y = Result.ok z ∧
      CanonE z ∧ absE z = absE x * algebraMap QM31Exact WideExact
        (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 y))) := by
  obtain ⟨r, hr, cr, er⟩ := wide_canonical_limb y
  obtain ⟨a, ha, ca, ea⟩ := qm31_mul_m31_refines x.c0 r hx.1 cr
  obtain ⟨b, hb, cb, eb⟩ := qm31_mul_m31_refines x.c1 r hx.2 cr
  refine ⟨⟨a,b⟩, ?_, ⟨ca,cb⟩, ?_⟩
  · simp only [aspis_core.field.wide_exact.WideExact.mul_m31, hr, ha, hb, bind_ok]
  · ext <;> simp [absE, ea, eb, er]

#print axioms wide_canonical_limb
#print axioms wide_canonical_qm31
#print axioms wide_new_refines
#print axioms wide_from_qm31_refines
#print axioms wide_add_refines
#print axioms wide_sub_refines
#print axioms wide_mul_u_refines
#print axioms wide_mul_refines
#print axioms wide_mul_qm31_refines
#print axioms wide_mul_m31_refines
end AspisRefine.Relation
