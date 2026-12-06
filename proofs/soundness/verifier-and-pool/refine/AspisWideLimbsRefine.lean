import AspisWideArithmeticRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Exact limb order, including raw noncanonical values. -/
theorem wide_to_limbs_exact (x : aspis_core.field.wide_exact.WideExact) :
    aspis_core.field.wide_exact.WideExact.to_limbs x = Result.ok
      (Array.make 8#usize [x.c0.c0.a,x.c0.c0.b,x.c0.c1.a,x.c0.c1.b,
        x.c1.c0.a,x.c1.c0.b,x.c1.c1.a,x.c1.c1.b]) := by
  rfl

/-- The exact constructor/rejection behavior on all eight raw u32 limbs. -/
theorem wide_from_limbs_exact (a b c d e f g h : U32) :
    aspis_core.field.wide_exact.WideExact.from_limbs
      (Array.make 8#usize [a,b,c,d,e,f,g,h]) = Result.ok
      (if a < aspis_core.field.P ∧ b < aspis_core.field.P ∧ c < aspis_core.field.P ∧
          d < aspis_core.field.P ∧ e < aspis_core.field.P ∧ f < aspis_core.field.P ∧
          g < aspis_core.field.P ∧ h < aspis_core.field.P
        then some ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩ else none) := by
  simp [aspis_core.field.wide_exact.WideExact.from_limbs, Array.index_usize]
  split_ifs <;> simp_all <;> omega

/-- Canonical decode is precisely the WideTower coordinate constructor.
No natural-number/base-P rank cast is used. -/
theorem wide_from_limbs_refines (x : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) :
    ∃ z, aspis_core.field.wide_exact.WideExact.from_limbs
      (Array.make 8#usize [x.c0.c0.a,x.c0.c0.b,x.c0.c1.a,x.c0.c1.b,
        x.c1.c0.a,x.c1.c0.b,x.c1.c1.a,x.c1.c1.b]) = Result.ok (some z) ∧
      CanonE z ∧ absE z = (⟨absQM31 x.c0, absQM31 x.c1⟩ : AspisWideTower.WideExact) := by
  refine ⟨x, ?_, hx, rfl⟩
  rw [wide_from_limbs_exact]
  have hc (a : U32) (ha : CanonM31 a) : a < aspis_core.field.P := by
    change a.val < aspis_core.field.P.val
    rwa [emitted_P_val]
  simp only [hc _ hx.1.1.1, hc _ hx.1.1.2, hc _ hx.1.2.1, hc _ hx.1.2.2,
    hc _ hx.2.1.1, hc _ hx.2.1.2, hc _ hx.2.2.1, hc _ hx.2.2.2, and_self, ite_true]

/-- Deployed coordinate accessors expose the model's coordinates. -/
theorem wide_coordinates_refine (x : aspis_core.field.wide_exact.WideExact) (hx : CanonE x) :
    aspis_core.field.wide_exact.WideExact.impl.c0 x = Result.ok x.c0 ∧
    aspis_core.field.wide_exact.WideExact.impl.c1 x = Result.ok x.c1 ∧
    CanonQM31 x.c0 ∧ CanonQM31 x.c1 ∧
    absQM31 x.c0 = (absE x).re ∧ absQM31 x.c1 = (absE x).im := by
  exact ⟨rfl,rfl,hx.1,hx.2,rfl,rfl⟩

#print axioms wide_to_limbs_exact
#print axioms wide_from_limbs_exact
#print axioms wide_from_limbs_refines
#print axioms wide_coordinates_refine
end AspisRefine
