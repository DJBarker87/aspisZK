import AspisWideLimbsRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

theorem absCM31_injective_on (x y : aspis_core.field.CM31)
    (hx : CanonCM31 x) (hy : CanonCM31 y) (h : absCM31 x = absCM31 y) : x = y := by
  have ha := absM31_injective_on x.a y.a hx.1 hy.1 (congrArg QuadraticAlgebra.re h)
  have hb := absM31_injective_on x.b y.b hx.2 hy.2 (congrArg QuadraticAlgebra.im h)
  cases x
  cases y
  simp_all

theorem absQM31_injective_on (x y : aspis_core.field.QM31)
    (hx : CanonQM31 x) (hy : CanonQM31 y) (h : absQM31 x = absQM31 y) : x = y := by
  have ha := absCM31_injective_on x.c0 y.c0 hx.1 hy.1 (congrArg QuadraticAlgebra.re h)
  have hb := absCM31_injective_on x.c1 y.c1 hx.2 hy.2 (congrArg QuadraticAlgebra.im h)
  cases x
  cases y
  simp_all

theorem absE_injective_on (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (hy : CanonE y) (h : absE x = absE y) : x = y := by
  have ha := absQM31_injective_on x.c0 y.c0 hx.1 hy.1 (congrArg QuadraticAlgebra.re h)
  have hb := absQM31_injective_on x.c1 y.c1 hx.2 hy.2 (congrArg QuadraticAlgebra.im h)
  cases x
  cases y
  simp_all

theorem wide_clone_refines (x : aspis_core.field.wide_exact.WideExact) (hx : CanonE x) :
    ∃ z, aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone.clone x = Result.ok z ∧
      CanonE z ∧ absE z = absE x := ⟨x,rfl,hx,rfl⟩

theorem wide_equality_refines (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (hy : CanonE y) :
    aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact.eq x y =
      Result.ok (decide (absE x = absE y)) := by
  classical
  have hi : x = y ↔ absE x = absE y :=
    ⟨fun h => congrArg absE h, absE_injective_on x y hx hy⟩
  simp only [← hi]
  cases x with | mk x0 x1 =>
   cases y with | mk y0 y1 =>
    cases x0 with | mk x00 x01 =>
     cases x1 with | mk x10 x11 =>
      cases y0 with | mk y00 y01 =>
       cases y1 with | mk y10 y11 =>
        cases x00; cases x01; cases x10; cases x11
        cases y00; cases y01; cases y10; cases y11
        simp [aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact.eq,
          aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq,
          aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq,
          aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq]
        split_ifs <;> simp_all
        all_goals split_ifs <;> simp_all
        all_goals split_ifs <;> simp_all

#print axioms absCM31_injective_on
#print axioms absQM31_injective_on
#print axioms absE_injective_on
#print axioms wide_clone_refines
#print axioms wide_equality_refines
end AspisRefine
