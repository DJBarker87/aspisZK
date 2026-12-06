import AspisRelationFieldRefine

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1
attribute [local instance] Classical.propDecidable

theorem absCM31_injective_on (x y : aspis_core.field.CM31)
    (hx : CanonCM31 x) (hy : CanonCM31 y) (h : absCM31 x = absCM31 y) : x = y := by
  have ha := AspisRefine.absM31_injective_on x.a y.a hx.1 hy.1 (congrArg QuadraticAlgebra.re h)
  have hb := AspisRefine.absM31_injective_on x.b y.b hx.2 hy.2 (congrArg QuadraticAlgebra.im h)
  cases x; cases y; simp_all

theorem absQM31_injective_on (x y : aspis_core.field.QM31)
    (hx : CanonQM31 x) (hy : CanonQM31 y) (h : absQM31 x = absQM31 y) : x = y := by
  have ha := absCM31_injective_on x.c0 y.c0 hx.1 hy.1 (congrArg QuadraticAlgebra.re h)
  have hb := absCM31_injective_on x.c1 y.c1 hx.2 hy.2 (congrArg QuadraticAlgebra.im h)
  cases x; cases y; simp_all

theorem absE_injective_on (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (hy : CanonE y) (h : absE x = absE y) : x = y := by
  have ha := absQM31_injective_on x.c0 y.c0 hx.1 hy.1 (congrArg QuadraticAlgebra.re h)
  have hb := absQM31_injective_on x.c1 y.c1 hx.2 hy.2 (congrArg QuadraticAlgebra.im h)
  cases x; cases y; simp_all

theorem cm31_eq_returns (x y : aspis_core.field.CM31) :
    aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq x y = .ok (decide (x = y)) := by
  classical
  cases x; cases y
  simp [aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq]
  split <;> simp_all

theorem qm31_eq_returns (x y : aspis_core.field.QM31) :
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq x y = .ok (decide (x = y)) := by
  classical
  cases x; cases y
  simp [aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq,cm31_eq_returns]
  split <;> simp_all

theorem wide_eq_returns (x y : aspis_core.field.wide_exact.WideExact) :
    aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact.eq x y = .ok (decide (x = y)) := by
  classical
  cases x; cases y
  simp [aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact.eq,qm31_eq_returns]
  split <;> simp_all

/-- Canonical source equality is exactly equality in the unchanged tower. -/
theorem wide_ne_refines (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (hy : CanonE y) :
    core.cmp.PartialEq.ne.trait_default
      aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact x y =
      .ok (decide (absE x ≠ absE y)) := by
  classical
  have he : x = y ↔ absE x = absE y := ⟨congrArg absE,absE_injective_on x y hx hy⟩
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,wide_eq_returns,he]

#print axioms absCM31_injective_on
#print axioms absQM31_injective_on
#print axioms absE_injective_on
#print axioms cm31_eq_returns
#print axioms qm31_eq_returns
#print axioms wide_eq_returns
#print axioms wide_ne_refines
end AspisRefine.Relation
