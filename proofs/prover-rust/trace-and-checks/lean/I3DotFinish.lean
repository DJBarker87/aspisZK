import I3DotSumAlgebra
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem dot_finish (sums : Array U64 4#usize) (v0 v1 v2 v3 : U64) (m0 m1 m2 m3 : U32)
    (c0 c1 : aspis_core.field.CM31)
    (r0 : Array.index_usize sums 0#usize=ok v0) (r1 : Array.index_usize sums 1#usize=ok v1)
    (r2 : Array.index_usize sums 2#usize=ok v2) (r3 : Array.index_usize sums 3#usize=ok v3)
    (h0 : aspis_core.field.M31.reduce_u64 v0=ok m0) (h1 : aspis_core.field.M31.reduce_u64 v1=ok m1)
    (h2 : aspis_core.field.M31.reduce_u64 v2=ok m2) (h3 : aspis_core.field.M31.reduce_u64 v3=ok m3)
    (hc0 : aspis_core.field.CM31.new m0 m1=ok c0) (hc1 : aspis_core.field.CM31.new m2 m3=ok c1) :
    CanonQM31 ⟨c0,c1⟩ ∧ ∀ l : Fin 4,
      limbProjection l (absQM31 ⟨c0,c1⟩)=(sums[l.val]!.val : M31Exact) := by
  obtain ⟨cm0,em0⟩ := returned_total (m31_reduce_u64_refines v0) h0
  obtain ⟨cm1,em1⟩ := returned_total (m31_reduce_u64_refines v1) h1
  obtain ⟨cm2,em2⟩ := returned_total (m31_reduce_u64_refines v2) h2
  obtain ⟨cm3,em3⟩ := returned_total (m31_reduce_u64_refines v3) h3
  simp only [aspis_core.field.CM31.new] at hc0 hc1
  cases Result.ok_injective hc0
  cases Result.ok_injective hc1
  refine ⟨⟨⟨cm0,cm1⟩,⟨cm2,cm3⟩⟩,?_⟩
  intro l
  fin_cases l
  · change absM31 m0=_
    rw [em0,I2.index_read sums 0#usize v0 r0]
    rfl
  · change absM31 m1=_
    rw [em1,I2.index_read sums 1#usize v1 r1]
    rfl
  · change absM31 m2=_
    rw [em2,I2.index_read sums 2#usize v2 r2]
    rfl
  · change absM31 m3=_
    rw [em3,I2.index_read sums 3#usize v3 r3]
    rfl

#print axioms dot_finish
end I3
