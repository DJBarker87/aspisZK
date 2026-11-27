import AspisPreparedMulRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Representation invariant: nine canonical channels; the third channel is
 the sum of the first two, and the third row is the sum of the first two rows.
 These are residue equations, with no execution/refinement fact in the invariant. -/
def PreparedInv (p : aspis_core.field.PreparedQm31Multiplier)
    (x : aspis_core.field.QM31) : Prop :=
  CanonQM31 x ∧ ∃ s0 s1 a b s2 : aspis_core.field.M31,
    CanonM31 s0 ∧ CanonM31 s1 ∧ CanonM31 a ∧ CanonM31 b ∧ CanonM31 s2 ∧
    absM31 s0 = absM31 x.c0.a + absM31 x.c0.b ∧
    absM31 s1 = absM31 x.c1.a + absM31 x.c1.b ∧
    absM31 a = absM31 x.c0.a + absM31 x.c1.a ∧
    absM31 b = absM31 x.c0.b + absM31 x.c1.b ∧
    absM31 s2 = absM31 a + absM31 b ∧
    p.components = Array.make 3#usize [
      Array.make 3#usize [x.c0.a,x.c0.b,s0],
      Array.make 3#usize [x.c1.a,x.c1.b,s1],
      Array.make 3#usize [a,b,s2]]

theorem prepared_new_invariant (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ p, aspis_core.field.PreparedQm31Multiplier.new x = Result.ok p ∧ PreparedInv p x := by
  obtain ⟨s0, hs0, cs0, es0⟩ := m31_add_refines x.c0.a x.c0.b hx.1.1 hx.1.2
  obtain ⟨s1, hs1, cs1, es1⟩ := m31_add_refines x.c1.a x.c1.b hx.2.1 hx.2.2
  obtain ⟨a, ha, ca, ea⟩ := m31_add_refines x.c0.a x.c1.a hx.1.1 hx.2.1
  obtain ⟨b, hb, cb, eb⟩ := m31_add_refines x.c0.b x.c1.b hx.1.2 hx.2.2
  obtain ⟨s2, hs2, cs2, es2⟩ := m31_add_refines a b ca cb
  refine ⟨⟨Array.make 3#usize [Array.make 3#usize [x.c0.a,x.c0.b,s0],
    Array.make 3#usize [x.c1.a,x.c1.b,s1], Array.make 3#usize [a,b,s2]]⟩, ?_,
    hx, s0, s1, a, b, s2, cs0, cs1, ca, cb, cs2, es0, es1, ea, eb, es2, rfl⟩
  simp only [aspis_core.field.PreparedQm31Multiplier.new,
    aspis_core.field.PreparedQm31Multiplier.new.closure.Insts.CoreOpsFunctionFnTupleCM31ArrayM313.call,
    aspis_core.field.CM31.add, hs0, hs1, ha, hb, hs2, bind_ok]

/-- Arbitrary states satisfying the channel invariant, not just new's syntactic result. -/
theorem prepared_mul_invariant_refines (p : aspis_core.field.PreparedQm31Multiplier)
    (x y : aspis_core.field.QM31) (hp : PreparedInv p x) (hy : CanonQM31 y) :
    ∃ z, aspis_core.field.PreparedQm31Multiplier.mul p y = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x * absQM31 y := by
  obtain ⟨hx, s0, s1, a, b, s2, _, _, _, _, _, _, _, _, _, _, he⟩ := hp
  have hm : aspis_core.field.PreparedQm31Multiplier.mul p y = aspis_core.field.QM31.mul x y := by
    simp only [aspis_core.field.PreparedQm31Multiplier.mul, he,
      array_three_first, array_three_second, bind_ok]
  obtain ⟨z, hz, cz, ez⟩ := qm31_mul_refines x y hx hy
  exact ⟨z, hm.trans hz, cz, ez⟩

#print axioms prepared_new_invariant
#print axioms prepared_mul_invariant_refines
end AspisRefine
