import AspisQM31MulRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- The first fixed-size channel index is in bounds, independently of word width. -/
theorem array_three_first {α : Type} (a b c : α) :
    Array.index_usize (Array.make 3#usize [a,b,c]) 0#usize = Result.ok a := by
  simp [Array.index_usize]

/-- The second fixed-size channel index is in bounds, independently of word width. -/
theorem array_three_second {α : Type} (a b c : α) :
    Array.index_usize (Array.make 3#usize [a,b,c]) 1#usize = Result.ok b := by
  simp [Array.index_usize]

/-- A multiplier prepared from canonical x succeeds and refines multiplication
by x on every canonical right operand. The prepared-state invariant is
proved by construction in the conclusion; it is not a hypothesis. This does
not refine arbitrary prepared states or any qm31_* dot accumulator. -/
theorem prepared_qm31_multiplier_refines (x : aspis_core.field.QM31)
    (hx : CanonQM31 x) :
    ∃ p, aspis_core.field.PreparedQm31Multiplier.new x = Result.ok p ∧
      ∀ y : aspis_core.field.QM31, CanonQM31 y →
        ∃ z, aspis_core.field.PreparedQm31Multiplier.mul p y = Result.ok z ∧
          CanonQM31 z ∧ absQM31 z = absQM31 x * absQM31 y := by
  obtain ⟨s0, hs0, cs0, es0⟩ := m31_add_refines x.c0.a x.c0.b hx.1.1 hx.1.2
  obtain ⟨s1, hs1, cs1, es1⟩ := m31_add_refines x.c1.a x.c1.b hx.2.1 hx.2.2
  obtain ⟨c, hc, cc, ec⟩ := cm31_add_refines x.c0 x.c1 hx.1 hx.2
  obtain ⟨s2, hs2, cs2, es2⟩ := m31_add_refines c.a c.b cc.1 cc.2
  let p : aspis_core.field.PreparedQm31Multiplier := {
    components := Array.make 3#usize [
      Array.make 3#usize [x.c0.a, x.c0.b, s0],
      Array.make 3#usize [x.c1.a, x.c1.b, s1],
      Array.make 3#usize [c.a, c.b, s2]] }
  refine ⟨p, ?_, ?_⟩
  · simp only [aspis_core.field.PreparedQm31Multiplier.new,
      aspis_core.field.PreparedQm31Multiplier.new.closure.Insts.CoreOpsFunctionFnTupleCM31ArrayM313.call,
      hs0, hs1, hc, hs2, bind_ok, p]
  · intro y hy
    have he : aspis_core.field.PreparedQm31Multiplier.mul p y =
        aspis_core.field.QM31.mul x y := by
      simp only [aspis_core.field.PreparedQm31Multiplier.mul, p,
        array_three_first, array_three_second, bind_ok]
    obtain ⟨z, hz, cz, ez⟩ := qm31_mul_refines x y hx hy
    exact ⟨z, he.trans hz, cz, ez⟩

#print axioms array_three_first
#print axioms array_three_second
#print axioms prepared_qm31_multiplier_refines
end AspisRefine
