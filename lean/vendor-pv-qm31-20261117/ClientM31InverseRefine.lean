/- Authored proof script port; emitted declarations imported unchanged by reference. -/
import ClientM31MulRefine
import ClientInverseZeroFinding
import Mathlib.FieldTheory.Finite.Basic

namespace PVQM31
open Aeneas Aeneas.Std ProverAspis
open AspisV8R15.ExactTowerBase

/-- Width-generic next-step equation, requiring only the actual range guard. -/
theorem usize_range_next_lt (s e : Usize) (h : s.val < e.val) :
    ∃ t, t.val = s.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize
        { start := s, «end» := e } =
      Result.ok (some s, { start := t, «end» := e }) := by
  have hb : s.val + 1 < 2^UScalarTy.Usize.numBits := by
    have := e.hBounds
    omega
  let t := Usize.ofNatCore (s.val + 1) hb
  refine ⟨t, ?_, ?_⟩
  · simp only [t, Usize.ofNatCore_val_eq]
  · have hm : s.val + (1#usize).val ≤ UScalar.max .Usize := by
      have := e.hBounds
      change s.val + 1 ≤ UScalar.max .Usize
      rw [UScalar.max_def]
      omega
    have hm' : s.val < UScalar.max .Usize := by
      change s.val + 1 ≤ UScalar.max .Usize at hm
      omega
    simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
      core.iter.range.UScalarStep, core.cmp.PartialOrdUsize,
      core.cmp.impls.PartialOrdUsize.lt, core.clone.CloneUsize,
      core.iter.range.UScalarStep.forward_checked, h, hm', t, Usize.ofNatCore]

/-- Width-generic exhausted-range equation. -/
theorem usize_range_next_ge (s e : Usize) (h : e.val ≤ s.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := s, «end» := e } =
    Result.ok (none, { start := s, «end» := e }) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.PartialOrdUsize,
    core.cmp.impls.PartialOrdUsize.lt, Nat.not_lt.mpr h]

/-- The loop computes repeated squaring for an arbitrary emitted range.
The proof decreases the actual remaining range length; it does not normalize
an inverse chain or assume any platform word width. -/
theorem m31_square_n_loop_refines (s e : Usize) (x : aspis_core.field.M31)
    (hx : CanonM31 x) :
    ∃ z, aspis_core.field.square_n_loop { start := s, «end» := e } x = Result.ok z ∧
      CanonM31 z ∧ absM31 z = absM31 x ^ (2 ^ (e.val - s.val)) := by
  generalize hn : e.val - s.val = n
  induction n generalizing s e x with
  | zero =>
    have hg : e.val ≤ s.val := by omega
    refine ⟨x, ?_, hx, ?_⟩
    · unfold aspis_core.field.square_n_loop loop
      simp [aspis_core.field.square_n_loop.body, usize_range_next_ge s e hg]
    · simp only [pow_zero, pow_one]
  | succ n ih =>
    have hg : s.val < e.val := by omega
    obtain ⟨t, ht, he⟩ := usize_range_next_lt s e hg
    obtain ⟨y, hy, cy, ey⟩ := m31_mul_refines x x hx hx
    have hlen : e.val - t.val = n := by omega
    obtain ⟨z, hz, cz, ez⟩ := ih t e y cy hlen
    refine ⟨z, ?_, cz, ?_⟩
    · unfold aspis_core.field.square_n_loop at hz ⊢
      rw [loop]
      simpa [aspis_core.field.square_n_loop.body, he, hy] using hz
    · rw [ez, ey, ← pow_two, ← pow_mul]
      congr 1
      rw [pow_succ]
      omega

/-- The exact emitted square_n helper used by M31.inv. -/
theorem m31_square_n_refines (x : aspis_core.field.M31) (count : Usize)
    (hx : CanonM31 x) :
    ∃ z, aspis_core.field.square_n x count = Result.ok z ∧
      CanonM31 z ∧ absM31 z = absM31 x ^ (2 ^ count.val) := by
  simpa only [aspis_core.field.square_n, UScalar.ofNatCore_val_eq, Nat.sub_zero] using
    m31_square_n_loop_refines (0#usize) count x hx

/-- Model fact: the fixed final exponent is inversion off zero. -/
theorem m31_pow_P_sub_two (x : M31Exact) (hx : x ≠ 0) : x ^ (P - 2) = x⁻¹ := by
  apply (mul_right_cancel₀ hx)
  rw [inv_mul_cancel₀ hx, ← pow_succ]
  have he : P - 2 + 1 = P - 1 := by unfold P; omega
  rw [he]
  exact ZMod.pow_card_sub_one_eq_one hx

/-- Pinned addition chain: success and exponent P-2 for canonical nonzero x.
Zero behavior is m31_inv_zero_fails. A fail is a program abort/rejection,
soundness-safe in the LF-2 accepted-run direction; nonaborting callers are
not established here. -/
theorem m31_inv_refines (x : aspis_core.field.M31)
    (hx : CanonM31 x) (hn : absM31 x ≠ 0) :
    ∃ z, aspis_core.field.M31.inv x = Result.ok z ∧
      CanonM31 z ∧ absM31 z = (absM31 x)⁻¹ := by
  have hne : x ≠ 0#u32 := by
    intro he
    subst x
    apply hn
    simp [absM31]
  have hassert : massert (x != 0#u32) = Result.ok () := by
    simp [massert, hne]
  obtain ⟨m, hm, cm, em⟩ := m31_mul_refines x x hx hx
  obtain ⟨t2, h2, c2, e2⟩ := m31_mul_refines m x cm hx
  obtain ⟨s2, hs2, cs2, es2⟩ := m31_square_n_refines t2 (2#usize) c2
  obtain ⟨t4, h4, c4, e4⟩ := m31_mul_refines s2 t2 cs2 c2
  obtain ⟨s4, hs4, cs4, es4⟩ := m31_square_n_refines t4 (4#usize) c4
  obtain ⟨t8, h8, c8, e8⟩ := m31_mul_refines s4 t4 cs4 c4
  obtain ⟨s8, hs8, cs8, es8⟩ := m31_square_n_refines t8 (8#usize) c8
  obtain ⟨t16, h16, c16, e16⟩ := m31_mul_refines s8 t8 cs8 c8
  obtain ⟨s16, hs16, cs16, es16⟩ := m31_square_n_refines t16 (8#usize) c16
  obtain ⟨t24, h24, c24, e24⟩ := m31_mul_refines s16 t8 cs16 c8
  obtain ⟨s24, hs24, cs24, es24⟩ := m31_square_n_refines t24 (4#usize) c24
  obtain ⟨t28, h28, c28, e28⟩ := m31_mul_refines s24 t4 cs24 c4
  obtain ⟨s28, hs28, cs28, es28⟩ := m31_mul_refines t28 t28 c28 c28
  obtain ⟨t29, h29, c29, e29⟩ := m31_mul_refines s28 x cs28 hx
  obtain ⟨t30, h30, c30, e30⟩ := m31_mul_refines t29 t29 c29 c29
  obtain ⟨s30, hs30, cs30, es30⟩ := m31_mul_refines t30 t30 c30 c30
  obtain ⟨z, hz, cz, ez⟩ := m31_mul_refines s30 x cs30 hx
  refine ⟨z, ?_, cz, ?_⟩
  · simp only [aspis_core.field.M31.inv, hassert, bind_ok, hm, h2, hs2, h4, hs4, h8, hs8, h16, hs16,
      h24, hs24, h28, hs28, h29, h30, hs30, hz]
  · have ep2 : absM31 t2 = absM31 x ^ 3 := by rw [e2, em]; ring
    have ep4 : absM31 t4 = absM31 x ^ 15 := by
      rw [e4, es2, ep2]; simp only [UScalar.ofNatCore_val_eq]; ring
    have ep8 : absM31 t8 = absM31 x ^ 255 := by
      rw [e8, es4, ep4]; simp only [UScalar.ofNatCore_val_eq]; rw [← pow_mul, ← pow_add]
      rfl
    have ep16 : absM31 t16 = absM31 x ^ 65535 := by
      rw [e16, es8, ep8]; simp only [UScalar.ofNatCore_val_eq]; rw [← pow_mul, ← pow_add]
      rfl
    have ep24 : absM31 t24 = absM31 x ^ 16777215 := by
      rw [e24, es16, ep16, ep8]; simp only [UScalar.ofNatCore_val_eq]; rw [← pow_mul, ← pow_add]
      rfl
    have ep28 : absM31 t28 = absM31 x ^ 268435455 := by
      rw [e28, es24, ep24, ep4]; simp only [UScalar.ofNatCore_val_eq]; rw [← pow_mul, ← pow_add]
      rfl
    have ep29 : absM31 t29 = absM31 x ^ 536870911 := by
      rw [e29, es28, ep28, ← pow_add, ← pow_succ]
    have ep30 : absM31 t30 = absM31 x ^ 1073741822 := by
      rw [e30, ep29, ← pow_add]
    have eps30 : absM31 s30 = absM31 x ^ 2147483644 := by
      rw [es30, ep30, ← pow_add]
    rw [ez, eps30, ← pow_succ]
    exact m31_pow_P_sub_two _ hn

#print axioms usize_range_next_lt
#print axioms usize_range_next_ge
#print axioms m31_square_n_loop_refines
#print axioms m31_square_n_refines
#print axioms m31_pow_P_sub_two
#print axioms m31_inv_refines
end PVQM31
