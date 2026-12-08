import PlatformWord
import Pin3ConFieldTotal

/-!
# Stage 8 `WideExact` Field Operations and `weights.powers` Totality

Proves unconditional totality (`= ok _`) for:
- `WideExact` field operations (`add`, `sub`, `mul`, `mul_m31`, `mul_qm31`)
- `weights.powers` (for any `N.val ≤ 1024`, settling Stage 8 exit #5 `hgp` and helper for #10).
-/

noncomputable section
namespace PTOP.R2L.X8

open Aeneas Aeneas.Std Result ProverAspis Pin3Con

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem usize_wrapping_add_one_x8 (_platform : I1.PlatformWord64) (i : Usize)
    (hi : i.val + 1 < 2 ^ 32) :
    (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
  PlatformWord.usize_wrapping_add_one i hi

theorem array_index_ok_x8 {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) : ∃ v, Array.index_usize a i = ok v := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨a.val[i.val]'hlen, by simp [Array.index_usize, List.getElem?_eq_getElem hlen]⟩

theorem array_update_ok_x8 {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (hi : i.val < n.val) : ∃ a', Array.update a i v = ok a' := by
  simp [Array.update, hi]

theorem array_index_mut_ok_x8 {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) : ∃ res, Array.index_mut_usize a i = ok res := by
  obtain ⟨x, hx⟩ := array_index_ok_x8 a i hi
  exact ⟨(x, a.set i), by simp [Array.index_mut_usize, hx]⟩

theorem slice_index_ok_x8 {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.val.length) :
    ∃ v, Slice.index_usize s i = ok v := by
  exact ⟨s.val[i.val]'hi, by simp [Slice.index_usize, List.getElem?_eq_getElem hi]⟩

private theorem wide_exact_mul_u_total (a : aspis_core.field.QM31) :
    ∃ y, aspis_core.field.wide_exact.mul_u a = ok y := by
  unfold aspis_core.field.wide_exact.mul_u aspis_core.field.mul_by_r aspis_core.field.M31.double
  obtain ⟨m, hm⟩ := m31_add_total a.c1.a a.c1.a
  obtain ⟨m1, hm1⟩ := m31_sub_total m a.c1.b
  obtain ⟨m2, hm2⟩ := m31_add_total a.c1.b a.c1.b
  obtain ⟨m3, hm3⟩ := m31_add_total a.c1.a m2
  simp only [hm, hm1, hm2, hm3, bind_ok]
  exact ⟨_, rfl⟩

theorem wide_exact_add_total (a b : aspis_core.field.wide_exact.WideExact) :
    ∃ y, aspis_core.field.wide_exact.WideExact.add a b = ok y := by
  unfold aspis_core.field.wide_exact.WideExact.add
  obtain ⟨c0, hc0⟩ := qm31_add_total a.c0 b.c0
  obtain ⟨c1, hc1⟩ := qm31_add_total a.c1 b.c1
  simp only [hc0, hc1, bind_ok]
  exact ⟨_, rfl⟩

theorem wide_exact_sub_total (a b : aspis_core.field.wide_exact.WideExact) :
    ∃ y, aspis_core.field.wide_exact.WideExact.sub a b = ok y := by
  unfold aspis_core.field.wide_exact.WideExact.sub
  obtain ⟨c0, hc0⟩ := qm31_sub_total a.c0 b.c0
  obtain ⟨c1, hc1⟩ := qm31_sub_total a.c1 b.c1
  simp only [hc0, hc1, bind_ok]
  exact ⟨_, rfl⟩

theorem wide_exact_mul_total (a b : aspis_core.field.wide_exact.WideExact) :
    ∃ y, aspis_core.field.wide_exact.WideExact.mul a b = ok y := by
  unfold aspis_core.field.wide_exact.WideExact.mul
  obtain ⟨ac, hac⟩ := qm31_mul_total a.c0 b.c0
  obtain ⟨bd, hbd⟩ := qm31_mul_total a.c1 b.c1
  obtain ⟨s1, hs1⟩ := qm31_add_total a.c0 a.c1
  obtain ⟨s2, hs2⟩ := qm31_add_total b.c0 b.c1
  obtain ⟨cr, hcr⟩ := qm31_mul_total s1 s2
  obtain ⟨mu, hmu⟩ := wide_exact_mul_u_total bd
  obtain ⟨r0, hr0⟩ := qm31_add_total ac mu
  obtain ⟨t1, ht1⟩ := qm31_sub_total cr ac
  obtain ⟨r1, hr1⟩ := qm31_sub_total t1 bd
  simp only [hac, hbd, hs1, hs2, hcr, hmu, hr0, ht1, hr1, bind_ok]
  exact ⟨_, rfl⟩

private theorem u32_rem_p_total (x : U32) :
    ∃ m : U32, x % aspis_core.field.P = ok m := by
  simp [HMod.hMod, UScalar.rem]

theorem wide_exact_mul_m31_total (a : aspis_core.field.wide_exact.WideExact)
    (r : aspis_core.field.M31) :
    ∃ y, aspis_core.field.wide_exact.WideExact.mul_m31 a r = ok y := by
  unfold aspis_core.field.wide_exact.WideExact.mul_m31
  obtain ⟨m, hm⟩ := u32_rem_p_total r
  obtain ⟨c0, hc0⟩ := qm31_mul_m31_total a.c0 m
  obtain ⟨c1, hc1⟩ := qm31_mul_m31_total a.c1 m
  simp only [hm, hc0, hc1, bind_ok]
  exact ⟨_, rfl⟩

theorem canonical_qm31_total (q : aspis_core.field.QM31) :
    ∃ y, aspis_core.field.wide_exact.canonical_qm31 q = ok y := by
  unfold aspis_core.field.wide_exact.canonical_qm31
    aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
  obtain ⟨m0, hm0⟩ := u32_rem_p_total q.c0.a
  obtain ⟨m1, hm1⟩ := u32_rem_p_total q.c0.b
  obtain ⟨m2, hm2⟩ := u32_rem_p_total q.c1.a
  obtain ⟨m3, hm3⟩ := u32_rem_p_total q.c1.b
  simp only [hm0, hm1, hm2, hm3, bind_ok]
  exact ⟨_, rfl⟩

theorem wide_exact_mul_qm31_total (a : aspis_core.field.wide_exact.WideExact)
    (r : aspis_core.field.QM31) :
    ∃ y, aspis_core.field.wide_exact.WideExact.mul_qm31 a r = ok y := by
  unfold aspis_core.field.wide_exact.WideExact.mul_qm31
  obtain ⟨rc, hrc⟩ := canonical_qm31_total r
  obtain ⟨c0, hc0⟩ := qm31_mul_total a.c0 rc
  obtain ⟨c1, hc1⟩ := qm31_mul_total a.c1 rc
  simp only [hrc, hc0, hc1, bind_ok]
  exact ⟨_, rfl⟩

private theorem weights_powers_loop_total (platform : I1.PlatformWord64)
    {N : Usize} (hN : N.val ≤ 1024) (x : aspis_core.field.wide_exact.WideExact) :
    ∀ (k : Nat) (out : Array aspis_core.field.wide_exact.WideExact N)
      (p : aspis_core.field.wide_exact.WideExact) (i : Usize),
      i.val + k = N.val →
      ∃ res, weights.powers_loop x out p i = ok res := by
  intro k
  induction k with
  | zero =>
    intro out p i hi
    unfold weights.powers_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (i < N) := by intro hc; change i.val < N.val at hc; omega
    have hbody : weights.powers_loop.body x out p i = ok (.done out) := by
      unfold weights.powers_loop.body
      simp only [hnot, ↓reduceIte]
    rw [hbody]
    simp only [bind_ok]
    exact ⟨out, rfl⟩
  | succ k ih =>
    intro out p i hi
    unfold weights.powers_loop
    rw [loop.eq_def]; dsimp only
    have hlt : i < N := by change i.val < N.val; omega
    obtain ⟨⟨old, back⟩, him⟩ := array_index_mut_ok_x8 out i (by omega)
    let out1 := back p
    have hi1v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_x8 platform i (by omega)
    by_cases heq : Usize.wrapping_add i 1#usize = N
    · have hbody : weights.powers_loop.body x out p i = ok (.done out1) := by
        unfold weights.powers_loop.body
        simp only [hlt, ↓reduceIte, him, heq, lift, bind_ok]
        rfl
      rw [hbody]
      simp only [bind_ok]
      exact ⟨out1, rfl⟩
    · obtain ⟨p1, hp1⟩ := wide_exact_mul_total p x
      have hbody : weights.powers_loop.body x out p i =
          ok (.cont (out1, p1, Usize.wrapping_add i 1#usize)) := by
        unfold weights.powers_loop.body
        simp only [hlt, ↓reduceIte, him, heq, lift, bind_ok]
        show (do let p2 ← aspis_core.field.wide_exact.WideExact.mul p x; ok (ControlFlow.cont (out1, p2, i.wrapping_add 1#usize))) = _
        simp only [hp1, bind_tc_eq, bind_ok]
      rw [hbody]
      simp only [bind_ok]
      exact ih out1 p1 (Usize.wrapping_add i 1#usize) (by omega)

/-- Exit #5 (`hgp`): `weights.powers N x` is total for any `N.val ≤ 1024`. -/
theorem weights_powers_total (platform : I1.PlatformWord64)
    (N : Usize) (hN : N.val ≤ 1024) (x : aspis_core.field.wide_exact.WideExact) :
    ∃ gp, weights.powers N x = ok gp := by
  unfold weights.powers
  exact weights_powers_loop_total platform hN x N.val
    (Array.repeat N aspis_core.field.wide_exact.WideExact.ZERO)
    aspis_core.field.wide_exact.WideExact.ONE 0#usize (by simp)

#print axioms wide_exact_add_total
#print axioms wide_exact_sub_total
#print axioms wide_exact_mul_total
#print axioms wide_exact_mul_m31_total
#print axioms wide_exact_mul_qm31_total
#print axioms weights_powers_total

end PTOP.R2L.X8
end
