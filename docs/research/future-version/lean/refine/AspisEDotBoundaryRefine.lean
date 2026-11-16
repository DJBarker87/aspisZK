import AspisPairingChecksRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing

abbrev eLimbs (x : aspis_core.field.wide_exact.WideExact) :=
  Array.make 8#usize [x.c0.c0.a,x.c0.c0.b,x.c0.c1.a,x.c0.c1.b,
    x.c1.c0.a,x.c1.c0.b,x.c1.c1.a,x.c1.c1.b]

theorem pairing_from_wide (x : aspis_core.field.wide_exact.WideExact) :
    canonical.Q.from_wide x = Result.ok (Array.make 2#usize [qLimbs x.c0,qLimbs x.c1]) := by
  simp [canonical.Q.from_wide, aspis_core.field.wide_exact.WideExact.to_limbs,
    Array.index_usize,qLimbs]

theorem pairing_wide_from_limbs (x : aspis_core.field.wide_exact.WideExact) (hx : CanonE x) :
    aspis_core.field.wide_exact.WideExact.from_limbs (eLimbs x) = Result.ok (some x) := by
  rcases hx with ⟨⟨⟨ha,hb⟩,⟨hc,hd⟩⟩,⟨⟨he,hf⟩,⟨hg,hh⟩⟩⟩
  simp only [CanonM31,P] at *
  cases x with | mk c0 c1 =>
    cases c0; cases c1
    simp_all [aspis_core.field.wide_exact.WideExact.from_limbs, eLimbs,
      Array.index_usize,UScalar.le_equiv,emitted_P_val,P,
      Nat.not_le.mpr ha,Nat.not_le.mpr hb,Nat.not_le.mpr hc,Nat.not_le.mpr hd,
      Nat.not_le.mpr he,Nat.not_le.mpr hf,Nat.not_le.mpr hg,Nat.not_le.mpr hh]

@[simp] theorem array_two_0 {α : Type} (a b : α) :
    Array.index_usize (Array.make 2#usize [a,b]) 0#usize = Result.ok a := by
  simp [Array.index_usize]
@[simp] theorem array_two_1 {α : Type} (a b : α) :
    Array.index_usize (Array.make 2#usize [a,b]) 1#usize = Result.ok b := by
  simp [Array.index_usize]

/-- Exact checked E×K delegation; WideExact coordinates are read, never
reduced or validated here. CanonE is a caller/type-invariant obligation. -/
theorem pairing_edot_push_eq (s t : canonical.Dot) (n : Usize)
    (hn : n.val < 4096) (x : aspis_core.field.wide_exact.WideExact)
    (y : aspis_core.field.QM31) (hy : CanonQM31 y) :
    EbyKDot.push ⟨s,t,n⟩ x y = (do
      let s' ← canonical.Dot.push s (qLimbs x.c0) (qLimbs y)
      let t' ← canonical.Dot.push t (qLimbs x.c1) (qLimbs y)
      Result.ok (core.result.Result.Ok (), (⟨s',t',Usize.wrapping_add n 1#usize⟩ : EbyKDot))) := by
  simp [EbyKDot.push,MAX_TERMS,UScalar.le_equiv,Nat.not_le.mpr hn,
    pairing_from_wide, pairing_checked_q,hy, core.result.Result.Insts.CoreOpsTry.branch,
    bind_lift]

/-- Finishing two concrete channels constructs a canonical WideExact. -/
theorem pairing_edot_finish_refines (a b c d e f g h : U64) (n : Usize) :
    ∃ z : aspis_core.field.wide_exact.WideExact,
      EbyKDot.finish ⟨dotState a b c d,dotState e f g h,n⟩ = Result.ok z ∧
      CanonE z ∧ absE z = ⟨absRaw a b c d,absRaw e f g h⟩ := by
  obtain ⟨x,hx,cx,ex⟩ := pairing_dot_finish_refines a b c d
  obtain ⟨y,hy,cy,ey⟩ := pairing_dot_finish_refines e f g h
  let z : aspis_core.field.wide_exact.WideExact := ⟨x,y⟩
  have cz : CanonE z := ⟨cx,cy⟩
  have hz := pairing_wide_from_limbs z cz
  refine ⟨z,?_,cz,?_⟩
  · simp only [EbyKDot.finish,hx,hy,bind_ok,canonical.Q.limbs,qLimbs,
      array_four_0,array_four_1,array_four_2,array_four_3]
    change (do let o ← aspis_core.field.wide_exact.WideExact.from_limbs (eLimbs z)
               core.option.Option.unwrap o) = _
    rw [hz]
    simp [core.option.Option.unwrap]
  · change (⟨absQM31 x,absQM31 y⟩ : AspisWideTower.WideExact) = _
    rw [ex,ey]

theorem pairing_edot_value_eq_finish (s : EbyKDot) :
    EbyKDot.value s = EbyKDot.finish s := by
  simp only [EbyKDot.value,EbyKDot.finish,pairing_dot_value_eq_finish]

#print axioms pairing_from_wide
#print axioms pairing_wide_from_limbs
#print axioms array_two_0
#print axioms array_two_1
#print axioms pairing_edot_push_eq
#print axioms pairing_edot_finish_refines
#print axioms pairing_edot_value_eq_finish
end AspisRefine
