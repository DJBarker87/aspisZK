import CpRowsDerivations

/-! # Circle Sampling Bridge Using Adopted `A7-4: PTOP.R2L.S57.StdResultUnwrapOrElseCircle`

Replaces the polymorphic unadopted hypothesis `PAUnwrapOrElse` in `pa_circle_sample_lift`,
`pa_circle_sample_rev`, `pa_circle_validated_lift`, and `pa_circle_validated_rev` by the
already-adopted monomorphic prover row `A7-4: PTOP.R2L.S57.StdResultUnwrapOrElseCircle`
(`OWNER-APPROVAL-LIST.md` A7-4, adopted 7 December 2026, `R2LS57Sampler.lean:33-43`).

Every `unwrap_or_else` call in the verifier bridge occurs at this exact `sampler.circle_sample`
call site (`crates/aspis-r1-cost-probe/src/sampler.rs:145`).

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpRows

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8 CpLink.VerifyBridge CpVerif CpVerif.Reverse

/-! ## 1. Forward `circle_sample` & `circle_validated` Using Adopted `StdResultUnwrapOrElseCircle` -/

private theorem liftOk_ok {α β : Type _} {tr : α → β} {P : α → Prop} {a : α} {b : β}
    (hb : b = tr a) (ha : P a) : LiftOkWith tr P (ok a) (ok b) := by
  subst hb; exact LiftOkWith.ok ha

private theorem pa_m31_neg_lift_r (a : U32) (ha : PVQM31.CanonM31 a) :
    LiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.M31.neg a)
      (AspisX1.aspis_core.field.M31.neg a) := by
  intro r hr
  unfold ProverAspis.aspis_core.field.M31.neg at hr
  unfold AspisX1.aspis_core.field.M31.neg
  split at hr
  · have h := ok_inj_l hr; subst h
    rename_i heq; simp only [heq, ↓reduceIte]
    exact ⟨rfl, by show (0#u32).val < 2147483647; decide⟩
  · rename_i hne; simp only [hne, ↓reduceIte]
    have hP : ProverAspis.aspis_core.field.P = AspisX1.aspis_core.field.P := pa_P_eq_x1
    rw [← hP]
    refine ⟨hr, ?_⟩
    simp only [Aeneas.Std.lift, bind_ok] at hr
    have hr' := ok_inj_l hr; subst hr'
    have ha_lt : a.val < 2147483647 := ha
    have hne0 : a.val ≠ 0 := by
      intro h0; apply hne; exact UScalar.eq_of_val_eq (by exact h0 : a.val = (0#u32).val)
    have hPv : ProverAspis.aspis_core.field.P.val = 2147483647 := by
      unfold ProverAspis.aspis_core.field.P; decide
    have hU32 : UScalar.size UScalarTy.U32 = 2 ^ 32 := by
      simp [UScalar.size_def, UScalarTy.numBits]
    have hsub : (UScalar.wrapping_sub ProverAspis.aspis_core.field.P a).val = 2147483647 - a.val := by
      rw [UScalar.wrapping_sub_val_eq, hPv, hU32]; omega
    show (UScalar.wrapping_sub ProverAspis.aspis_core.field.P a).val < 2147483647
    rw [hsub]; omega

private theorem pa_m31_reduce_u64_lift_r (v : U64) :
    LiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.M31.reduce_u64 v)
      (AspisX1.aspis_core.field.M31.reduce_u64 v) := by
  obtain ⟨z, hz, cz, _⟩ := AspisRefine.m31_reduce_u64_refines v
  have hEq : ProverAspis.aspis_core.field.M31.reduce_u64 v =
      AspisX1.aspis_core.field.M31.reduce_u64 v := by
    unfold ProverAspis.aspis_core.field.M31.reduce_u64
      AspisX1.aspis_core.field.M31.reduce_u64
      ProverAspis.aspis_core.field.reduce_u64
      AspisX1.aspis_core.field.reduce_u64
    rw [← pa_P_eq_x1]
  intro r hr
  have hr' : r = z := ok_inj_l ((hEq ▸ hr).symm.trans hz)
  subst hr'
  exact ⟨hz, cz⟩

private theorem pa_square_n_lift_r (v : U32) (hv : PVQM31.CanonM31 v) (count : Usize) :
    LiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.square_n v count)
      (AspisX1.aspis_core.field.square_n v count) := by
  unfold ProverAspis.aspis_core.field.square_n AspisX1.aspis_core.field.square_n
    ProverAspis.aspis_core.field.square_n_loop AspisX1.aspis_core.field.square_n_loop
  exact LiftOkWith.loop (trS := id) (trR := id)
    (PS := fun st : (core.ops.range.Range Usize) × U32 => PVQM31.CanonM31 st.2)
    (PR := PVQM31.CanonM31)
    (fun ⟨iter, val⟩ hval => by
      unfold ProverAspis.aspis_core.field.square_n_loop.body
        AspisX1.aspis_core.field.square_n_loop.body
      apply LiftOkWith.bind_eq; intro ⟨o, iter1⟩
      cases o with
      | none => exact LiftOkWith.ok hval
      | some _ =>
          apply LiftOkWith.bind (m31_mul_lift val val hval hval); intro val1 hval1
          exact LiftOkWith.ok hval1)
    ({ start := 0#usize, «end» := count }, v) hv

private theorem pa_m31_inv_lift_r (a : U32) (ha : PVQM31.CanonM31 a) :
    LiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.M31.inv a)
      (AspisX1.aspis_core.field.M31.inv a) := by
  unfold ProverAspis.aspis_core.field.M31.inv AspisX1.aspis_core.field.M31.inv
  apply LiftOkWith.bind_eq; intro _
  apply LiftOkWith.bind (m31_mul_lift a a ha ha); intro m hm
  apply LiftOkWith.bind (m31_mul_lift m a hm ha); intro t2 ht2
  apply LiftOkWith.bind (pa_square_n_lift_r t2 ht2 2#usize); intro m1 hm1
  apply LiftOkWith.bind (m31_mul_lift m1 t2 hm1 ht2); intro t4 ht4
  apply LiftOkWith.bind (pa_square_n_lift_r t4 ht4 4#usize); intro m2 hm2
  apply LiftOkWith.bind (m31_mul_lift m2 t4 hm2 ht4); intro t8 ht8
  apply LiftOkWith.bind (pa_square_n_lift_r t8 ht8 8#usize); intro m3 hm3
  apply LiftOkWith.bind (m31_mul_lift m3 t8 hm3 ht8); intro t16 ht16
  apply LiftOkWith.bind (pa_square_n_lift_r t16 ht16 8#usize); intro m4 hm4
  apply LiftOkWith.bind (m31_mul_lift m4 t8 hm4 ht8); intro t24 ht24
  apply LiftOkWith.bind (pa_square_n_lift_r t24 ht24 4#usize); intro m5 hm5
  apply LiftOkWith.bind (m31_mul_lift m5 t4 hm5 ht4); intro t28 ht28
  apply LiftOkWith.bind (m31_mul_lift t28 t28 ht28 ht28); intro m6 hm6
  apply LiftOkWith.bind (m31_mul_lift m6 a hm6 ha); intro t29 ht29
  apply LiftOkWith.bind (m31_mul_lift t29 t29 ht29 ht29); intro t30 ht30
  apply LiftOkWith.bind (m31_mul_lift t30 t30 ht30 ht30); intro m7 hm7
  exact m31_mul_lift m7 a hm7 ha

private theorem pa_cm31_neg_lift_r (x : ProverAspis.aspis_core.field.CM31) (hx : PVQM31.CanonCM31 x) :
    LiftOk (ProverAspis.aspis_core.field.CM31.neg x)
      (AspisX1.aspis_core.field.CM31.neg (trCM31 x)) := by
  unfold ProverAspis.aspis_core.field.CM31.neg AspisX1.aspis_core.field.CM31.neg
  apply LiftOkWith.bind (pa_m31_neg_lift_r x.a hx.1); intro m hm
  apply LiftOkWith.bind (pa_m31_neg_lift_r x.b hx.2); intro m1 hm1
  exact LiftOkWith.ok ⟨hm, hm1⟩

private theorem pa_cm31_square_lift_r (x : ProverAspis.aspis_core.field.CM31) (hx : PVQM31.CanonCM31 x) :
    LiftOk (ProverAspis.aspis_core.field.CM31.square x)
      (AspisX1.aspis_core.field.CM31.square (trCM31 x)) := by
  unfold ProverAspis.aspis_core.field.CM31.square AspisX1.aspis_core.field.CM31.square
  rw [← pa_P_eq_x1]
  simp only [trCM31, Aeneas.Std.lift, bind_ok]
  apply LiftOkWith.bind (pa_m31_reduce_u64_lift_r _); intro m hm
  apply LiftOkWith.bind (m31_mul_lift x.a x.b hx.1 hx.2); intro m1 hm1
  apply LiftOkWith.bind (m31_double_lift m1 hm1); intro m2 hm2
  exact LiftOkWith.ok ⟨hm, hm2⟩

private theorem pa_cm31_mul_lift_r (x y : ProverAspis.aspis_core.field.CM31)
    (hx : PVQM31.CanonCM31 x) (hy : PVQM31.CanonCM31 y) :
    LiftOk (ProverAspis.aspis_core.field.CM31.mul x y)
      (AspisX1.aspis_core.field.CM31.mul (trCM31 x) (trCM31 y)) := by
  unfold ProverAspis.aspis_core.field.CM31.mul AspisX1.aspis_core.field.CM31.mul
  simp only [trCM31, Aeneas.Std.lift, bind_ok]
  apply LiftOkWith.bind (m31_mul_lift x.a y.a hx.1 hy.1); intro m0 hm0
  apply LiftOkWith.bind (m31_mul_lift x.b y.b hx.2 hy.2); intro m1 hm1
  apply LiftOkWith.bind (pa_m31_reduce_u64_lift_r _); intro m2 hm2
  apply LiftOkWith.bind (m31_sub_lift m0 m1 hm0 hm1); intro m hm
  apply LiftOkWith.bind (m31_sub_lift m2 m0 hm2 hm0); intro m3 hm3
  apply LiftOkWith.bind (m31_sub_lift m3 m1 hm3 hm1); intro m4 hm4
  exact LiftOkWith.ok ⟨hm, hm4⟩

private theorem pa_cm31_inv_lift_r (x : ProverAspis.aspis_core.field.CM31) (hx : PVQM31.CanonCM31 x) :
    LiftOk (ProverAspis.aspis_core.field.CM31.inv x)
      (AspisX1.aspis_core.field.CM31.inv (trCM31 x)) := by
  unfold ProverAspis.aspis_core.field.CM31.inv AspisX1.aspis_core.field.CM31.inv
  simp only [trCM31]
  apply LiftOkWith.bind (m31_mul_lift x.a x.a hx.1 hx.1); intro m hm
  apply LiftOkWith.bind (m31_mul_lift x.b x.b hx.2 hx.2); intro m1 hm1
  apply LiftOkWith.bind (m31_add_lift m m1 hm hm1); intro m2 hm2
  apply LiftOkWith.bind (pa_m31_inv_lift_r m2 hm2); intro invn hinvn
  apply LiftOkWith.bind (m31_mul_lift x.a invn hx.1 hinvn); intro m3 hm3
  apply LiftOkWith.bind (pa_m31_neg_lift_r x.b hx.2); intro m4 hm4
  apply LiftOkWith.bind (m31_mul_lift m4 invn hm4 hinvn); intro m5 hm5
  exact LiftOkWith.ok ⟨hm3, hm5⟩

private theorem pa_mul_by_r_lift_r (x : ProverAspis.aspis_core.field.CM31) (hx : PVQM31.CanonCM31 x) :
    LiftOk (ProverAspis.aspis_core.field.mul_by_r x)
      (AspisX1.aspis_core.field.mul_by_r (trCM31 x)) := by
  unfold ProverAspis.aspis_core.field.mul_by_r AspisX1.aspis_core.field.mul_by_r
  simp only [trCM31]
  apply LiftOkWith.bind (m31_double_lift x.a hx.1); intro m hm
  apply LiftOkWith.bind (m31_sub_lift m x.b hm hx.2); intro m1 hm1
  apply LiftOkWith.bind (m31_double_lift x.b hx.2); intro m2 hm2
  apply LiftOkWith.bind (m31_add_lift x.a m2 hx.1 hm2); intro m3 hm3
  exact liftOk_ok rfl ⟨hm1, hm3⟩

private theorem pa_qm31_try_inv_lift_r (x : ProverAspis.aspis_core.field.QM31) (hx : PVQM31.CanonQM31 x) :
    LiftOk (ProverAspis.aspis_core.field.QM31.try_inv x)
      (AspisX1.aspis_core.field.QM31.try_inv (trQM31 x)) := by
  unfold ProverAspis.aspis_core.field.QM31.try_inv AspisX1.aspis_core.field.QM31.try_inv
  have hiz : ProverAspis.aspis_core.field.QM31.is_zero x =
      AspisX1.aspis_core.field.QM31.is_zero (trQM31 x) := by
    unfold ProverAspis.aspis_core.field.QM31.is_zero AspisX1.aspis_core.field.QM31.is_zero
      ProverAspis.aspis_core.field.CM31.is_zero AspisX1.aspis_core.field.CM31.is_zero; rfl
  rw [← hiz]
  apply LiftOkWith.bind_eq; intro b
  cases b with
  | true => exact LiftOkWith.ok trivial
  | false =>
      simp only [trQM31]
      apply LiftOkWith.bind (pa_cm31_square_lift_r x.c0 hx.1); intro c hc
      apply LiftOkWith.bind (pa_cm31_square_lift_r x.c1 hx.2); intro c1 hc1
      apply LiftOkWith.bind (pa_mul_by_r_lift_r c1 hc1); intro c2 hc2
      apply LiftOkWith.bind (cm31_sub_lift c c2 hc hc2); intro norm hnorm
      apply LiftOkWith.bind (pa_cm31_inv_lift_r norm hnorm); intro invn hinvn
      apply LiftOkWith.bind (pa_cm31_mul_lift_r x.c0 invn hx.1 hinvn); intro c3 hc3
      apply LiftOkWith.bind (pa_cm31_neg_lift_r x.c1 hx.2); intro c4 hc4
      apply LiftOkWith.bind (pa_cm31_mul_lift_r c4 invn hc4 hinvn); intro c5 hc5
      exact LiftOkWith.ok ⟨hc3, hc5⟩

private theorem pa_secure_circle_point_lift_r (p : ProverAspis.aspis_core.field.QM31)
    (hp : PVQM31.CanonQM31 p) :
    LiftOk (ProverAspis.aspis_core.circle.secure_circle_point_from_parameter p)
      (AspisX1.aspis_core.circle.secure_circle_point_from_parameter (trQM31 p)) := by
  unfold ProverAspis.aspis_core.circle.secure_circle_point_from_parameter
    AspisX1.aspis_core.circle.secure_circle_point_from_parameter
  apply LiftOkWith.bind (qm31_square_lift p hp); intro sq hsq
  dsimp only [HasTr.tr]; rw [← trQM31_one_rs]
  apply LiftOkWith.bind (qm31_add_lift ProverAspis.aspis_core.field.QM31.ONE sq canon_qm31_one hsq)
  intro q hq
  apply LiftOkWith.bind (pa_qm31_try_inv_lift_r q hq); intro o ho
  cases o with
  | none => exact LiftOkWith.ok trivial
  | some v =>
      apply LiftOkWith.bind (qm31_sub_lift ProverAspis.aspis_core.field.QM31.ONE sq canon_qm31_one hsq)
      intro q1 hq1
      apply LiftOkWith.bind (qm31_mul_lift q1 v hq1 ho); intro q2 hq2
      apply LiftOkWith.bind (qm31_add_lift p p hp hp); intro q3 hq3
      apply LiftOkWith.bind (qm31_mul_lift q3 v hq3 ho); intro q4 hq4
      exact LiftOkWith.ok ⟨hq2, hq4⟩

private theorem pa_secure_ood_circle_point_lift_r (p : ProverAspis.aspis_core.field.QM31)
    (hp : PVQM31.CanonQM31 p) :
    LiftOk (ProverAspis.aspis_core.circle.secure_ood_circle_point_from_parameter p)
      (AspisX1.aspis_core.circle.secure_ood_circle_point_from_parameter (trQM31 p)) := by
  unfold ProverAspis.aspis_core.circle.secure_ood_circle_point_from_parameter
    AspisX1.aspis_core.circle.secure_ood_circle_point_from_parameter
  apply LiftOkWith.bind (pa_secure_circle_point_lift_r p hp); intro r hr
  apply LiftOkWith.bind (LiftOk.try_branch r hr)
  intro cf hcf
  cases cf with
  | Break residual => exact LiftOk.from_residual residual
  | Continue val =>
      dsimp only [HasTr.tr, trSecureCirclePoint, trQM31]
      have hzero : AspisX1.aspis_core.field.CM31.ZERO = trCM31 ProverAspis.aspis_core.field.CM31.ZERO := by
        unfold AspisX1.aspis_core.field.CM31.ZERO ProverAspis.aspis_core.field.CM31.ZERO; rfl
      rw [hzero, ← pa_cm31_eq_eq_rs]
      apply LiftOkWith.bind_eq; intro b
      cases b with
      | true => exact liftOk_ok rfl trivial
      | false => exact liftOk_ok rfl hcf

private theorem pa_circle_fallback_params_tr_r :
    AspisX1.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS =
      mapArray trQM31 ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS := by
  apply array_eq_of_val_eq_l
  unfold AspisX1.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS
    ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS
    AspisX1.aspis_core.field.CM31.ZERO ProverAspis.aspis_core.field.CM31.ZERO
    AspisX1.aspis_core.field.CM31.ONE ProverAspis.aspis_core.field.CM31.ONE
  simp [mapArray_val, Array.make, trQM31, trCM31]

private theorem pa_circle_fallback_params_canon_r :
    HasCanon.canon ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS := by
  intro q hq
  have hval : ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS.val =
      [ { c0 := { a := 0#u32, b := 0#u32 }, c1 := { a := 1#u32, b := 0#u32 } }
      , { c0 := { a := 1#u32, b := 0#u32 }, c1 := { a := 1#u32, b := 0#u32 } } ] := by
    unfold ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS
      ProverAspis.aspis_core.field.CM31.ZERO ProverAspis.aspis_core.field.CM31.ONE
    rfl
  change q ∈ ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS.val at hq
  rw [hval] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;>
    exact ⟨⟨by show _ < 2147483647; decide, by show _ < 2147483647; decide⟩,
           ⟨by show _ < 2147483647; decide, by show _ < 2147483647; decide⟩⟩

private theorem pa_circle_fallback_point_lift_r (sample : Usize) :
    LiftOk (ProverAspis.aspis_core.transcript.circle_fallback_point sample)
      (AspisX1.aspis_core.transcript.circle_fallback_point sample) := by
  unfold ProverAspis.aspis_core.transcript.circle_fallback_point
    AspisX1.aspis_core.transcript.circle_fallback_point
  apply LiftOkWith.bind_eq; intro i
  rw [pa_circle_fallback_params_tr_r]
  apply LiftOkWith.bind (LiftOk.array_index_usize
    ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS i pa_circle_fallback_params_canon_r)
  intro param hparam
  apply LiftOkWith.bind (pa_secure_ood_circle_point_lift_r param hparam); intro r hr
  cases r with
  | Ok pt => exact liftOk_ok rfl hr
  | Err _ =>
      exact liftOk_ok (by simp [HasTr.tr, trSecureCirclePoint, trQM31_one_rs, trQM31_zero_l])
        ⟨canon_qm31_one, canon_qm31_zero⟩

/-- Forward `circle_sample` bridge using ONLY the adopted prover row
`A7-4: PTOP.R2L.S57.StdResultUnwrapOrElseCircle` (instead of polymorphic `PAUnwrapOrElse`). -/
theorem pa_circle_sample_lift_adopted
    (block : Array U8 32#usize) (row : ProverAspis.aspis_core.r0_transcript.CircleRow) :
    LiftOk (ProverAspis.sampler.circle_sample block row)
      (AspisX1.aspis_r1_cost_probe.sampler.circle_sample block (trCircleRow row)) := by
  unfold ProverAspis.sampler.circle_sample AspisX1.aspis_r1_cost_probe.sampler.circle_sample
  apply LiftOkWith.bind (sampler_qm31_sample_lift block); intro q hq
  apply LiftOkWith.bind (pa_secure_ood_circle_point_lift_r q hq); intro r hr
  cases r with
  | Ok pt => exact liftOk_ok rfl hr
  | Err e =>
      dsimp only
      cases row <;> (simp only [trCircleRow, bind_ok]; exact pa_circle_fallback_point_lift_r _)

/-! ## 2. Reverse `circle_sample` & `circle_validated` Using Adopted `StdResultUnwrapOrElseCircle` -/

private theorem pa_m31_reduce_u64_rev_r (x : U64) :
    RevLiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.M31.reduce_u64 x)
      (AspisX1.aspis_core.field.M31.reduce_u64 x) := by
  have heq : AspisX1.aspis_core.field.M31.reduce_u64 x =
      ProverAspis.aspis_core.field.M31.reduce_u64 x := by
    unfold ProverAspis.aspis_core.field.M31.reduce_u64 AspisX1.aspis_core.field.M31.reduce_u64
      ProverAspis.aspis_core.field.reduce_u64 AspisX1.aspis_core.field.reduce_u64
    simp only [pa_P_eq_x1]
  intro b hb
  rw [heq] at hb
  refine ⟨b, hb, rfl, ?_⟩
  have hx1 : AspisX1.aspis_core.field.reduce_u64 x = ok b := by
    have h0 := heq.trans hb
    unfold AspisX1.aspis_core.field.M31.reduce_u64 at h0
    obtain ⟨i, hi, hbi⟩ := ok_of_bind_ok_l h0
    have := ok_inj_l hbi; subst this; exact hi
  obtain ⟨z, hz, cz, _⟩ := AspisRefine.reduce_u64_refines x
  have hbz : b = z := ok_inj_l (hx1.symm.trans hz)
  exact hbz ▸ cz

private theorem pa_m31_inv_rev_r (a : U32) (ha : PVQM31.CanonM31 a) :
    RevLiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.M31.inv a)
      (AspisX1.aspis_core.field.M31.inv a) := by
  intro b hb
  have hne : a.val ≠ 0 := by
    intro h0
    have ha0 : a = 0#u32 := UScalar.eq_of_val_eq (by simpa using h0)
    subst ha0
    unfold AspisX1.aspis_core.field.M31.inv at hb
    simp [massert] at hb
  have heq : ProverAspis.aspis_core.field.M31.inv a = AspisX1.aspis_core.field.M31.inv a :=
    eq_aspis_core_field_M31_inv a
  have hne_abs : AspisRefine.absM31 a ≠ 0 := by
    intro habs
    apply hne
    have hmod : a.val % 2147483647 = 0 := by
      have hdvd := (ZMod.natCast_eq_zero_iff a.val 2147483647).mp habs
      exact Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.mod_eq_of_lt ha] at hmod; exact hmod
  obtain ⟨z, hz, cz, _⟩ := AspisRefine.m31_inv_refines a ha hne_abs
  have hbz : b = z := ok_inj_l (hb.symm.trans hz)
  exact ⟨b, heq.trans hb, rfl, hbz ▸ cz⟩

private theorem pa_cm31_neg_rev_r (x : ProverAspis.aspis_core.field.CM31) (hx : PVQM31.CanonCM31 x) :
    RevLiftOk (ProverAspis.aspis_core.field.CM31.neg x)
      (AspisX1.aspis_core.field.CM31.neg (trCM31 x)) := by
  unfold ProverAspis.aspis_core.field.CM31.neg AspisX1.aspis_core.field.CM31.neg
  apply RevLiftOkWith.bind (pa_m31_neg_rev x.a hx.1); intro m hm
  apply RevLiftOkWith.bind (pa_m31_neg_rev x.b hx.2); intro m1 hm1
  exact RevLiftOkWith.ok rfl ⟨hm, hm1⟩

private theorem pa_cm31_square_rev_r (x : ProverAspis.aspis_core.field.CM31) (hx : PVQM31.CanonCM31 x) :
    RevLiftOk (ProverAspis.aspis_core.field.CM31.square x)
      (AspisX1.aspis_core.field.CM31.square (trCM31 x)) := by
  unfold ProverAspis.aspis_core.field.CM31.square AspisX1.aspis_core.field.CM31.square
  rw [← pa_P_eq_x1]; simp only [trCM31, Aeneas.Std.lift, bind_ok]
  apply RevLiftOkWith.bind (pa_m31_reduce_u64_rev_r _); intro m hm
  apply RevLiftOkWith.bind (m31_mul_rev x.a x.b hx.1 hx.2); intro m1 hm1
  apply RevLiftOkWith.bind (m31_double_rev m1 hm1); intro m2 hm2
  exact RevLiftOkWith.ok rfl ⟨hm, hm2⟩

private theorem pa_cm31_mul_rev_r (x y : ProverAspis.aspis_core.field.CM31)
    (hx : PVQM31.CanonCM31 x) (hy : PVQM31.CanonCM31 y) :
    RevLiftOk (ProverAspis.aspis_core.field.CM31.mul x y)
      (AspisX1.aspis_core.field.CM31.mul (trCM31 x) (trCM31 y)) := by
  unfold ProverAspis.aspis_core.field.CM31.mul AspisX1.aspis_core.field.CM31.mul
  simp only [trCM31, Aeneas.Std.lift, bind_ok]
  apply RevLiftOkWith.bind (m31_mul_rev x.a y.a hx.1 hy.1); intro m0 hm0
  apply RevLiftOkWith.bind (m31_mul_rev x.b y.b hx.2 hy.2); intro m1 hm1
  apply RevLiftOkWith.bind (pa_m31_reduce_u64_rev_r _); intro m2 hm2
  apply RevLiftOkWith.bind (m31_sub_rev m0 m1 hm0 hm1); intro m hm
  apply RevLiftOkWith.bind (m31_sub_rev m2 m0 hm2 hm0); intro m3 hm3
  apply RevLiftOkWith.bind (m31_sub_rev m3 m1 hm3 hm1); intro m4 hm4
  exact RevLiftOkWith.ok rfl ⟨hm, hm4⟩

private theorem pa_cm31_inv_rev_r (x : ProverAspis.aspis_core.field.CM31) (hx : PVQM31.CanonCM31 x) :
    RevLiftOk (ProverAspis.aspis_core.field.CM31.inv x)
      (AspisX1.aspis_core.field.CM31.inv (trCM31 x)) := by
  unfold ProverAspis.aspis_core.field.CM31.inv AspisX1.aspis_core.field.CM31.inv
  simp only [trCM31]
  apply RevLiftOkWith.bind (m31_mul_rev x.a x.a hx.1 hx.1); intro m hm
  apply RevLiftOkWith.bind (m31_mul_rev x.b x.b hx.2 hx.2); intro m1 hm1
  apply RevLiftOkWith.bind (m31_add_rev m m1 hm hm1); intro m2 hm2
  apply RevLiftOkWith.bind (pa_m31_inv_rev_r m2 hm2); intro invn hinvn
  apply RevLiftOkWith.bind (m31_mul_rev x.a invn hx.1 hinvn); intro m3 hm3
  apply RevLiftOkWith.bind (pa_m31_neg_rev x.b hx.2); intro m4 hm4
  apply RevLiftOkWith.bind (m31_mul_rev m4 invn hm4 hinvn); intro m5 hm5
  exact RevLiftOkWith.ok rfl ⟨hm3, hm5⟩

private theorem pa_mul_by_r_rev_r (x : ProverAspis.aspis_core.field.CM31) (hx : PVQM31.CanonCM31 x) :
    RevLiftOk (ProverAspis.aspis_core.field.mul_by_r x)
      (AspisX1.aspis_core.field.mul_by_r (trCM31 x)) := by
  unfold ProverAspis.aspis_core.field.mul_by_r AspisX1.aspis_core.field.mul_by_r
  simp only [trCM31]
  apply RevLiftOkWith.bind (m31_double_rev x.a hx.1); intro m hm
  apply RevLiftOkWith.bind (m31_sub_rev m x.b hm hx.2); intro m1 hm1
  apply RevLiftOkWith.bind (m31_double_rev x.b hx.2); intro m2 hm2
  apply RevLiftOkWith.bind (m31_add_rev x.a m2 hx.1 hm2); intro m3 hm3
  exact RevLiftOkWith.ok rfl ⟨hm1, hm3⟩

private theorem pa_qm31_try_inv_rev_r (x : ProverAspis.aspis_core.field.QM31) (hx : PVQM31.CanonQM31 x) :
    RevLiftOk (ProverAspis.aspis_core.field.QM31.try_inv x)
      (AspisX1.aspis_core.field.QM31.try_inv (trQM31 x)) := by
  unfold ProverAspis.aspis_core.field.QM31.try_inv AspisX1.aspis_core.field.QM31.try_inv
  have hiz : ProverAspis.aspis_core.field.QM31.is_zero x =
      AspisX1.aspis_core.field.QM31.is_zero (trQM31 x) := by
    unfold ProverAspis.aspis_core.field.QM31.is_zero AspisX1.aspis_core.field.QM31.is_zero
      ProverAspis.aspis_core.field.CM31.is_zero AspisX1.aspis_core.field.CM31.is_zero; rfl
  rw [← hiz]
  apply RevLiftOkWith.bind_eq; intro b
  cases b with
  | true => exact RevLiftOkWith.ok rfl trivial
  | false =>
    simp only [trQM31]
    apply RevLiftOkWith.bind (pa_cm31_square_rev_r x.c0 hx.1); intro c hc
    apply RevLiftOkWith.bind (pa_cm31_square_rev_r x.c1 hx.2); intro c1 hc1
    apply RevLiftOkWith.bind (pa_mul_by_r_rev_r c1 hc1); intro c2 hc2
    apply RevLiftOkWith.bind (cm31_sub_rev c c2 hc hc2); intro norm hnorm
    apply RevLiftOkWith.bind (pa_cm31_inv_rev_r norm hnorm); intro invn hinvn
    apply RevLiftOkWith.bind (pa_cm31_mul_rev_r x.c0 invn hx.1 hinvn); intro c3 hc3
    apply RevLiftOkWith.bind (pa_cm31_neg_rev_r x.c1 hx.2); intro c4 hc4
    apply RevLiftOkWith.bind (pa_cm31_mul_rev_r c4 invn hc4 hinvn); intro c5 hc5
    exact RevLiftOkWith.ok rfl ⟨hc3, hc5⟩

private theorem pa_secure_circle_point_rev_r (p : ProverAspis.aspis_core.field.QM31)
    (hp : PVQM31.CanonQM31 p) :
    RevLiftOk (ProverAspis.aspis_core.circle.secure_circle_point_from_parameter p)
      (AspisX1.aspis_core.circle.secure_circle_point_from_parameter (trQM31 p)) := by
  unfold ProverAspis.aspis_core.circle.secure_circle_point_from_parameter
    AspisX1.aspis_core.circle.secure_circle_point_from_parameter
  apply RevLiftOkWith.bind (qm31_square_rev p hp); intro sq hsq
  dsimp only [HasTr.tr]; rw [← trQM31_one_rs]
  apply RevLiftOkWith.bind (qm31_add_rev ProverAspis.aspis_core.field.QM31.ONE sq canon_qm31_one hsq)
  intro q hq
  apply RevLiftOkWith.bind (pa_qm31_try_inv_rev_r q hq); intro o ho
  cases o with
  | none => exact RevLiftOkWith.ok rfl trivial
  | some v =>
    apply RevLiftOkWith.bind (qm31_sub_rev ProverAspis.aspis_core.field.QM31.ONE sq canon_qm31_one hsq)
    intro q1 hq1
    apply RevLiftOkWith.bind (qm31_mul_rev q1 v hq1 ho); intro q2 hq2
    apply RevLiftOkWith.bind (qm31_add_rev p p hp hp); intro q3 hq3
    apply RevLiftOkWith.bind (qm31_mul_rev q3 v hq3 ho); intro q4 hq4
    exact RevLiftOkWith.ok rfl ⟨hq2, hq4⟩

private theorem pa_secure_ood_circle_point_rev_r (p : ProverAspis.aspis_core.field.QM31)
    (hp : PVQM31.CanonQM31 p) :
    RevLiftOk (ProverAspis.aspis_core.circle.secure_ood_circle_point_from_parameter p)
      (AspisX1.aspis_core.circle.secure_ood_circle_point_from_parameter (trQM31 p)) := by
  unfold ProverAspis.aspis_core.circle.secure_ood_circle_point_from_parameter
    AspisX1.aspis_core.circle.secure_ood_circle_point_from_parameter
  apply RevLiftOkWith.bind (pa_secure_circle_point_rev_r p hp); intro r hr
  apply RevLiftOkWith.bind (RevLiftOk.try_branch r hr); intro cf hcf
  cases cf with
  | Break res => exact RevLiftOk.from_residual res
  | Continue val =>
    dsimp only [HasTr.tr, trSecureCirclePoint, trQM31]
    have hzero : AspisX1.aspis_core.field.CM31.ZERO = trCM31 ProverAspis.aspis_core.field.CM31.ZERO := by
      unfold AspisX1.aspis_core.field.CM31.ZERO ProverAspis.aspis_core.field.CM31.ZERO; rfl
    rw [hzero, ← pa_cm31_eq_eq_rs]
    apply RevLiftOkWith.bind_eq; intro b
    cases b with
    | true => exact RevLiftOkWith.ok rfl trivial
    | false => exact RevLiftOkWith.ok rfl hcf

private theorem pa_circle_fallback_point_rev_r (sample : Usize) :
    RevLiftOk (ProverAspis.aspis_core.transcript.circle_fallback_point sample)
      (AspisX1.aspis_core.transcript.circle_fallback_point sample) := by
  unfold ProverAspis.aspis_core.transcript.circle_fallback_point
    AspisX1.aspis_core.transcript.circle_fallback_point
  apply RevLiftOkWith.bind_eq; intro i
  rw [pa_circle_fallback_params_tr_r]
  apply RevLiftOkWith.bind (RevLiftOk.array_index_usize
    ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS i pa_circle_fallback_params_canon_r)
  intro param hparam
  apply RevLiftOkWith.bind (pa_secure_ood_circle_point_rev_r param hparam); intro r hr
  cases r with
  | Ok pt => exact RevLiftOkWith.ok rfl hr
  | Err _ =>
    exact RevLiftOkWith.ok
      (by simp [HasTr.tr, trSecureCirclePoint, trQM31_one_rs, trQM31_zero_l])
      ⟨canon_qm31_one, canon_qm31_zero⟩

/-- Reverse `circle_sample` bridge using ONLY the adopted prover row
`A7-4: PTOP.R2L.S57.StdResultUnwrapOrElseCircle` (instead of polymorphic `PAUnwrapOrElse`). -/
theorem pa_circle_sample_rev_adopted
    (block : Array U8 32#usize) (row : ProverAspis.aspis_core.r0_transcript.CircleRow) :
    RevLiftOk (ProverAspis.sampler.circle_sample block row)
      (AspisX1.aspis_r1_cost_probe.sampler.circle_sample block (trCircleRow row)) := by
  unfold ProverAspis.sampler.circle_sample AspisX1.aspis_r1_cost_probe.sampler.circle_sample
  apply RevLiftOkWith.bind (sampler_qm31_sample_rev block); intro q hq
  apply RevLiftOkWith.bind (pa_secure_ood_circle_point_rev_r q hq); intro r hr
  cases r with
  | Ok pt => exact RevLiftOkWith.ok rfl hr
  | Err _ =>
    dsimp only
    cases row <;> (simp only [trCircleRow, bind_ok]; exact pa_circle_fallback_point_rev_r _)

/-- Reverse `circle_validated` bridge using ONLY adopted `A7-4: StdResultUnwrapOrElseCircle`. -/
theorem pa_circle_validated_rev_adopted
    {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.r1_wire.SemanticTranscript H1) (ht : t.hash = h1)
    (rec : ProverAspis.r1_wire.ValidatedRecord)
    (hrow2526 : rec.row = 25#u8 ∨ rec.row = 26#u8)
    (z_x1 : AspisX1.aspis_core.circle.SecureCirclePoint)
    (t'_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript H2)
    (hx1 : AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated d2
      (trSemanticTranscript h2 t) (trValidatedRecord rec) = ok (.Ok z_x1, t'_x1)) :
    ∃ z_pa t'_pa,
      ProverAspis.r1_wire.SemanticTranscript.circle_validated d1 t rec = ok (.Ok z_pa, t'_pa) ∧
      trSecureCirclePoint z_pa = z_x1 ∧ trSemanticTranscript h2 t'_pa = t'_x1 ∧
      HasCanon.canon z_pa ∧ t'_pa.hash = h1 := by
  rcases rec with ⟨row, framed⟩
  dsimp only at hrow2526
  rcases hrow2526 with rfl | rfl
  · dsimp only [trValidatedRecord] at hx1
    rw [circle_validated_row25_x1] at hx1
    rw [circle_validated_row25_pa]
    obtain ⟨⟨r_x1, t1_x1⟩, hr_x1, hx1⟩ := ok_of_bind_ok_l hx1
    obtain ⟨⟨r_pa, t1_pa⟩, hr_pa, htr_r, ht1_h⟩ :=
      pa_sample_block_validated_rev hd t ht 25#u8 framed (r_x1, t1_x1) hr_x1
    have htr1 : mapCoreResult id trR1WireError r_pa = r_x1 := congrArg Prod.fst htr_r
    have htr2 : trSemanticTranscript h2 t1_pa = t1_x1 := congrArg Prod.snd htr_r
    subst htr1; subst htr2
    rw [hr_pa, bind_ok]
    cases r_pa with
    | Err _ => simp [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] at hx1
    | Ok blk =>
      dsimp only [mapCoreResult] at hx1
      rw [let_prod_branch_ok_rs] at hx1 ⊢; dsimp only at hx1 ⊢
      obtain ⟨scp_x1, hscp_x1, hx1⟩ := ok_of_bind_ok_l hx1
      obtain ⟨scp_pa, hscp_pa, hscp_tr, hscp_c⟩ :=
        pa_circle_sample_rev_adopted blk .First scp_x1 hscp_x1
      rw [hscp_pa, bind_ok]
      have heq := ok_inj_l hx1
      have h1' : scp_x1 = z_x1 := by injection heq with h1 _; injection h1
      have h2' : trSemanticTranscript h2 t1_pa = t'_x1 := by injection heq
      exact ⟨scp_pa, t1_pa, rfl, hscp_tr.trans h1', h2', hscp_c, ht1_h⟩
  · dsimp only [trValidatedRecord] at hx1
    rw [circle_validated_row26_x1] at hx1
    rw [circle_validated_row26_pa]
    obtain ⟨⟨r_x1, t1_x1⟩, hr_x1, hx1⟩ := ok_of_bind_ok_l hx1
    obtain ⟨⟨r_pa, t1_pa⟩, hr_pa, htr_r, ht1_h⟩ :=
      pa_sample_block_validated_rev hd t ht 26#u8 framed (r_x1, t1_x1) hr_x1
    have htr1 : mapCoreResult id trR1WireError r_pa = r_x1 := congrArg Prod.fst htr_r
    have htr2 : trSemanticTranscript h2 t1_pa = t1_x1 := congrArg Prod.snd htr_r
    subst htr1; subst htr2
    rw [hr_pa, bind_ok]
    cases r_pa with
    | Err _ => simp [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] at hx1
    | Ok blk =>
      dsimp only [mapCoreResult] at hx1
      rw [let_prod_branch_ok_rs] at hx1 ⊢; dsimp only at hx1 ⊢
      obtain ⟨scp_x1, hscp_x1, hx1⟩ := ok_of_bind_ok_l hx1
      obtain ⟨scp_pa, hscp_pa, hscp_tr, hscp_c⟩ :=
        pa_circle_sample_rev_adopted blk .Second scp_x1 hscp_x1
      rw [hscp_pa, bind_ok]
      have heq := ok_inj_l hx1
      have h1' : scp_x1 = z_x1 := by injection heq with h1 _; injection h1
      have h2' : trSemanticTranscript h2 t1_pa = t'_x1 := by injection heq
      exact ⟨scp_pa, t1_pa, rfl, hscp_tr.trans h1', h2', hscp_c, ht1_h⟩

#print axioms pa_circle_sample_lift_adopted
#print axioms pa_circle_sample_rev_adopted
#print axioms pa_circle_validated_rev_adopted

end CpRows
end
