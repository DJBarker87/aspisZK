import PlatformWord
import CpLinkVerifyLift

/-! # Cross-Emission Bridge for `final_sumcheck_checks` Sub-Stages (Part 1)

Proves canonical-preserving cross-emission equivalence (`ProverAspis` → `AspisX1`) for:
1. `fast_pairing.{EbyKDot, KbyKDot}.{new, push, finish}` (0-diff, preserving `CanonWide` / `CanonQM31`)
2. `verifier.candidate.one_tx.final_message_at` (0-diff, preserving `CanonWide`)
3. `verifier.candidate.one_tx.final_rounds` (0-diff up to `WideExact.mul_qm31` + `Transcript.scalar_k`)
4. `verifier.candidate.one_tx.equality_tables` (0-diff up to `QM31.mul`, including `core.array.from_fn`)

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace CpLink.VerifyBridge

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8

theorem LiftOk.loop {α β γ δ : Type} [HasTr α β] [HasCanon α] [HasTr γ δ] [HasCanon γ]
    {b1 : α → Result (ControlFlow α γ)} {b2 : β → Result (ControlFlow β δ)}
    (hb : ∀ s, HasCanon.canon s → LiftOk (b1 s) (b2 (HasTr.tr s)))
    (s0 : α) (hs0 : HasCanon.canon s0) :
    LiftOk (Aeneas.Std.loop b1 s0) (Aeneas.Std.loop b2 (HasTr.tr s0)) :=
  LiftOkWith.loop hb s0 hs0

/-! ## Section 1: `fast_pairing` Cross-Emission Bridge (0-Diff, Explicit Unfolding) -/

theorem pa_fast_pairing_P_eq_x1 :
    ProverAspis.fast_pairing.canonical.P =
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.P := by
  unfold ProverAspis.fast_pairing.canonical.P AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.P
  rfl

theorem pa_fast_pairing_MAX_TERMS_eq_x1 :
    ProverAspis.fast_pairing.MAX_TERMS =
    AspisX1.aspis_r1_cost_probe.fast_pairing.MAX_TERMS := by
  unfold ProverAspis.fast_pairing.MAX_TERMS AspisX1.aspis_r1_cost_probe.fast_pairing.MAX_TERMS
  rfl

theorem pa_fast_pairing_raw_PP_eq_x1 :
    ProverAspis.fast_pairing.canonical.Q.raw.PP =
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Q.raw.PP := by
  unfold ProverAspis.fast_pairing.canonical.Q.raw.PP
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Q.raw.PP
  rw [pa_fast_pairing_P_eq_x1]

theorem pa_fast_pairing_reduce_eq_x1 (x : U64) :
    ProverAspis.fast_pairing.canonical.reduce x =
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.reduce x := by
  unfold ProverAspis.fast_pairing.canonical.reduce
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.reduce
  rw [pa_fast_pairing_P_eq_x1]

theorem pa_fast_pairing_raw_closure_eq_x1 (u : Unit) (x : U64) :
    ProverAspis.fast_pairing.canonical.Q.raw.closure.Insts.CoreOpsFunctionFnTupleU64U64.call u x =
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Q.raw.closure.Insts.CoreOpsFunctionFnTupleU64U64.call u x := by
  unfold ProverAspis.fast_pairing.canonical.Q.raw.closure.Insts.CoreOpsFunctionFnTupleU64U64.call
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Q.raw.closure.Insts.CoreOpsFunctionFnTupleU64U64.call
  simp only [pa_fast_pairing_P_eq_x1]

theorem pa_fast_pairing_raw_eq_x1 (x y : Array U32 4#usize) :
    ProverAspis.fast_pairing.canonical.Q.raw x y =
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Q.raw x y := by
  unfold ProverAspis.fast_pairing.canonical.Q.raw
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Q.raw
  simp only [pa_fast_pairing_raw_PP_eq_x1, pa_fast_pairing_P_eq_x1, pa_fast_pairing_raw_closure_eq_x1]

theorem pa_fast_pairing_from_limbs_eq_x1 (x : Array U32 4#usize) :
    ProverAspis.fast_pairing.canonical.Q.from_limbs x =
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Q.from_limbs x := by
  unfold ProverAspis.fast_pairing.canonical.Q.from_limbs
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Q.from_limbs
  simp only [pa_fast_pairing_P_eq_x1]

theorem pa_fast_pairing_limbs_of_eq_x1 (k : ProverAspis.aspis_core.field.QM31) :
    ProverAspis.fast_pairing.limbs_of k =
    AspisX1.aspis_r1_cost_probe.fast_pairing.limbs_of (trQM31 k) := by
  unfold ProverAspis.fast_pairing.limbs_of AspisX1.aspis_r1_cost_probe.fast_pairing.limbs_of
    trQM31 trCM31
  rfl

theorem pa_fast_pairing_checked_q_eq_x1 (k : ProverAspis.aspis_core.field.QM31) :
    ProverAspis.fast_pairing.checked_q k =
    AspisX1.aspis_r1_cost_probe.fast_pairing.checked_q (trQM31 k) := by
  unfold ProverAspis.fast_pairing.checked_q AspisX1.aspis_r1_cost_probe.fast_pairing.checked_q
  rw [pa_fast_pairing_limbs_of_eq_x1]
  simp only [pa_fast_pairing_from_limbs_eq_x1]
  rfl

theorem pa_wide_to_limbs_eq_x1 (w : ProverAspis.aspis_core.field.wide_exact.WideExact) :
    ProverAspis.aspis_core.field.wide_exact.WideExact.to_limbs w =
    AspisX1.aspis_core.field.wide_exact.WideExact.to_limbs (trWideExact w) := by
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.to_limbs
    AspisX1.aspis_core.field.wide_exact.WideExact.to_limbs
    trWideExact trQM31 trCM31
  rfl

theorem pa_fast_pairing_from_wide_eq_x1 (w : ProverAspis.aspis_core.field.wide_exact.WideExact) :
    ProverAspis.fast_pairing.canonical.Q.from_wide w =
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Q.from_wide (trWideExact w) := by
  unfold ProverAspis.fast_pairing.canonical.Q.from_wide
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Q.from_wide
  rw [pa_wide_to_limbs_eq_x1]

theorem pa_fast_dot_new_eq_x1 :
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.new =
    mapRes trFastDot ProverAspis.fast_pairing.canonical.Dot.new := by
  unfold AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.new
    ProverAspis.fast_pairing.canonical.Dot.new trFastDot
  simp only [mapRes_ok]

private theorem pa_fast_dot_push_loop_lift (iter : core.ops.range.Range Usize)
    (d : ProverAspis.fast_pairing.canonical.Dot) (raw : Array U64 4#usize) :
    LiftOk
      (ProverAspis.fast_pairing.canonical.Dot.push_loop iter d raw)
      (AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.push_loop iter (HasTr.tr d) raw) := by
  unfold ProverAspis.fast_pairing.canonical.Dot.push_loop
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.push_loop
  refine LiftOk.loop ?_ (iter, d) ⟨trivial, trivial⟩
  intro ⟨it1, d1⟩ _
  unfold ProverAspis.fast_pairing.canonical.Dot.push_loop.body
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.push_loop.body
  dsimp only [HasTr.tr, trFastDot]
  apply LiftOkWith.bind_eq; intro ⟨o, it2⟩
  cases o with
  | none => exact LiftOkWith.ok (a := ControlFlow.done d1) trivial
  | some j =>
    apply LiftOkWith.bind_eq; intro i
    apply LiftOkWith.bind_eq; intro i1
    simp only [Aeneas.Std.lift, bind_ok, ← pa_fast_pairing_P_eq_x1]
    apply LiftOkWith.bind_eq; intro a
    exact LiftOkWith.ok
      (a := ControlFlow.cont (it2, (⟨a⟩ : ProverAspis.fast_pairing.canonical.Dot)))
      ⟨trivial, trivial⟩

theorem pa_fast_dot_push_lift (d : ProverAspis.fast_pairing.canonical.Dot)
    (x y : Array U32 4#usize) :
    LiftOk
      (ProverAspis.fast_pairing.canonical.Dot.push d x y)
      (AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.push (HasTr.tr d) x y) := by
  unfold ProverAspis.fast_pairing.canonical.Dot.push
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.push
  rw [← pa_fast_pairing_raw_eq_x1]
  apply LiftOkWith.bind_eq; intro raw
  exact pa_fast_dot_push_loop_lift { start := 0#usize, «end» := 4#usize } d raw

theorem pa_fast_dot_finish_eq_x1 (d : ProverAspis.fast_pairing.canonical.Dot) :
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.finish (trFastDot d) =
    ProverAspis.fast_pairing.canonical.Dot.finish d := by
  unfold AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.finish
    ProverAspis.fast_pairing.canonical.Dot.finish trFastDot
  dsimp only
  simp only [pa_fast_pairing_reduce_eq_x1]

theorem pa_fast_qm31_of_eq_x1 (q : Array U32 4#usize) :
    AspisX1.aspis_r1_cost_probe.fast_pairing.qm31_of q =
    mapRes trQM31 (ProverAspis.fast_pairing.qm31_of q) := by
  unfold AspisX1.aspis_r1_cost_probe.fast_pairing.qm31_of ProverAspis.fast_pairing.qm31_of
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Q.limbs
    ProverAspis.fast_pairing.canonical.Q.limbs trQM31 trCM31
  simp only [mapRes_bind, mapRes_ok]

theorem pa_wide_from_limbs_eq_x1 (a : Array U32 8#usize) :
    AspisX1.aspis_core.field.wide_exact.WideExact.from_limbs a =
    mapRes (Option.map trWideExact)
      (ProverAspis.aspis_core.field.wide_exact.WideExact.from_limbs a) := by
  unfold AspisX1.aspis_core.field.wide_exact.WideExact.from_limbs
    ProverAspis.aspis_core.field.wide_exact.WideExact.from_limbs
  rw [← pa_P_eq_x1]
  simp only [mapRes_bind, mapRes_ite, mapRes_ok, Option.map, trWideExact, trQM31, trCM31]

theorem pa_eby_new_lift :
    LiftOk ProverAspis.fast_pairing.EbyKDot.new
           AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.new := by
  intro d hd
  unfold ProverAspis.fast_pairing.EbyKDot.new at hd
  unfold AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.new
  obtain ⟨d0, hd0, hret⟩ := ok_of_bind_ok_l hd
  have h1 : AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.new = ok (trFastDot d0) := by
    rw [pa_fast_dot_new_eq_x1, hd0, mapRes_ok]
  rw [h1, bind_ok]
  have hdeq := ok_inj_l hret
  subst hdeq
  exact ⟨rfl, trivial⟩

theorem pa_eby_push_lift (d : ProverAspis.fast_pairing.EbyKDot)
    (w : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (k : ProverAspis.aspis_core.field.QM31) :
    LiftOk (ProverAspis.fast_pairing.EbyKDot.push d w k)
           (AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.push (HasTr.tr d) (HasTr.tr w) (HasTr.tr k)) := by
  unfold ProverAspis.fast_pairing.EbyKDot.push AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.push
  dsimp only [HasTr.tr, trEbyKDot]
  rw [← pa_fast_pairing_MAX_TERMS_eq_x1]
  apply LiftOkWith.ite
  · intro _
    exact LiftOkWith.ok (a := (core.result.Result.Err (), d)) ⟨trivial, trivial⟩
  · intro _
    rw [← pa_fast_pairing_from_wide_eq_x1]
    apply LiftOkWith.bind_eq; intro a
    apply LiftOkWith.bind_eq; intro v0
    apply LiftOkWith.bind_eq; intro v1
    rw [← pa_fast_pairing_checked_q_eq_x1]
    apply LiftOkWith.bind_eq; intro r
    apply LiftOkWith.bind_eq; intro cf
    cases cf with
    | Continue val =>
      apply LiftOkWith.bind (pa_fast_dot_push_lift d.c0 v0 val)
      intro c0' _
      apply LiftOkWith.bind (pa_fast_dot_push_lift d.c1 v1 val)
      intro c1' _
      simp only [Aeneas.Std.lift, bind_ok]
      exact LiftOkWith.ok
        (a := (core.result.Result.Ok (), (⟨c0', c1', Std.Usize.wrapping_add d.count 1#usize⟩ : ProverAspis.fast_pairing.EbyKDot)))
        ⟨trivial, trivial⟩
    | Break residual =>
      apply LiftOkWith.bind_eq; intro r1
      intro p hp
      have hpeq := ok_inj_l hp
      subst hpeq
      cases r1 <;> exact ⟨rfl, trivial, trivial⟩

theorem pa_eby_finish_lift (d : ProverAspis.fast_pairing.EbyKDot) :
    LiftOk (ProverAspis.fast_pairing.EbyKDot.finish d)
           (AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.finish (HasTr.tr d)) := by
  intro w hw
  have hmap : AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.finish (trEbyKDot d) =
      mapRes trWideExact (ProverAspis.fast_pairing.EbyKDot.finish d) := by
    unfold AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.finish
      ProverAspis.fast_pairing.EbyKDot.finish trEbyKDot
    dsimp only
    simp only [pa_fast_dot_finish_eq_x1, mapRes_bind]
    congr 1; funext q
    unfold AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Q.limbs
      ProverAspis.fast_pairing.canonical.Q.limbs
    simp only [mapRes_bind, pa_wide_from_limbs_eq_x1, mapRes_bind_left]
    congr 1; funext a; congr 1; funext a1; congr 1; funext b; congr 1; funext c
    congr 1; funext d0; congr 1; funext q1; congr 1; funext a2; congr 1; funext e
    congr 1; funext f; congr 1; funext g; congr 1; funext h
    congr 1; funext o
    cases o with
    | none => unfold core.option.Option.unwrap; simp [mapRes]
    | some v => unfold core.option.Option.unwrap; simp [mapRes_ok]
  refine ⟨by change AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.finish (trEbyKDot d) = ok (trWideExact w); rw [hmap, hw, mapRes_ok], ?_⟩
  unfold ProverAspis.fast_pairing.EbyKDot.finish at hw
  obtain ⟨_, _, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨_, _, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨a1, _, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨b, _, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨c, _, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨d0, _, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨_, _, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨_, _, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨e, _, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨f, _, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨g, _, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨h, _, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨o, ho, hunw⟩ := ok_of_bind_ok_l hw
  cases o with
  | none =>
    unfold core.option.Option.unwrap at hunw
    exact absurd hunw (fail_ne_ok_l _ _)
  | some w' =>
    unfold core.option.Option.unwrap at hunw
    have hweq : w' = w := ok_inj_l hunw
    subst hweq
    unfold ProverAspis.aspis_core.field.wide_exact.WideExact.from_limbs at ho
    have hp_val : ProverAspis.aspis_core.field.P.val = 2147483647 := by
      unfold ProverAspis.aspis_core.field.P; decide
    obtain ⟨l0, _, ho⟩ := ok_of_bind_ok_l ho
    split at ho; · exact absurd (ok_inj_l ho) (by intro hc; cases hc)
    rename_i hl0
    obtain ⟨l1, _, ho⟩ := ok_of_bind_ok_l ho
    split at ho; · exact absurd (ok_inj_l ho) (by intro hc; cases hc)
    rename_i hl1
    obtain ⟨l2, _, ho⟩ := ok_of_bind_ok_l ho
    split at ho; · exact absurd (ok_inj_l ho) (by intro hc; cases hc)
    rename_i hl2
    obtain ⟨l3, _, ho⟩ := ok_of_bind_ok_l ho
    split at ho; · exact absurd (ok_inj_l ho) (by intro hc; cases hc)
    rename_i hl3
    obtain ⟨l4, _, ho⟩ := ok_of_bind_ok_l ho
    split at ho; · exact absurd (ok_inj_l ho) (by intro hc; cases hc)
    rename_i hl4
    obtain ⟨l5, _, ho⟩ := ok_of_bind_ok_l ho
    split at ho; · exact absurd (ok_inj_l ho) (by intro hc; cases hc)
    rename_i hl5
    obtain ⟨l6, _, ho⟩ := ok_of_bind_ok_l ho
    split at ho; · exact absurd (ok_inj_l ho) (by intro hc; cases hc)
    rename_i hl6
    obtain ⟨l7, _, ho⟩ := ok_of_bind_ok_l ho
    split at ho; · exact absurd (ok_inj_l ho) (by intro hc; cases hc)
    rename_i hl7
    have hw_mk := Option.some.inj (ok_inj_l ho)
    subst hw_mk
    have hlt_of : ∀ x : U32, ¬ (x ≥ ProverAspis.aspis_core.field.P) → PVQM31.CanonM31 x := by
      intro x hx
      unfold PVQM31.CanonM31
      change x.val < 2147483647
      have hge_iff : ¬ (ProverAspis.aspis_core.field.P.val ≤ x.val) := hx
      omega
    exact ⟨⟨⟨hlt_of l0 hl0, hlt_of l1 hl1⟩, ⟨hlt_of l2 hl2, hlt_of l3 hl3⟩⟩,
           ⟨⟨hlt_of l4 hl4, hlt_of l5 hl5⟩, ⟨hlt_of l6 hl6, hlt_of l7 hl7⟩⟩⟩

theorem pa_kby_new_lift :
    LiftOk ProverAspis.fast_pairing.KbyKDot.new
           AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.new := by
  intro d hd
  unfold ProverAspis.fast_pairing.KbyKDot.new at hd
  unfold AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.new
  obtain ⟨d0, hd0, hret⟩ := ok_of_bind_ok_l hd
  have h1 : AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.new = ok (trFastDot d0) := by
    rw [pa_fast_dot_new_eq_x1, hd0, mapRes_ok]
  rw [h1, bind_ok]
  have hdeq := ok_inj_l hret
  subst hdeq
  exact ⟨rfl, trivial⟩

theorem pa_kby_push_lift (d : ProverAspis.fast_pairing.KbyKDot)
    (l r : ProverAspis.aspis_core.field.QM31) :
    LiftOk
      (ProverAspis.fast_pairing.KbyKDot.push d l r)
      (AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.push (HasTr.tr d) (HasTr.tr l) (HasTr.tr r)) := by
  unfold ProverAspis.fast_pairing.KbyKDot.push
    AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.push
  dsimp only [HasTr.tr, trKbyKDot]
  rw [← pa_fast_pairing_MAX_TERMS_eq_x1]
  apply LiftOkWith.ite
  · intro _; exact LiftOkWith.ok (a := (core.result.Result.Err (), d)) ⟨trivial, trivial⟩
  · intro _
    rw [← pa_fast_pairing_checked_q_eq_x1, ← pa_fast_pairing_checked_q_eq_x1]
    apply LiftOkWith.bind_eq; intro r0
    apply LiftOkWith.bind_eq; intro cf0
    cases cf0 with
    | Continue val0 =>
      apply LiftOkWith.bind_eq; intro r1
      apply LiftOkWith.bind_eq; intro cf1
      cases cf1 with
      | Continue val1 =>
        apply LiftOkWith.bind (pa_fast_dot_push_lift d.dot val0 val1); intro d1 _
        simp only [Aeneas.Std.lift, bind_ok]
        exact LiftOkWith.ok
          (a := (core.result.Result.Ok (), (⟨d1, Std.Usize.wrapping_add d.count 1#usize⟩ : ProverAspis.fast_pairing.KbyKDot)))
          ⟨trivial, trivial⟩
      | Break res1 =>
        apply LiftOkWith.bind_eq; intro r2
        intro p hp
        have hpeq := ok_inj_l hp
        subst hpeq
        cases r2 <;> exact ⟨rfl, trivial, trivial⟩
    | Break res0 =>
      apply LiftOkWith.bind_eq; intro r1
      intro p hp
      have hpeq := ok_inj_l hp
      subst hpeq
      cases r1 <;> exact ⟨rfl, trivial, trivial⟩

theorem pa_kby_finish_eq_x1 (d : ProverAspis.fast_pairing.KbyKDot) :
    AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.finish (trKbyKDot d) =
    mapRes trQM31 (ProverAspis.fast_pairing.KbyKDot.finish d) := by
  unfold AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.finish
    ProverAspis.fast_pairing.KbyKDot.finish trKbyKDot
  dsimp only
  simp only [pa_fast_dot_finish_eq_x1, pa_fast_qm31_of_eq_x1, mapRes_bind]

/-! ## Section 2: `final_message_at` (0-Diff, Preserving `CanonWide`) -/

theorem pa_final_message_at_lift (final_message : Slice U8)
    (eq : Array ProverAspis.aspis_core.field.QM31 64#usize)
    (heq : HasCanon.canon eq) :
    LiftOk
      (ProverAspis.verifier.candidate.one_tx.final_message_at final_message eq)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_message_at final_message (HasTr.tr eq)) := by
  unfold ProverAspis.verifier.candidate.one_tx.final_message_at
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_message_at
  apply LiftOkWith.bind pa_eby_new_lift
  intro f_dot _
  unfold ProverAspis.verifier.candidate.one_tx.final_message_at_loop
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_message_at_loop
  refine LiftOk.loop ?_ (({ start := 0#usize, «end» := 64#usize } : core.ops.range.Range Usize), f_dot)
    ⟨trivial, trivial⟩
  intro ⟨iter, dot⟩ _
  unfold ProverAspis.verifier.candidate.one_tx.final_message_at_loop.body
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_message_at_loop.body
  apply LiftOkWith.bind_eq; intro ⟨o, iter1⟩
  cases o with
  | none =>
    apply LiftOkWith.bind (pa_eby_finish_lift dot)
    intro we hwe
    exact LiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok we)) hwe
  | some j =>
    apply LiftOkWith.bind
      (LiftOkWith.of_mapRes_canon (pa_weights_field_eq_x1 final_message j)
        (pa_weights_field_canon final_message j))
    intro we hwe
    apply LiftOkWith.bind (LiftOk.array_index_usize eq j heq)
    intro q _
    apply LiftOkWith.bind (pa_eby_push_lift dot we q)
    intro ⟨r, dot1⟩ _
    cases r with
    | Ok u =>
      exact LiftOkWith.ok (a := ControlFlow.cont (iter1, dot1)) ⟨trivial, trivial⟩
    | Err u =>
      exact LiftOkWith.ok (a := ControlFlow.done (core.result.Result.Err ProverAspis.verifier.Error.Parse)) trivial

/-! ## Section 3: `final_rounds` (Preserving `CanonWide` and `CanonQM31`) -/

private theorem pa_ROW_ROUND_eq_x1 :
    ProverAspis.verifier.candidate.one_tx.ROW_ROUND =
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.ROW_ROUND := by
  unfold ProverAspis.verifier.candidate.one_tx.ROW_ROUND
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.ROW_ROUND
  rfl

theorem pa_final_rounds_lift {H1 H2 : Type}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (h1 : H1) (h2 : H2) (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.transcript.Transcript H1) (ht : t.hash = h1)
    (certificate : Slice U8)
    (start : ProverAspis.aspis_core.field.wide_exact.WideExact) (hstart : CanonWide start) :
    LiftOkWith
      (fun p => (HasTr.tr p.1, trTranscript h2 p.2))
      (fun p => HasCanon.canon p.1 ∧ p.2.hash = h1)
      (ProverAspis.verifier.candidate.one_tx.final_rounds d1 t certificate start)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds d2
        (trTranscript h2 t) certificate (trWideExact start)) := by
  unfold ProverAspis.verifier.candidate.one_tx.final_rounds
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds
  dsimp only
  unfold ProverAspis.verifier.candidate.one_tx.final_rounds_loop
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds_loop
  have hrep : mapArray trQM31 (Array.repeat 6#usize ProverAspis.aspis_core.field.QM31.ZERO) =
      Array.repeat 6#usize AspisX1.aspis_core.field.QM31.ZERO := by
    rw [mapArray_repeat, trQM31_zero_l]
  have hrep_c : HasCanon.canon (Array.repeat 6#usize ProverAspis.aspis_core.field.QM31.ZERO) :=
    canon_array_repeat canon_qm31_zero
  rw [← hrep]
  refine LiftOkWith.loop
    (trS := fun s => (s.1, trTranscript h2 s.2.1, trWideExact s.2.2.1, mapArray trQM31 s.2.2.2))
    (PS := fun s => s.2.1.hash = h1 ∧ CanonWide s.2.2.1 ∧ HasCanon.canon s.2.2.2)
    (s0 := (({ start := 0#usize, «end» := 6#usize } : core.ops.range.Range Usize), t, start,
      Array.repeat 6#usize ProverAspis.aspis_core.field.QM31.ZERO))
    (hs0 := ⟨ht, hstart, hrep_c⟩) ?_
  intro ⟨iter, t1, cur, r⟩ ⟨ht1, hcur, hr⟩
  unfold ProverAspis.verifier.candidate.one_tx.final_rounds_loop.body
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds_loop.body
  apply LiftOkWith.bind_eq; intro ⟨o, iter1⟩
  cases o with
  | none =>
    exact LiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok (cur, r), t1)) ⟨⟨hcur, hr⟩, ht1⟩
  | some b =>
    simp only [Aeneas.Std.lift, bind_ok]
    apply LiftOkWith.bind_eq; intro bytes
    apply LiftOkWith.bind_eq; intro s
    apply LiftOkWith.bind (wide_from_le_bytes_lift s); intro o1 ho1
    cases o1 with
    | none =>
      exact LiftOkWith.ok (a := ControlFlow.done (core.result.Result.Err ProverAspis.verifier.Error.Parse, t1)) ⟨trivial, ht1⟩
    | some v =>
      apply LiftOkWith.bind_eq; intro s1
      apply LiftOkWith.bind (wide_from_le_bytes_lift s1); intro o2 ho2
      cases o2 with
      | none =>
        exact LiftOkWith.ok (a := ControlFlow.done (core.result.Result.Err ProverAspis.verifier.Error.Parse, t1)) ⟨trivial, ht1⟩
      | some v1 =>
        simp only [Aeneas.Std.lift, bind_ok, ← pa_ROW_ROUND_eq_x1]
        apply LiftOkWith.bind
          (transcript_scalar_k_lift d1 d2 h1 h2 hd t1 ht1
            (Std.U8.wrapping_add ProverAspis.verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 b)) bytes)
        intro ⟨q, t2⟩ ⟨hq, ht2⟩
        apply LiftOkWith.bind (LiftOk.array_update r b q hr hq); intro r1 hr1
        apply LiftOkWith.bind (wide_sub_lift cur v hcur ho1); intro we hwe
        apply LiftOkWith.bind (wide_sub_lift we v hwe ho1); intro we1 hwe1
        apply LiftOkWith.bind (wide_sub_lift we1 v1 hwe1 ho2); intro c1 hc1
        apply LiftOkWith.bind (LiftOk.array_index_usize r1 b hr1); intro q1 hq1
        apply LiftOkWith.bind (wide_mul_qm31_lift v1 q1 ho2 hq1); intro we2 hwe2
        apply LiftOkWith.bind (wide_add_lift c1 we2 hc1 hwe2); intro we3 hwe3
        apply LiftOkWith.bind (wide_mul_qm31_lift we3 q1 hwe3 hq1); intro we4 hwe4
        apply LiftOkWith.bind (wide_add_lift v we4 ho1 hwe4); intro cur1 hcur1
        exact LiftOkWith.ok (a := ControlFlow.cont (iter1, t2, cur1, r1)) ⟨ht2, hcur1, hr1⟩

/-! ## Section 4: `equality_tables` (Preserving `CanonQM31` Across `eq` and `digits`) -/

private theorem ofFnM_lift {T1 T2 F1 F2 : Type _}
    (trT : T1 → T2) (PT : T1 → Prop) (trF : F1 → F2) (PF : F1 → Prop)
    {n : Nat}
    (fm1 : Fin n → StateT F1 Result T1)
    (fm2 : Fin n → StateT F2 Result T2)
    (hfm : ∀ i g, PF g →
      LiftOkWith (fun p => (trT p.1, trF p.2)) (fun p => PT p.1 ∧ PF p.2)
        ((fm1 i).run g) ((fm2 i).run (trF g))) :
    ∀ g, PF g →
      LiftOkWith (fun p => (p.1.map trT, trF p.2))
        (fun p => (∀ x ∈ p.1.toList, PT x) ∧ PF p.2)
        ((Vector.ofFnM fm1).run g) ((Vector.ofFnM fm2).run (trF g)) := by
  induction n with
  | zero =>
    intro g hg p hp
    simp only [Vector.ofFnM_zero, StateT.run_pure, pure_tc_eq] at hp ⊢
    have hpeq := ok_inj_l hp
    subst hpeq
    exact ⟨by simp, fun x hx => by simp at hx, hg⟩
  | succ k ih =>
    intro g hg
    simp only [Vector.ofFnM_succ, StateT.run_bind, bind_tc_eq]
    apply LiftOkWith.bind
      (ih (fun i => fm1 i.castSucc) (fun i => fm2 i.castSucc)
        (fun i => hfm i.castSucc) g hg)
    intro ⟨vs, g1⟩ ⟨hvs, hg1⟩
    apply LiftOkWith.bind (hfm (Fin.last k) g1 hg1)
    intro ⟨v, g2⟩ ⟨hv, hg2⟩
    simp only [StateT.run_pure, pure_tc_eq]
    intro p hp
    have hpeq := ok_inj_l hp
    subst hpeq
    refine ⟨?_, ?_, hg2⟩
    · congr 1; congr 1
      apply Vector.ext; intro j hj
      by_cases hjk : j < k
      · simp [Vector.getElem_push_lt hjk]
      · have hjeq : j = k := by omega
        subst hjeq
        simp
    · intro x hx
      rw [Vector.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx1 | rfl
      · exact hvs x hx1
      · exact hv

theorem LiftOk.array_from_fn {T1 T2 F1 F2 : Type _} (N : Usize)
    [HasTr T1 T2] [HasCanon T1] [HasTr F1 F2] [HasCanon F1]
    (inst1 : core.ops.function.FnMut F1 Usize T1)
    (inst2 : core.ops.function.FnMut F2 Usize T2)
    (hcall : ∀ g (i : Usize), HasCanon.canon g →
      LiftOk (inst1.call_mut g i) (inst2.call_mut (HasTr.tr g) i))
    (f : F1) (hf : HasCanon.canon f) :
    LiftOk (core.array.from_fn N inst1 f)
           (core.array.from_fn N inst2 (HasTr.tr f)) := by
  unfold core.array.from_fn
  simp only [bind_tc_eq]
  apply LiftOkWith.bind
    (ofFnM_lift HasTr.tr HasCanon.canon HasTr.tr HasCanon.canon
      (fun i g => inst1.call_mut g (UScalar.ofNatCore i.val (by scalar_tac)))
      (fun i g => inst2.call_mut g (UScalar.ofNatCore i.val (by scalar_tac)))
      (fun i g hg => hcall g _ hg) f hf)
  intro ⟨vs, g'⟩ ⟨hvs, _⟩
  intro arr harr
  have heq := ok_inj_l harr
  subst heq
  refine ⟨?_, ?_⟩
  · congr 1
    apply array_eq_of_val_eq_l
    change (Array.from (vs.map HasTr.tr).toList _).val = (mapArray HasTr.tr (Array.from vs.toList _)).val
    rw [Array.from_val, mapArray_val, Array.from_val, Vector.toList_map]
  · intro x hx
    rw [Array.from_val] at hx
    exact hvs x hx

theorem pa_equality_tables_lift (r : Array ProverAspis.aspis_core.field.QM31 6#usize)
    (hr : HasCanon.canon r) :
    LiftOk
      (ProverAspis.verifier.candidate.one_tx.equality_tables r)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables (HasTr.tr r)) := by
  unfold ProverAspis.verifier.candidate.one_tx.equality_tables
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables
  dsimp only
  have hrep : mapArray trQM31 (Array.repeat 64#usize ProverAspis.aspis_core.field.QM31.ZERO) =
      Array.repeat 64#usize AspisX1.aspis_core.field.QM31.ZERO := by
    rw [mapArray_repeat, trQM31_zero_l]
  have hrep_c : HasCanon.canon (Array.repeat 64#usize ProverAspis.aspis_core.field.QM31.ZERO) :=
    canon_array_repeat canon_qm31_zero
  rw [← hrep, ← trQM31_one]
  apply LiftOkWith.bind (LiftOk.array_update _ 0#usize ProverAspis.aspis_core.field.QM31.ONE hrep_c canon_qm31_one)
  intro a ha
  have hloop0 :
      LiftOk
        (ProverAspis.verifier.candidate.one_tx.equality_tables_loop0 { start := 0#usize, «end» := 6#usize } r a 1#usize)
        (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables_loop0
          { start := 0#usize, «end» := 6#usize } (HasTr.tr r) (HasTr.tr a) 1#usize) := by
    unfold ProverAspis.verifier.candidate.one_tx.equality_tables_loop0
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables_loop0
    refine LiftOk.loop ?_
      (({ start := 0#usize, «end» := 6#usize } : core.ops.range.Range Usize), a, 1#usize)
      ⟨trivial, ha, trivial⟩
    intro ⟨iter, eq, n⟩ ⟨_, heq, _⟩
    unfold ProverAspis.verifier.candidate.one_tx.equality_tables_loop0.body
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables_loop0.body
    apply LiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none => exact LiftOkWith.ok (a := ControlFlow.done eq) heq
    | some b =>
      have hinner :
          LiftOk
            (ProverAspis.verifier.candidate.one_tx.equality_tables_loop0_loop0 { start := 0#usize, «end» := n } r eq n b)
            (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables_loop0_loop0
              { start := 0#usize, «end» := n } (HasTr.tr r) (HasTr.tr eq) n b) := by
        unfold ProverAspis.verifier.candidate.one_tx.equality_tables_loop0_loop0
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables_loop0_loop0
        refine LiftOk.loop ?_
          (({ start := 0#usize, «end» := n } : core.ops.range.Range Usize), eq)
          ⟨trivial, heq⟩
        intro ⟨iter2, eq2⟩ ⟨_, heq2⟩
        unfold ProverAspis.verifier.candidate.one_tx.equality_tables_loop0_loop0.body
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables_loop0_loop0.body
        apply LiftOkWith.bind_eq; intro ⟨o2, iter3⟩
        cases o2 with
        | none => exact LiftOkWith.ok (a := ControlFlow.done eq2) heq2
        | some j =>
          apply LiftOkWith.bind (LiftOk.array_index_usize eq2 j heq2); intro q hq
          apply LiftOkWith.bind (LiftOk.array_index_usize r b hr); intro q1 hq1
          apply LiftOkWith.bind (qm31_mul_lift q q1 hq hq1); intro high hhigh
          simp only [Aeneas.Std.lift, bind_ok]
          apply LiftOkWith.bind (LiftOk.array_update eq2 (Std.Usize.wrapping_add j n) high heq2 hhigh); intro eq3 heq3
          apply LiftOkWith.bind (LiftOk.array_index_usize eq3 j heq3); intro q2 hq2
          apply LiftOkWith.bind (qm31_sub_lift q2 high hq2 hhigh); intro q3 hq3
          apply LiftOkWith.bind (LiftOk.array_update eq3 j q3 heq3 hq3); intro a' ha'
          exact LiftOkWith.ok (a := ControlFlow.cont (iter3, a')) ⟨trivial, ha'⟩
      apply LiftOkWith.bind hinner; intro eq1 heq1
      simp only [Aeneas.Std.lift, bind_ok]
      exact LiftOkWith.ok (a := ControlFlow.cont (iter1, eq1, Std.Usize.wrapping_mul n 2#usize))
        ⟨trivial, heq1, trivial⟩
  apply LiftOkWith.bind hloop0; intro eq1 heq1
  apply LiftOkWith.bind
    (LiftOk.array_from_fn 3#usize
      ProverAspis.verifier.candidate.one_tx.equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314
      (by
        intro c idx hc
        unfold ProverAspis.verifier.candidate.one_tx.equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314
          ProverAspis.verifier.candidate.one_tx.equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314.call_mut
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314.call_mut
        dsimp only
        simp only [Aeneas.Std.lift, bind_ok]
        apply LiftOkWith.bind (LiftOk.array_index_usize c (Std.Usize.wrapping_mul 2#usize idx) hc); intro a ha'
        apply LiftOkWith.bind (LiftOk.array_index_usize c (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize idx) 1#usize) hc); intro b hb'
        apply LiftOkWith.bind (qm31_mul_lift a b ha' hb'); intro ab hab
        rw [← trQM31_one]
        apply LiftOkWith.bind (qm31_sub_lift ProverAspis.aspis_core.field.QM31.ONE a canon_qm31_one ha'); intro q hq
        apply LiftOkWith.bind (qm31_sub_lift q b hq hb'); intro q1 hq1
        apply LiftOkWith.bind (qm31_add_lift q1 ab hq1 hab); intro q2 hq2
        apply LiftOkWith.bind (qm31_sub_lift a ab ha' hab); intro q3 hq3
        apply LiftOkWith.bind (qm31_sub_lift b ab hb' hab); intro q4 hq4
        have hmk : HasTr.tr (Array.make 4#usize [ q2, q3, q4, ab ]) =
            Array.make 4#usize [ HasTr.tr q2, HasTr.tr q3, HasTr.tr q4, HasTr.tr ab ] := by
          apply array_eq_of_val_eq_l
          change (mapArray trQM31 (Array.make 4#usize [ q2, q3, q4, ab ])).val =
            (Array.make 4#usize [ trQM31 q2, trQM31 q3, trQM31 q4, trQM31 ab ]).val
          rw [mapArray_val, Array.make_val, Array.make_val]; rfl
        rw [← hmk]
        refine LiftOkWith.ok (a := (Array.make 4#usize [ q2, q3, q4, ab ], c)) ⟨?_, hc⟩
        intro x hx
        rw [Array.make_val] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
      r hr)
  intro digits hdig
  exact LiftOkWith.ok (a := (eq1, digits)) ⟨heq1, hdig⟩

#print axioms pa_eby_finish_lift
#print axioms pa_final_message_at_lift
#print axioms pa_final_rounds_lift
#print axioms pa_equality_tables_lift

end CpLink.VerifyBridge
