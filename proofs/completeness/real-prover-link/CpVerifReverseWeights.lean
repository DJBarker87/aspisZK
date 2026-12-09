import CpVerifReverseLift
import CpLinkVerifyWeightsMle

/-! # Reverse `Weights.new`, `weights.powers`, and `Weights.mle_at` (`AspisX1` → `ProverAspis`)

Mirrors `CpLinkVerifyWeightsNew` and `CpLinkVerifyWeightsMle` in the reverse direction
(`RevLiftOk`), providing `pa_kby_finish_rev`, `pa_weights_powers_rev`, `pa_weights_new_rev`,
and `pa_weights_mle_at_rev` for Stages 3 and 9.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

noncomputable section
namespace CpVerif.Reverse

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8 CpLink.VerifyBridge

theorem pa_kby_finish_rev (d : ProverAspis.fast_pairing.KbyKDot) :
    RevLiftOk (ProverAspis.fast_pairing.KbyKDot.finish d)
      (AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.finish (HasTr.tr d)) :=
  RevLiftOkWith.of_mapRes (pa_kby_finish_eq_x1 d) (fun q hq => (pa_kby_finish_lift d q hq).2)

/-! ## 1. Reverse `state_only_statement_points` and `Weights.new` -/

theorem pa_statement_points_loop_rev
    (z : Array ProverAspis.aspis_core.field.QM31 10#usize) (hz : HasCanon.canon z)
    (succ : Array ProverAspis.aspis_core.field.QM31 10#usize) (hsucc : HasCanon.canon succ)
    (carry : ProverAspis.aspis_core.field.QM31) (hcarry : PVQM31.CanonQM31 carry)
    (coord : Usize) :
    RevLiftOk
      (ProverAspis.aspis_core.state_only_prefix.state_only_statement_points_loop z succ carry coord)
      (AspisX1.aspis_core.state_only_prefix.state_only_statement_points_loop
        (HasTr.tr z) (HasTr.tr succ) (HasTr.tr carry) coord) := by
  unfold ProverAspis.aspis_core.state_only_prefix.state_only_statement_points_loop
    AspisX1.aspis_core.state_only_prefix.state_only_statement_points_loop
  refine RevLiftOk.loop ?_ (succ, carry, coord) ⟨hsucc, hcarry, trivial⟩
  intro ⟨s1, c1, coord1⟩ ⟨hs1, hc1, _⟩
  unfold ProverAspis.aspis_core.state_only_prefix.state_only_statement_points_loop.body
    AspisX1.aspis_core.state_only_prefix.state_only_statement_points_loop.body
  apply RevLiftOkWith.ite
  · intro _
    simp only [Aeneas.Std.lift, bind_ok]
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize z (Std.Usize.wrapping_sub coord1 1#usize) hz); intro bit hbit
    apply RevLiftOkWith.bind (qm31_mul_rev bit c1 hbit hc1); intro bc hbc
    apply RevLiftOkWith.bind (qm31_add_rev bit c1 hbit hc1); intro q hq
    apply RevLiftOkWith.bind (qm31_add_rev bc bc hbc hbc); intro q1 hq1
    apply RevLiftOkWith.bind (qm31_sub_rev q q1 hq hq1); intro q2 hq2
    apply RevLiftOkWith.bind (RevLiftOk.array_update s1 (Std.Usize.wrapping_sub coord1 1#usize) q2 hs1 hq2); intro a ha
    exact RevLiftOkWith.ok (a := ControlFlow.cont (a, bc, Std.Usize.wrapping_sub coord1 1#usize))
      rfl ⟨ha, hbc, trivial⟩
  · intro _
    exact RevLiftOkWith.ok (a := ControlFlow.done s1) rfl hs1

theorem pa_statement_points_rev
    (z : Array ProverAspis.aspis_core.field.QM31 10#usize) (hz : HasCanon.canon z) :
    RevLiftOk
      (ProverAspis.aspis_core.state_only_prefix.r0.statement_points z)
      (AspisX1.aspis_core.state_only_prefix.r0.statement_points (HasTr.tr z)) := by
  unfold ProverAspis.aspis_core.state_only_prefix.r0.statement_points
    AspisX1.aspis_core.state_only_prefix.r0.statement_points
    ProverAspis.aspis_core.state_only_prefix.state_only_statement_points
    AspisX1.aspis_core.state_only_prefix.state_only_statement_points
  simp only [Aeneas.Std.lift, bind_ok]
  have hlen : Slice.len (Array.to_slice (HasTr.tr z)) = Slice.len (Array.to_slice z) := by
    apply UScalar.eq_of_val_eq
    simp only [Slice.len, Array.to_slice, Slice.from_val]
    rw [PlatformWord.usize_ofNatCore_val, PlatformWord.usize_ofNatCore_val]
    change (mapArray trQM31 z).val.length = z.val.length
    rw [mapArray_val, List.length_map]
  rw [hlen, ← trQM31_one]
  apply RevLiftOkWith.bind
    (pa_statement_points_loop_rev z hz z hz ProverAspis.aspis_core.field.QM31.ONE canon_qm31_one _)
  intro succ hsucc
  apply RevLiftOkWith.bind (RevLiftOk.array_index_usize z 7#usize hz); intro q hq
  apply RevLiftOkWith.bind (qm31_sub_rev ProverAspis.aspis_core.field.QM31.ONE q canon_qm31_one hq); intro q1 hq1
  apply RevLiftOkWith.bind (RevLiftOk.array_update z 7#usize q1 hz hq1); intro ab hab
  apply RevLiftOkWith.bind (RevLiftOk.array_index_usize ab 6#usize hab); intro q2 hq2
  apply RevLiftOkWith.bind (qm31_sub_rev ProverAspis.aspis_core.field.QM31.ONE q2 canon_qm31_one hq2); intro q3 hq3
  apply RevLiftOkWith.bind (RevLiftOk.array_update ab 6#usize q3 hab hq3); intro ab1 hab1
  rw [← mapArray_make3 (HasTr.tr)]
  exact RevLiftOkWith.ok (a := Array.make 3#usize [z, succ, ab1]) rfl (canon_make3 hz hsucc hab1)

theorem pa_weights_double_rev (x : ProverAspis.aspis_core.field.QM31) (hx : PVQM31.CanonQM31 x) :
    RevLiftOk
      (ProverAspis.weights.double x)
      (AspisX1.aspis_r1_cost_probe.weights.double (HasTr.tr x)) := by
  unfold ProverAspis.weights.double AspisX1.aspis_r1_cost_probe.weights.double
  apply RevLiftOkWith.bind (qm31_mul_rev x x hx hx); intro q hq
  apply RevLiftOkWith.bind (qm31_add_rev q q hq hq); intro q1 hq1
  rw [← trQM31_one]
  exact qm31_sub_rev q1 ProverAspis.aspis_core.field.QM31.ONE hq1 canon_qm31_one

theorem pa_weights_new_loop0_loop0_rev
    (iter : core.ops.range.Range Usize)
    (points : Array (Array ProverAspis.aspis_core.field.QM31 10#usize) 3#usize) (hp : HasCanon.canon points)
    (factors : Array (Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 5#usize) 5#usize)
    (hf : HasCanon.canon factors) (k : Usize) :
    RevLiftOk
      (ProverAspis.weights.Weights.new_loop0_loop0 iter points factors k)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop0_loop0 iter (HasTr.tr points) (HasTr.tr factors) k) := by
  unfold ProverAspis.weights.Weights.new_loop0_loop0
    AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop0_loop0
  refine RevLiftOk.loop ?_ (iter, factors) ⟨trivial, hf⟩
  intro ⟨it, fac⟩ ⟨_, hfac⟩
  unfold ProverAspis.weights.Weights.new_loop0_loop0.body
    AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop0_loop0.body
  apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact RevLiftOkWith.ok (a := ControlFlow.done fac) rfl hfac
  | some d =>
    rw [← pa_transport_TAU_eq_x1]
    apply RevLiftOkWith.bind_eq; intro i
    simp only [Aeneas.Std.lift, bind_ok]
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize points k hp); intro a ha
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize a _ ha); intro a1 ha1
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize a _ ha); intro b hb
    rw [← trQM31_one]
    apply RevLiftOkWith.bind (qm31_sub_rev ProverAspis.aspis_core.field.QM31.ONE a1 canon_qm31_one ha1); intro q hq
    apply RevLiftOkWith.bind (qm31_sub_rev ProverAspis.aspis_core.field.QM31.ONE b canon_qm31_one hb); intro q1 hq1
    apply RevLiftOkWith.bind (qm31_mul_rev q q1 hq hq1); intro q2 hq2
    apply RevLiftOkWith.bind (qm31_mul_rev a1 q1 ha1 hq1); intro q3 hq3
    apply RevLiftOkWith.bind (qm31_mul_rev q b hq hb); intro q4 hq4
    apply RevLiftOkWith.bind (qm31_mul_rev a1 b ha1 hb); intro q5 hq5
    apply RevLiftOk.array_index_mut_usize fac k hfac
    intro a2 b1 b2 ha2 hback
    rw [← mapArray_make4 (HasTr.tr)]
    apply RevLiftOkWith.bind (RevLiftOk.array_update a2 d (Array.make 4#usize [q2, q3, q4, q5]) ha2 (canon_make4 hq2 hq3 hq4 hq5))
    intro a3 ha3
    have ⟨hb_eq, hb_c⟩ := hback a3 ha3
    rw [← hb_eq]
    exact RevLiftOkWith.ok (a := ControlFlow.cont (it1, b1 a3)) rfl ⟨trivial, hb_c⟩

theorem pa_weights_new_loop0_rev
    (iter : core.ops.range.Range Usize)
    (points : Array (Array ProverAspis.aspis_core.field.QM31 10#usize) 3#usize) (hp : HasCanon.canon points)
    (factors : Array (Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 5#usize) 5#usize)
    (hf : HasCanon.canon factors) :
    RevLiftOk
      (ProverAspis.weights.Weights.new_loop0 iter points factors)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop0 iter (HasTr.tr points) (HasTr.tr factors)) := by
  unfold ProverAspis.weights.Weights.new_loop0
    AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop0
  refine RevLiftOk.loop ?_ (iter, factors) ⟨trivial, hf⟩
  intro ⟨it, fac⟩ ⟨_, hfac⟩
  unfold ProverAspis.weights.Weights.new_loop0.body
    AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop0.body
  apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact RevLiftOkWith.ok (a := ControlFlow.done fac) rfl hfac
  | some k =>
    apply RevLiftOkWith.bind (pa_weights_new_loop0_loop0_rev { start := 0#usize, «end» := 5#usize } points hp fac hfac k)
    intro fac1 hfac1
    exact RevLiftOkWith.ok (a := ControlFlow.cont (it1, fac1)) rfl ⟨trivial, hfac1⟩

theorem pa_weights_new_loop1_loop0_rev
    (iter : core.ops.range.Range Usize)
    (factors : Array (Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 5#usize) 5#usize)
    (hf : HasCanon.canon factors) (k : Usize)
    (x : ProverAspis.aspis_core.field.QM31) (hx : PVQM31.CanonQM31 x) :
    RevLiftOk
      (ProverAspis.weights.Weights.new_loop1_loop0 iter factors k x)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop1_loop0 iter (HasTr.tr factors) k (HasTr.tr x)) := by
  unfold ProverAspis.weights.Weights.new_loop1_loop0
    AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop1_loop0
  refine RevLiftOk.loop ?_ (iter, factors, x) ⟨trivial, hf, hx⟩
  intro ⟨it, fac, x0⟩ ⟨_, hfac, hx0⟩
  unfold ProverAspis.weights.Weights.new_loop1_loop0.body
    AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop1_loop0.body
  apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact RevLiftOkWith.ok (a := ControlFlow.done fac) rfl hfac
  | some d =>
    apply RevLiftOkWith.bind (pa_weights_double_rev x0 hx0); intro y hy
    apply RevLiftOkWith.bind (qm31_mul_rev x0 y hx0 hy); intro q hq
    simp only [Aeneas.Std.lift, bind_ok]
    apply RevLiftOk.array_index_mut_usize fac (Std.Usize.wrapping_add 3#usize k) hfac
    intro a b1 b2 ha hback
    simp only [uncurry_apply_pair]
    have hmk : HasTr.tr (Array.make 4#usize [ProverAspis.aspis_core.field.QM31.ONE, x0, y, q]) =
        Array.make 4#usize [AspisX1.aspis_core.field.QM31.ONE, HasTr.tr x0, HasTr.tr y, HasTr.tr q] := by
      rw [← trQM31_one]; exact mapArray_make4 trQM31 _ _ _ _
    rw [← hmk]
    apply RevLiftOkWith.bind
      (RevLiftOk.array_update a d (Array.make 4#usize [ProverAspis.aspis_core.field.QM31.ONE, x0, y, q])
        ha (canon_make4 canon_qm31_one hx0 hy hq))
    intro a1 ha1
    apply RevLiftOkWith.bind (pa_weights_double_rev y hy); intro x1 hx1
    have ⟨hb_eq, hb_c⟩ := hback a1 ha1
    rw [← hb_eq]
    exact RevLiftOkWith.ok (a := ControlFlow.cont (it1, b1 a1, x1)) rfl ⟨trivial, hb_c, hx1⟩

theorem pa_weights_new_loop1_rev
    (iter : core.ops.range.Range Usize)
    (z : Array ProverAspis.aspis_core.circle.SecureCirclePoint 2#usize) (hz : HasCanon.canon z)
    (factors : Array (Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 5#usize) 5#usize)
    (hf : HasCanon.canon factors) :
    RevLiftOk
      (ProverAspis.weights.Weights.new_loop1 iter z factors)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop1 iter (HasTr.tr z) (HasTr.tr factors)) := by
  unfold ProverAspis.weights.Weights.new_loop1
    AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop1
  refine RevLiftOk.loop ?_ (iter, factors) ⟨trivial, hf⟩
  intro ⟨it, fac⟩ ⟨_, hfac⟩
  unfold ProverAspis.weights.Weights.new_loop1.body
    AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop1.body
  apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact RevLiftOkWith.ok (a := ControlFlow.done fac) rfl hfac
  | some k =>
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize z k hz); intro scp hscp
    apply RevLiftOkWith.bind (qm31_mul_rev scp.x scp.y hscp.1 hscp.2); intro q hq
    simp only [Aeneas.Std.lift, bind_ok]
    apply RevLiftOk.array_index_mut_usize fac (Std.Usize.wrapping_add 3#usize k) hfac
    intro a b1 b2 ha hback
    simp only [uncurry_apply_pair]
    have hmk : HasTr.tr (Array.make 4#usize [ProverAspis.aspis_core.field.QM31.ONE, scp.y, scp.x, q]) =
        Array.make 4#usize [AspisX1.aspis_core.field.QM31.ONE, (HasTr.tr scp).y, (HasTr.tr scp).x, HasTr.tr q] := by
      rw [← trQM31_one]; exact mapArray_make4 trQM31 _ _ _ _
    rw [← hmk]
    apply RevLiftOkWith.bind
      (RevLiftOk.array_update a 0#usize (Array.make 4#usize [ProverAspis.aspis_core.field.QM31.ONE, scp.y, scp.x, q])
        ha (canon_make4 canon_qm31_one hscp.2 hscp.1 hq))
    intro a1 ha1
    apply RevLiftOkWith.bind (pa_weights_double_rev scp.x hscp.1); intro x hx
    have ⟨hb_eq, hb_c⟩ := hback a1 ha1
    rw [← hb_eq]
    apply RevLiftOkWith.bind (pa_weights_new_loop1_loop0_rev { start := 1#usize, «end» := 5#usize } (b1 a1) hb_c k x hx)
    intro fac1 hfac1
    exact RevLiftOkWith.ok (a := ControlFlow.cont (it1, fac1)) rfl ⟨trivial, hfac1⟩

theorem pa_weights_new_rev
    (variant : ProverAspis.transport.Variant)
    (alpha : Array ProverAspis.aspis_core.field.QM31 10#usize) (halpha : HasCanon.canon alpha)
    (z : Array ProverAspis.aspis_core.circle.SecureCirclePoint 2#usize) (hz : HasCanon.canon z) :
    RevLiftOk
      (ProverAspis.weights.Weights.new variant alpha z)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.new (HasTr.tr variant) (HasTr.tr alpha) (HasTr.tr z)) := by
  unfold ProverAspis.weights.Weights.new AspisX1.aspis_r1_cost_probe.weights.Weights.new
  apply RevLiftOkWith.bind (pa_statement_points_rev alpha halpha); intro points hpoints
  apply RevLiftOkWith.bind (RevLiftOk.array_index_usize alpha 8#usize halpha); intro q hq
  apply RevLiftOkWith.bind (RevLiftOk.array_index_usize alpha 9#usize halpha); intro q1 hq1
  dsimp only
  have hrep0 : HasTr.tr (Array.repeat 5#usize (Array.repeat 5#usize (Array.repeat 4#usize ProverAspis.aspis_core.field.QM31.ZERO))) =
      Array.repeat 5#usize (Array.repeat 5#usize (Array.repeat 4#usize AspisX1.aspis_core.field.QM31.ZERO)) := by
    change mapArray (mapArray (mapArray trQM31)) _ = _
    rw [mapArray_repeat, mapArray_repeat, mapArray_repeat, trQM31_zero_l]
  have hrep0_c : HasCanon.canon (Array.repeat 5#usize (Array.repeat 5#usize (Array.repeat 4#usize ProverAspis.aspis_core.field.QM31.ZERO))) :=
    canon_array_repeat (canon_array_repeat (canon_array_repeat canon_qm31_zero))
  rw [← hrep0]
  apply RevLiftOkWith.bind (pa_weights_new_loop0_rev { start := 0#usize, «end» := 3#usize } points hpoints _ hrep0_c)
  intro fac1 hfac1
  apply RevLiftOkWith.bind (pa_weights_new_loop1_rev { start := 0#usize, «end» := 2#usize } z hz fac1 hfac1)
  intro fac2 hfac2
  unfold ProverAspis.weights.Weights.box_from_parts AspisX1.aspis_r1_cost_probe.weights.Weights.box_from_parts
  simp only [bind_ok]
  rw [← mapArray_make2 (HasTr.tr)]
  exact RevLiftOkWith.ok
    (a := core.result.Result.Ok (⟨variant, fac2, points, Array.make 2#usize [q, q1]⟩ : ProverAspis.weights.Weights))
    rfl ⟨hfac2, hpoints, canon_make2 hq hq1⟩

/-! ## 2. Reverse `weights.powers` and `Weights.mle_at` -/

theorem pa_weights_powers_rev (N : Usize)
    (x : ProverAspis.aspis_core.field.wide_exact.WideExact) (hx : CanonWide x) :
    RevLiftOk
      (ProverAspis.weights.powers N x)
      (AspisX1.aspis_r1_cost_probe.weights.powers N (HasTr.tr x)) := by
  unfold ProverAspis.weights.powers AspisX1.aspis_r1_cost_probe.weights.powers
  dsimp only
  unfold ProverAspis.weights.powers_loop AspisX1.aspis_r1_cost_probe.weights.powers_loop
  have hrep : HasTr.tr (Array.repeat N ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) =
      Array.repeat N AspisX1.aspis_core.field.wide_exact.WideExact.ZERO := by
    change mapArray trWideExact _ = _; rw [mapArray_repeat, trWideExact_zero_w]
  rw [← hrep, ← trWideExact_one]
  refine RevLiftOk.loop ?_
    (Array.repeat N ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO,
     ProverAspis.aspis_core.field.wide_exact.WideExact.ONE, 0#usize)
    ⟨canon_array_repeat canon_wide_zero, canon_wide_one, trivial⟩
  intro ⟨out, p, i⟩ ⟨hout, hp, _⟩
  unfold ProverAspis.weights.powers_loop.body AspisX1.aspis_r1_cost_probe.weights.powers_loop.body
  apply RevLiftOkWith.ite
  · intro _
    apply RevLiftOk.array_index_mut_usize out i hout
    intro _ b1 b2 _ hback
    simp only [uncurry_apply_pair, Aeneas.Std.lift, bind_ok]
    apply RevLiftOkWith.ite
    · intro _
      have ⟨hb_eq, hb_c⟩ := hback p hp
      rw [← hb_eq]
      exact RevLiftOkWith.ok (a := ControlFlow.done (b1 p)) rfl hb_c
    · intro _
      apply RevLiftOkWith.bind (wide_mul_rev p x hp hx); intro p1 hp1
      have ⟨hb_eq, hb_c⟩ := hback p hp
      rw [← hb_eq]
      exact RevLiftOkWith.ok (a := ControlFlow.cont (b1 p, p1, Std.Usize.wrapping_add i 1#usize))
        rfl ⟨hb_c, hp1, trivial⟩
  · intro _; exact RevLiftOkWith.ok (a := ControlFlow.done out) rfl hout

private theorem pa_weights_digit_dot_rev
    (digits : Array ProverAspis.aspis_core.field.QM31 4#usize) (hd : HasCanon.canon digits)
    (factors : Array ProverAspis.aspis_core.field.QM31 4#usize) (hf : HasCanon.canon factors) :
    RevLiftOk
      (ProverAspis.weights.digit_dot digits factors)
      (AspisX1.aspis_r1_cost_probe.weights.digit_dot (HasTr.tr digits) (HasTr.tr factors)) := by
  unfold ProverAspis.weights.digit_dot AspisX1.aspis_r1_cost_probe.weights.digit_dot
  apply RevLiftOkWith.bind pa_kby_new_rev; intro dot _
  unfold ProverAspis.weights.digit_dot_loop AspisX1.aspis_r1_cost_probe.weights.digit_dot_loop
  refine RevLiftOk.loop ?_ (({ start := 0#usize, «end» := 4#usize } : core.ops.range.Range Usize), dot) ⟨trivial, trivial⟩
  intro ⟨it, d1⟩ _
  unfold ProverAspis.weights.digit_dot_loop.body AspisX1.aspis_r1_cost_probe.weights.digit_dot_loop.body
  apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none =>
    apply RevLiftOkWith.bind (pa_kby_finish_rev d1); intro q hq
    exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok q)) rfl hq
  | some m =>
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize digits m hd); intro q _
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize factors m hf); intro q1 _
    apply RevLiftOkWith.bind (pa_kby_push_rev d1 q q1); intro ⟨r, d2⟩ _
    cases r with
    | Ok _ => exact RevLiftOkWith.ok (a := ControlFlow.cont (it1, d2)) rfl ⟨trivial, trivial⟩
    | Err _ => exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Err ProverAspis.verifier.Error.Parse)) rfl trivial

private theorem pa_weights_row_product_rev
    (self : ProverAspis.weights.Weights) (hself : CanonWeights self) (k : Usize)
    (digits : Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 3#usize) (hd : HasCanon.canon digits) :
    RevLiftOk
      (ProverAspis.weights.Weights.row_product self k digits)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.row_product (HasTr.tr self) k (HasTr.tr digits)) := by
  unfold ProverAspis.weights.Weights.row_product AspisX1.aspis_r1_cost_probe.weights.Weights.row_product
    ProverAspis.weights.Weights.row_product_loop AspisX1.aspis_r1_cost_probe.weights.Weights.row_product_loop
  rw [← trQM31_one]
  refine RevLiftOk.loop ?_
    (({ start := 0#usize, «end» := 3#usize } : core.ops.range.Range Usize), ProverAspis.aspis_core.field.QM31.ONE)
    ⟨trivial, canon_qm31_one⟩
  intro ⟨it, prod⟩ ⟨_, hprod⟩
  unfold ProverAspis.weights.Weights.row_product_loop.body
    AspisX1.aspis_r1_cost_probe.weights.Weights.row_product_loop.body
  apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok prod)) rfl hprod
  | some d =>
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize digits d hd); intro a ha
    simp only [Aeneas.Std.lift, bind_ok]
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize self.factors k hself.1); intro a1 ha1
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize a1 (Std.Usize.wrapping_add d 2#usize) ha1); intro a2 ha2
    apply RevLiftOkWith.bind (pa_weights_digit_dot_rev a ha a2 ha2); intro r hr
    apply RevLiftOkWith.bind (RevLiftOk.try_branch r hr); intro cf hcf
    cases cf with
    | Continue val =>
      apply RevLiftOkWith.ite
      · intro _; exact RevLiftOkWith.ok (a := ControlFlow.cont (it1, val)) rfl ⟨trivial, hcf⟩
      · intro _
        apply RevLiftOkWith.bind (qm31_mul_rev prod val hprod hcf); intro val1 hval1
        exact RevLiftOkWith.ok (a := ControlFlow.cont (it1, val1)) rfl ⟨trivial, hval1⟩
    | Break residual =>
      apply RevLiftOkWith.bind (RevLiftOk.from_residual residual); intro r1 hr1
      exact RevLiftOkWith.ok (a := ControlFlow.done r1) rfl hr1

private theorem pa_weights_scalar_factor_rev
    (f : Array ProverAspis.aspis_core.field.QM31 4#usize) (hf : HasCanon.canon f)
    (p : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hp : HasCanon.canon p) :
    RevLiftOk
      (ProverAspis.weights.Weights.scalar_factor f p)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.scalar_factor (HasTr.tr f) (HasTr.tr p)) := by
  unfold ProverAspis.weights.Weights.scalar_factor AspisX1.aspis_r1_cost_probe.weights.Weights.scalar_factor
  have hloop :
      RevLiftOk
        (ProverAspis.weights.Weights.scalar_factor_loop f p ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO 0#usize)
        (AspisX1.aspis_r1_cost_probe.weights.Weights.scalar_factor_loop (HasTr.tr f) (HasTr.tr p)
          AspisX1.aspis_core.field.wide_exact.WideExact.ZERO 0#usize) := by
    unfold ProverAspis.weights.Weights.scalar_factor_loop
      AspisX1.aspis_r1_cost_probe.weights.Weights.scalar_factor_loop
    rw [← trWideExact_zero_w]
    refine RevLiftOk.loop ?_ (ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO, 0#usize)
      ⟨canon_wide_zero, trivial⟩
    intro ⟨v, s⟩ ⟨hv, _⟩
    unfold ProverAspis.weights.Weights.scalar_factor_loop.body
      AspisX1.aspis_r1_cost_probe.weights.Weights.scalar_factor_loop.body
    apply RevLiftOkWith.ite
    · intro _
      rw [← pa_weights_PERM_eq_x1]
      apply RevLiftOkWith.bind_eq; intro i
      apply RevLiftOkWith.bind (RevLiftOk.array_index_usize p i hp); intro we hwe
      apply RevLiftOkWith.bind (RevLiftOk.array_index_usize f s hf); intro q hq
      apply RevLiftOkWith.bind (wide_mul_qm31_rev we q hwe hq); intro we1 hwe1
      apply RevLiftOkWith.bind (wide_add_rev v we1 hv hwe1); intro v1 hv1
      simp only [Aeneas.Std.lift, bind_ok]
      exact RevLiftOkWith.ok (a := ControlFlow.cont (v1, Std.Usize.wrapping_add s 1#usize)) rfl ⟨hv1, trivial⟩
    · intro _; exact RevLiftOkWith.ok (a := ControlFlow.done v) rfl hv
  apply RevLiftOkWith.bind hloop; intro v hv
  rw [← pa_weights_QUARTER_eq_x1]
  exact wide_mul_m31_rev v ProverAspis.weights.QUARTER hv canon_weights_QUARTER

private theorem pa_weights_product_rows_rev
    (self : ProverAspis.weights.Weights) (hself : CanonWeights self)
    (ap0 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hap0 : HasCanon.canon ap0)
    (ap1 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hap1 : HasCanon.canon ap1)
    (digits : Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 3#usize) (hd : HasCanon.canon digits)
    (parts : Array ProverAspis.aspis_core.field.wide_exact.WideExact 7#usize) (hparts : HasCanon.canon parts) :
    RevLiftOk
      (ProverAspis.weights.Weights.product_rows self ap0 ap1 digits parts)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.product_rows
        (HasTr.tr self) (HasTr.tr ap0) (HasTr.tr ap1) (HasTr.tr digits) (HasTr.tr parts)) := by
  unfold ProverAspis.weights.Weights.product_rows AspisX1.aspis_r1_cost_probe.weights.Weights.product_rows
    ProverAspis.weights.Weights.product_rows_loop AspisX1.aspis_r1_cost_probe.weights.Weights.product_rows_loop
  refine RevLiftOk.loop ?_ (({ start := 0#usize, «end» := 5#usize } : core.ops.range.Range Usize), parts)
    ⟨trivial, hparts⟩
  intro ⟨it, pts⟩ ⟨_, hpts⟩
  unfold ProverAspis.weights.Weights.product_rows_loop.body
    AspisX1.aspis_r1_cost_probe.weights.Weights.product_rows_loop.body
  apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok (), pts)) rfl ⟨trivial, hpts⟩
  | some k =>
    apply RevLiftOkWith.bind (pa_weights_row_product_rev self hself k digits hd); intro r hr
    apply RevLiftOkWith.bind (RevLiftOk.try_branch r hr); intro cf hcf
    cases cf with
    | Continue val =>
      apply RevLiftOkWith.bind (RevLiftOk.array_index_usize self.factors k hself.1); intro a ha
      apply RevLiftOkWith.bind (RevLiftOk.array_index_usize a 0#usize ha); intro a1 ha1
      apply RevLiftOkWith.bind (pa_weights_scalar_factor_rev a1 ha1 ap0 hap0); intro we hwe
      apply RevLiftOkWith.bind (RevLiftOk.array_index_usize a 1#usize ha); intro a2 ha2
      apply RevLiftOkWith.bind (pa_weights_scalar_factor_rev a2 ha2 ap1 hap1); intro we1 hwe1
      apply RevLiftOkWith.bind (wide_mul_rev we we1 hwe hwe1); intro sc hsc
      apply RevLiftOkWith.bind (wide_mul_qm31_rev sc val hsc hcf); intro we2 hwe2
      rw [← pa_weights_KINDS_eq_x1]
      apply RevLiftOkWith.bind_eq; intro i
      apply RevLiftOkWith.bind (RevLiftOk.array_update pts i we2 hpts hwe2); intro a3 ha3
      exact RevLiftOkWith.ok (a := ControlFlow.cont (it1, a3)) rfl ⟨trivial, ha3⟩
    | Break residual =>
      apply RevLiftOkWith.bind (RevLiftOk.from_residual residual); intro r1 hr1
      exact RevLiftOkWith.ok (a := ControlFlow.done (r1, pts)) rfl ⟨hr1, hpts⟩

private theorem pa_weights_inactive_groups_rev
    (eq : Array ProverAspis.aspis_core.field.QM31 64#usize) (heq : HasCanon.canon eq) :
    RevLiftOk
      (ProverAspis.weights.inactive_groups eq)
      (AspisX1.aspis_r1_cost_probe.weights.inactive_groups (HasTr.tr eq)) := by
  unfold ProverAspis.weights.inactive_groups AspisX1.aspis_r1_cost_probe.weights.inactive_groups
  dsimp only
  unfold ProverAspis.weights.inactive_groups_loop AspisX1.aspis_r1_cost_probe.weights.inactive_groups_loop
  have hrep : HasTr.tr (Array.repeat 12#usize ProverAspis.aspis_core.field.QM31.ZERO) =
      Array.repeat 12#usize AspisX1.aspis_core.field.QM31.ZERO := by
    change mapArray trQM31 _ = _; rw [mapArray_repeat, trQM31_zero_l]
  rw [← hrep]
  refine RevLiftOk.loop ?_
    (({ start := 0#usize, «end» := 64#usize } : core.ops.range.Range Usize),
     Array.repeat 12#usize ProverAspis.aspis_core.field.QM31.ZERO)
    ⟨trivial, canon_array_repeat canon_qm31_zero⟩
  intro ⟨it, grp⟩ ⟨_, hgrp⟩
  unfold ProverAspis.weights.inactive_groups_loop.body
    AspisX1.aspis_r1_cost_probe.weights.inactive_groups_loop.body
  apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact RevLiftOkWith.ok (a := ControlFlow.done grp) rfl hgrp
  | some j =>
    rw [← pa_weights_S2_INACTIVE_GROUPS_eq_x1]
    apply RevLiftOkWith.bind_eq; intro i
    simp only [Aeneas.Std.lift, bind_ok]
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize grp (UScalar.cast .Usize i) hgrp); intro q hq
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize eq j heq); intro q1 hq1
    apply RevLiftOkWith.bind (qm31_add_rev q q1 hq hq1); intro q2 hq2
    apply RevLiftOkWith.bind (RevLiftOk.array_update grp (UScalar.cast .Usize i) q2 hgrp hq2); intro a ha
    exact RevLiftOkWith.ok (a := ControlFlow.cont (it1, a)) rfl ⟨trivial, ha⟩

private theorem pa_weights_perm_dot_rev
    (ap : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hap : HasCanon.canon ap)
    (m : Array ProverAspis.aspis_core.field.QM31 16#usize) (hm : HasCanon.canon m) (base : Usize) :
    RevLiftOk
      (ProverAspis.weights.perm_dot ap m base)
      (AspisX1.aspis_r1_cost_probe.weights.perm_dot (HasTr.tr ap) (HasTr.tr m) base) := by
  unfold ProverAspis.weights.perm_dot AspisX1.aspis_r1_cost_probe.weights.perm_dot
  apply RevLiftOkWith.bind pa_eby_new_rev; intro dot _
  unfold ProverAspis.weights.perm_dot_loop AspisX1.aspis_r1_cost_probe.weights.perm_dot_loop
  refine RevLiftOk.loop ?_ (({ start := 0#usize, «end» := 4#usize } : core.ops.range.Range Usize), dot) ⟨trivial, trivial⟩
  intro ⟨it, d1⟩ _
  unfold ProverAspis.weights.perm_dot_loop.body AspisX1.aspis_r1_cost_probe.weights.perm_dot_loop.body
  apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none =>
    apply RevLiftOkWith.bind (pa_eby_finish_rev d1); intro we hwe
    exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok we)) rfl hwe
  | some a =>
    rw [← pa_weights_PERM_eq_x1]
    apply RevLiftOkWith.bind_eq; intro i
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize ap i hap); intro we _
    simp only [Aeneas.Std.lift, bind_ok]
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize m (Std.Usize.wrapping_add a base) hm); intro q _
    apply RevLiftOkWith.bind (pa_eby_push_rev d1 we q); intro ⟨r, d2⟩ _
    cases r with
    | Ok _ => exact RevLiftOkWith.ok (a := ControlFlow.cont (it1, d2)) rfl ⟨trivial, trivial⟩
    | Err _ => exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Err ProverAspis.verifier.Error.Parse)) rfl trivial

private theorem pa_weights_inactive_tensor_rev
    (ap0 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hap0 : HasCanon.canon ap0)
    (ap1 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hap1 : HasCanon.canon ap1)
    (groups : Array ProverAspis.aspis_core.field.QM31 12#usize) (hgrp : HasCanon.canon groups) :
    RevLiftOk
      (ProverAspis.weights.Weights.inactive_tensor ap0 ap1 groups)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor (HasTr.tr ap0) (HasTr.tr ap1) (HasTr.tr groups)) := by
  unfold ProverAspis.weights.Weights.inactive_tensor AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor
  dsimp only
  have hrep : HasTr.tr (Array.repeat 16#usize ProverAspis.aspis_core.field.QM31.ZERO) =
      Array.repeat 16#usize AspisX1.aspis_core.field.QM31.ZERO := by
    change mapArray trQM31 _ = _; rw [mapArray_repeat, trQM31_zero_l]
  rw [← hrep]
  have hloop0 :
      RevLiftOk
        (ProverAspis.weights.Weights.inactive_tensor_loop0 { start := 0#usize, «end» := 12#usize } groups
          (Array.repeat 16#usize ProverAspis.aspis_core.field.QM31.ZERO))
        (AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor_loop0 { start := 0#usize, «end» := 12#usize }
          (HasTr.tr groups) (HasTr.tr (Array.repeat 16#usize ProverAspis.aspis_core.field.QM31.ZERO))) := by
    unfold ProverAspis.weights.Weights.inactive_tensor_loop0
      AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor_loop0
    refine RevLiftOk.loop ?_
      (({ start := 0#usize, «end» := 12#usize } : core.ops.range.Range Usize),
       Array.repeat 16#usize ProverAspis.aspis_core.field.QM31.ZERO)
      ⟨trivial, canon_array_repeat canon_qm31_zero⟩
    intro ⟨it, m⟩ ⟨_, hm⟩
    unfold ProverAspis.weights.Weights.inactive_tensor_loop0.body
      AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor_loop0.body
    apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
    cases o with
    | none => exact RevLiftOkWith.ok (a := ControlFlow.done m) rfl hm
    | some g =>
      have hinner :
          RevLiftOk
            (ProverAspis.weights.Weights.inactive_tensor_loop0_loop0 { start := 0#usize, «end» := 16#usize } groups m g)
            (AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor_loop0_loop0
              { start := 0#usize, «end» := 16#usize } (HasTr.tr groups) (HasTr.tr m) g) := by
        unfold ProverAspis.weights.Weights.inactive_tensor_loop0_loop0
          AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor_loop0_loop0
        refine RevLiftOk.loop ?_ (({ start := 0#usize, «end» := 16#usize } : core.ops.range.Range Usize), m) ⟨trivial, hm⟩
        intro ⟨it2, m2⟩ ⟨_, hm2⟩
        unfold ProverAspis.weights.Weights.inactive_tensor_loop0_loop0.body
          AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor_loop0_loop0.body
        apply RevLiftOkWith.bind_eq; intro ⟨o2, it3⟩
        cases o2 with
        | none => exact RevLiftOkWith.ok (a := ControlFlow.done m2) rfl hm2
        | some bit =>
          rw [← pa_weights_S2_INACTIVE_MASKS_eq_x1]
          apply RevLiftOkWith.bind_eq; intro i
          simp only [Aeneas.Std.lift, bind_ok]
          apply RevLiftOkWith.ite
          · intro _
            apply RevLiftOkWith.bind (RevLiftOk.array_index_usize m2 bit hm2); intro q hq
            apply RevLiftOkWith.bind (RevLiftOk.array_index_usize groups g hgrp); intro q1 hq1
            apply RevLiftOkWith.bind (qm31_add_rev q q1 hq hq1); intro q2 hq2
            apply RevLiftOkWith.bind (RevLiftOk.array_update m2 bit q2 hm2 hq2); intro a ha
            exact RevLiftOkWith.ok (a := ControlFlow.cont (it3, a)) rfl ⟨trivial, ha⟩
          · intro _; exact RevLiftOkWith.ok (a := ControlFlow.cont (it3, m2)) rfl ⟨trivial, hm2⟩
      apply RevLiftOkWith.bind hinner; intro m1 hm1
      exact RevLiftOkWith.ok (a := ControlFlow.cont (it1, m1)) rfl ⟨trivial, hm1⟩
  apply RevLiftOkWith.bind hloop0; intro m1 hm1
  unfold ProverAspis.weights.Weights.inactive_tensor_loop1
    AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor_loop1
  rw [← trWideExact_zero_w]
  refine RevLiftOk.loop ?_
    (({ start := 0#usize, «end» := 4#usize } : core.ops.range.Range Usize),
     ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO)
    ⟨trivial, canon_wide_zero⟩
  intro ⟨it, tot⟩ ⟨_, htot⟩
  unfold ProverAspis.weights.Weights.inactive_tensor_loop1.body
    AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor_loop1.body
  apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none =>
    rw [← pa_weights_QUARTER_eq_x1]
    apply RevLiftOkWith.bind (m31_mul_rev ProverAspis.weights.QUARTER ProverAspis.weights.QUARTER
      canon_weights_QUARTER canon_weights_QUARTER); intro m1_ hm1_
    apply RevLiftOkWith.bind (wide_mul_m31_rev tot m1_ htot hm1_); intro we hwe
    exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok we)) rfl hwe
  | some b =>
    simp only [Aeneas.Std.lift, bind_ok]
    apply RevLiftOkWith.bind (pa_weights_perm_dot_rev ap0 hap0 m1 hm1 (Std.Usize.wrapping_mul 4#usize b)); intro r hr
    apply RevLiftOkWith.bind (RevLiftOk.try_branch r hr); intro cf hcf
    cases cf with
    | Continue val =>
      rw [← pa_weights_PERM_eq_x1]
      apply RevLiftOkWith.bind_eq; intro i1
      apply RevLiftOkWith.bind (RevLiftOk.array_index_usize ap1 i1 hap1); intro we hwe
      apply RevLiftOkWith.bind (wide_mul_rev we val hwe hcf); intro we1 hwe1
      apply RevLiftOkWith.bind (wide_add_rev tot we1 htot hwe1); intro tot1 htot1
      exact RevLiftOkWith.ok (a := ControlFlow.cont (it1, tot1)) rfl ⟨trivial, htot1⟩
    | Break residual =>
      apply RevLiftOkWith.bind (RevLiftOk.from_residual residual); intro r1 hr1
      exact RevLiftOkWith.ok (a := ControlFlow.done r1) rfl hr1

private theorem pa_weights_factored_s2_libra_rev
    (ap0 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hap0 : HasCanon.canon ap0)
    (ap1 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hap1 : HasCanon.canon ap1)
    (extra : Array ProverAspis.aspis_core.field.QM31 2#usize) (hextra : HasCanon.canon extra) :
    RevLiftOk
      (ProverAspis.weights.factored_s2_libra_weights ap0 ap1 extra)
      (AspisX1.aspis_r1_cost_probe.weights.factored_s2_libra_weights
        (HasTr.tr ap0) (HasTr.tr ap1) (HasTr.tr extra)) := by
  unfold ProverAspis.weights.factored_s2_libra_weights
    AspisX1.aspis_r1_cost_probe.weights.factored_s2_libra_weights
  dsimp only
  unfold ProverAspis.weights.factored_s2_libra_weights_loop
    AspisX1.aspis_r1_cost_probe.weights.factored_s2_libra_weights_loop
  have hrep : HasTr.tr (Array.repeat 4#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) =
      Array.repeat 4#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO := by
    change mapArray trWideExact _ = _; rw [mapArray_repeat, trWideExact_zero_w]
  rw [← hrep]
  refine RevLiftOk.loop ?_
    (({ start := 0#usize, «end» := 2#usize } : core.ops.range.Range Usize),
     Array.repeat 4#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO)
    ⟨trivial, canon_array_repeat canon_wide_zero⟩
  intro ⟨it, lw⟩ ⟨_, hlw⟩
  unfold ProverAspis.weights.factored_s2_libra_weights_loop.body
    AspisX1.aspis_r1_cost_probe.weights.factored_s2_libra_weights_loop.body
  apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact RevLiftOkWith.ok (a := ControlFlow.done lw) rfl hlw
  | some side =>
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize extra side hextra); intro q hq
    rw [← trQM31_one]
    apply RevLiftOkWith.bind (qm31_mul_rev ProverAspis.aspis_core.field.QM31.ONE q canon_qm31_one hq); intro q1 hq1
    apply RevLiftOkWith.bind (qm31_mul_rev q1 q hq1 hq); intro q2 hq2
    apply RevLiftOkWith.bind (qm31_mul_rev q2 q hq2 hq); intro q3 hq3
    apply RevLiftOkWith.bind (qm31_mul_rev q3 q hq3 hq); intro _ _
    have hmk1 : HasTr.tr (Array.make 4#usize [ProverAspis.aspis_core.field.QM31.ONE, q1, q2, q3]) =
        Array.make 4#usize [trQM31 ProverAspis.aspis_core.field.QM31.ONE, HasTr.tr q1, HasTr.tr q2, HasTr.tr q3] :=
      mapArray_make4 trQM31 _ _ _ _
    have hmk1_c : HasCanon.canon (Array.make 4#usize [ProverAspis.aspis_core.field.QM31.ONE, q1, q2, q3]) :=
      canon_make4 canon_qm31_one hq1 hq2 hq3
    rw [← hmk1]
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize _ 2#usize hmk1_c); intro q4 hq4
    apply RevLiftOkWith.bind (qm31_square_rev q4 hq4); intro q41 hq41
    apply RevLiftOkWith.bind (qm31_square_rev q41 hq41); intro q8 hq8
    apply RevLiftOkWith.bind (qm31_mul_rev q8 q41 hq8 hq41); intro q12 hq12
    apply RevLiftOkWith.bind (qm31_square_rev q8 hq8); intro q16 hq16
    apply RevLiftOkWith.bind (pa_weights_scalar_factor_rev _ hmk1_c ap0 hap0); intro low hlow
    have hmk2 : HasTr.tr (Array.make 4#usize [ProverAspis.aspis_core.field.QM31.ONE, q41, q8, q12]) =
        Array.make 4#usize [trQM31 ProverAspis.aspis_core.field.QM31.ONE, HasTr.tr q41, HasTr.tr q8, HasTr.tr q12] :=
      mapArray_make4 trQM31 _ _ _ _
    have hmk2_c : HasCanon.canon (Array.make 4#usize [ProverAspis.aspis_core.field.QM31.ONE, q41, q8, q12]) :=
      canon_make4 canon_qm31_one hq41 hq8 hq12
    rw [← hmk2, ← pa_weights_PERM_eq_x1, ← pa_weights_QUARTER_eq_x1]
    apply RevLiftOkWith.bind_eq; intro i0
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize ap1 i0 hap1); intro we0 hwe0
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize _ 0#usize hmk2_c); intro q5 hq5
    apply RevLiftOkWith.bind (wide_mul_qm31_rev we0 q5 hwe0 hq5); intro we1 hwe1
    apply RevLiftOkWith.bind (wide_mul_m31_rev we1 ProverAspis.weights.QUARTER hwe1 canon_weights_QUARTER); intro t0 ht0
    apply RevLiftOkWith.bind_eq; intro i1
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize ap1 i1 hap1); intro we2 hwe2
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize _ 1#usize hmk2_c); intro q6 hq6
    apply RevLiftOkWith.bind (wide_mul_qm31_rev we2 q6 hwe2 hq6); intro we3 hwe3
    apply RevLiftOkWith.bind (wide_mul_m31_rev we3 ProverAspis.weights.QUARTER hwe3 canon_weights_QUARTER); intro t1 ht1
    apply RevLiftOkWith.bind_eq; intro i2
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize ap1 i2 hap1); intro we4 hwe4
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize _ 2#usize hmk2_c); intro q7 hq7
    apply RevLiftOkWith.bind (wide_mul_qm31_rev we4 q7 hwe4 hq7); intro we5 hwe5
    apply RevLiftOkWith.bind (wide_mul_m31_rev we5 ProverAspis.weights.QUARTER hwe5 canon_weights_QUARTER); intro t2 ht2
    apply RevLiftOkWith.bind_eq; intro i3
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize ap1 i3 hap1); intro we6 hwe6
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize _ 3#usize hmk2_c); intro q9 hq9
    apply RevLiftOkWith.bind (wide_mul_qm31_rev we6 q9 hwe6 hq9); intro we7 hwe7
    apply RevLiftOkWith.bind (wide_mul_m31_rev we7 ProverAspis.weights.QUARTER hwe7 canon_weights_QUARTER); intro t3 ht3
    have hmk3 : HasTr.tr (Array.make 4#usize [t0, t1, t2, t3]) =
        Array.make 4#usize [HasTr.tr t0, HasTr.tr t1, HasTr.tr t2, HasTr.tr t3] :=
      mapArray_make4 trWideExact _ _ _ _
    have hmk3_c : HasCanon.canon (Array.make 4#usize [t0, t1, t2, t3]) :=
      canon_make4 ht0 ht1 ht2 ht3
    rw [← hmk3]
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize _ 0#usize hmk3_c); intro we8 hwe8
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize _ 1#usize hmk3_c); intro we9 hwe9
    apply RevLiftOkWith.bind (wide_add_rev we8 we9 hwe8 hwe9); intro f2 hf2
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize _ 2#usize hmk3_c); intro we10 hwe10
    apply RevLiftOkWith.bind (wide_add_rev f2 we10 hf2 hwe10); intro f3 hf3
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize _ 3#usize hmk3_c); intro we11 hwe11
    apply RevLiftOkWith.bind (wide_add_rev f3 we11 hf3 hwe11); intro all hall
    apply RevLiftOkWith.ite
    · intro _
      apply RevLiftOkWith.bind (wide_mul_rev low all hlow hall); intro we12 hwe12
      apply RevLiftOkWith.bind (RevLiftOk.array_update lw 0#usize we12 hlw hwe12); intro lw1 hlw1
      apply RevLiftOkWith.bind (wide_mul_rev low f3 hlow hf3); intro we13 hwe13
      apply RevLiftOkWith.bind (wide_mul_qm31_rev we13 q16 hwe13 hq16); intro we14 hwe14
      apply RevLiftOkWith.bind (RevLiftOk.array_update lw1 1#usize we14 hlw1 hwe14); intro a ha
      exact RevLiftOkWith.ok (a := ControlFlow.cont (it1, a)) rfl ⟨trivial, ha⟩
    · intro _
      apply RevLiftOkWith.bind (RevLiftOk.array_index_usize lw 1#usize hlw); intro we12 hwe12
      apply RevLiftOkWith.bind (RevLiftOk.array_index_usize ap1 i3 hap1); intro we13 hwe13
      apply RevLiftOkWith.bind (wide_mul_m31_rev we13 ProverAspis.weights.QUARTER hwe13 canon_weights_QUARTER); intro we14 hwe14
      apply RevLiftOkWith.bind (wide_mul_rev low we14 hlow hwe14); intro we15 hwe15
      apply RevLiftOkWith.bind (wide_add_rev we12 we15 hwe12 hwe15); intro we16 hwe16
      apply RevLiftOkWith.bind (RevLiftOk.array_update lw 1#usize we16 hlw hwe16); intro lw1 hlw1
      apply RevLiftOkWith.bind (wide_mul_rev low all hlow hall); intro we17 hwe17
      apply RevLiftOkWith.bind (wide_mul_qm31_rev we17 q41 hwe17 hq41); intro we18 hwe18
      apply RevLiftOkWith.bind (RevLiftOk.array_update lw1 2#usize we18 hlw1 hwe18); intro lw2 hlw2
      apply RevLiftOkWith.bind (wide_mul_rev low f2 hlow hf2); intro we19 hwe19
      apply RevLiftOkWith.bind (qm31_mul_rev q16 q41 hq16 hq41); intro q10 hq10
      apply RevLiftOkWith.bind (wide_mul_qm31_rev we19 q10 hwe19 hq10); intro we20 hwe20
      apply RevLiftOkWith.bind (RevLiftOk.array_update lw2 3#usize we20 hlw2 hwe20); intro a ha
      exact RevLiftOkWith.ok (a := ControlFlow.cont (it1, a)) rfl ⟨trivial, ha⟩

private theorem pa_weights_libra_at_rev
    (libra : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hlib : HasCanon.canon libra)
    (eq : Array ProverAspis.aspis_core.field.QM31 64#usize) (heq : HasCanon.canon eq) :
    RevLiftOk
      (ProverAspis.weights.libra_at libra eq)
      (AspisX1.aspis_r1_cost_probe.weights.libra_at (HasTr.tr libra) (HasTr.tr eq)) := by
  unfold ProverAspis.weights.libra_at AspisX1.aspis_r1_cost_probe.weights.libra_at
  apply RevLiftOkWith.bind pa_eby_new_rev; intro dot _
  unfold ProverAspis.weights.libra_at_loop AspisX1.aspis_r1_cost_probe.weights.libra_at_loop
  refine RevLiftOk.loop ?_ (({ start := 0#usize, «end» := 4#usize } : core.ops.range.Range Usize), dot) ⟨trivial, trivial⟩
  intro ⟨it, d1⟩ _
  unfold ProverAspis.weights.libra_at_loop.body AspisX1.aspis_r1_cost_probe.weights.libra_at_loop.body
  apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none =>
    apply RevLiftOkWith.bind (pa_eby_finish_rev d1); intro we hwe
    exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok we)) rfl hwe
  | some j =>
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize libra j hlib); intro we _
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize eq j heq); intro q _
    apply RevLiftOkWith.bind (pa_eby_push_rev d1 we q); intro ⟨r, d2⟩ _
    cases r with
    | Ok _ => exact RevLiftOkWith.ok (a := ControlFlow.cont (it1, d2)) rfl ⟨trivial, trivial⟩
    | Err _ => exact RevLiftOkWith.ok (a := ControlFlow.done (core.result.Result.Err ProverAspis.verifier.Error.Parse)) rfl trivial

private theorem pa_weights_kappa_sum_rev
    (kappa : ProverAspis.aspis_core.field.wide_exact.WideExact) (hk : CanonWide kappa)
    (parts : Array ProverAspis.aspis_core.field.wide_exact.WideExact 7#usize) (hp : HasCanon.canon parts) :
    RevLiftOk
      (ProverAspis.weights.kappa_sum kappa parts)
      (AspisX1.aspis_r1_cost_probe.weights.kappa_sum (HasTr.tr kappa) (HasTr.tr parts)) := by
  unfold ProverAspis.weights.kappa_sum AspisX1.aspis_r1_cost_probe.weights.kappa_sum
  apply RevLiftOkWith.bind (pa_weights_powers_rev 7#usize kappa hk); intro k hk_arr
  unfold ProverAspis.weights.kappa_sum_loop AspisX1.aspis_r1_cost_probe.weights.kappa_sum_loop
  rw [← trWideExact_zero_w]
  refine RevLiftOk.loop ?_
    (({ start := 0#usize, «end» := 7#usize } : core.ops.range.Range Usize),
     ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO)
    ⟨trivial, canon_wide_zero⟩
  intro ⟨it, sum⟩ ⟨_, hsum⟩
  unfold ProverAspis.weights.kappa_sum_loop.body AspisX1.aspis_r1_cost_probe.weights.kappa_sum_loop.body
  apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact RevLiftOkWith.ok (a := ControlFlow.done sum) rfl hsum
  | some kind =>
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize k kind hk_arr); intro we hwe
    apply RevLiftOkWith.bind (RevLiftOk.array_index_usize parts kind hp); intro we1 hwe1
    apply RevLiftOkWith.bind (wide_mul_rev we we1 hwe hwe1); intro we2 hwe2
    apply RevLiftOkWith.bind (wide_add_rev sum we2 hsum hwe2); intro sum1 hsum1
    exact RevLiftOkWith.ok (a := ControlFlow.cont (it1, sum1)) rfl ⟨trivial, hsum1⟩

private theorem pa_variant_ne_eq_x1_rev (v1 v2 : ProverAspis.transport.Variant) :
    core.cmp.PartialEq.ne.trait_default
      AspisX1.aspis_r1_cost_probe.transport.Variant.Insts.CoreCmpPartialEqVariant
      (trVariant v1) (trVariant v2) =
    core.cmp.PartialEq.ne.trait_default
      ProverAspis.transport.Variant.Insts.CoreCmpPartialEqVariant v1 v2 := by
  cases v1 <;> cases v2 <;>
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      AspisX1.aspis_r1_cost_probe.transport.Variant.Insts.CoreCmpPartialEqVariant
      AspisX1.aspis_r1_cost_probe.transport.Variant.Insts.CoreCmpPartialEqVariant.eq
      AspisX1.aspis_r1_cost_probe.transport.Variant.read_discriminant
      ProverAspis.transport.Variant.Insts.CoreCmpPartialEqVariant
      ProverAspis.transport.Variant.Insts.CoreCmpPartialEqVariant.eq
      ProverAspis.transport.Variant.read_discriminant
      trVariant <;> simp

theorem pa_weights_mle_at_rev
    (self : ProverAspis.weights.Weights) (hself : CanonWeights self)
    (alpha : Slice ProverAspis.aspis_core.field.wide_exact.WideExact) (halpha : HasCanon.canon alpha)
    (kappa : ProverAspis.aspis_core.field.wide_exact.WideExact) (hkappa : CanonWide kappa)
    (eq : Array ProverAspis.aspis_core.field.QM31 64#usize) (heq : HasCanon.canon eq)
    (digits : Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 3#usize) (hdig : HasCanon.canon digits) :
    RevLiftOk
      (ProverAspis.weights.Weights.mle_at self alpha kappa eq digits)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.mle_at
        (HasTr.tr self) (HasTr.tr alpha) (HasTr.tr kappa) (HasTr.tr eq) (HasTr.tr digits)) := by
  unfold ProverAspis.weights.Weights.mle_at AspisX1.aspis_r1_cost_probe.weights.Weights.mle_at
  dsimp only [HasTr.tr, trWeights]
  apply RevLiftOkWith.bind
    (RevLiftOkWith.of_eq (pa_variant_ne_eq_x1_rev self.variant ProverAspis.transport.Variant.S2).symm)
  intro b _
  apply RevLiftOkWith.ite
  · intro _; exact RevLiftOkWith.ok (a := core.result.Result.Err ProverAspis.verifier.Error.Parse) rfl trivial
  · intro _
    have hlen : Slice.len (mapSlice trWideExact alpha) = Slice.len alpha := by
      apply UScalar.eq_of_val_eq
      simp only [Slice.len]
      rw [PlatformWord.usize_ofNatCore_val, PlatformWord.usize_ofNatCore_val]
      rw [mapSlice_val, List.length_map]
    rw [hlen]
    apply RevLiftOkWith.ite
    · intro _; exact RevLiftOkWith.ok (a := core.result.Result.Err ProverAspis.verifier.Error.Parse) rfl trivial
    · intro _
      apply RevLiftOkWith.bind (RevLiftOk.slice_index_usize alpha 0#usize halpha); intro we hwe
      apply RevLiftOkWith.bind (pa_weights_powers_rev 4#usize we hwe); intro ap0 hap0
      apply RevLiftOkWith.bind (RevLiftOk.slice_index_usize alpha 1#usize halpha); intro we1 hwe1
      apply RevLiftOkWith.bind (pa_weights_powers_rev 4#usize we1 hwe1); intro ap1 hap1
      have hrep : HasTr.tr (Array.repeat 7#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) =
          Array.repeat 7#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO := by
        change mapArray trWideExact _ = _; rw [mapArray_repeat, trWideExact_zero_w]
      rw [← hrep]
      apply RevLiftOkWith.bind
        (pa_weights_product_rows_rev self hself ap0 hap0 ap1 hap1 digits hdig _ (canon_array_repeat canon_wide_zero))
      intro ⟨r, parts1⟩ ⟨hr, hparts1⟩
      apply RevLiftOkWith.bind (RevLiftOk.try_branch r hr); intro cf _
      cases cf with
      | Continue _ =>
        apply RevLiftOkWith.bind (pa_weights_inactive_groups_rev eq heq); intro groups hgrp
        apply RevLiftOkWith.bind (pa_weights_inactive_tensor_rev ap0 hap0 ap1 hap1 groups hgrp); intro r1 hr1
        apply RevLiftOkWith.bind (RevLiftOk.try_branch r1 hr1); intro cf1 hcf1
        cases cf1 with
        | Continue val =>
          apply RevLiftOk.array_index_mut_usize parts1 0#usize hparts1
          intro _ b1 b2 _ hback
          simp only [uncurry_apply_pair]
          apply RevLiftOkWith.bind (pa_weights_factored_s2_libra_rev ap0 hap0 ap1 hap1 self.extra hself.2.2)
          intro libra hlib
          apply RevLiftOkWith.bind (pa_weights_libra_at_rev libra hlib eq heq); intro r2 hr2
          apply RevLiftOkWith.bind (RevLiftOk.try_branch r2 hr2); intro cf2 hcf2
          cases cf2 with
          | Continue val1 =>
            have ⟨hb_eq, hb_c⟩ := hback val hcf1
            rw [← hb_eq]
            apply RevLiftOkWith.bind (RevLiftOk.array_update (b1 val) 4#usize val1 hb_c hcf2); intro parts3 hparts3
            apply RevLiftOkWith.bind (pa_weights_kappa_sum_rev kappa hkappa parts3 hparts3); intro we2 hwe2
            exact RevLiftOkWith.ok (a := core.result.Result.Ok we2) rfl hwe2
          | Break residual => exact RevLiftOk.from_residual residual
        | Break residual => exact RevLiftOk.from_residual residual
      | Break residual => exact RevLiftOk.from_residual residual

#print axioms pa_weights_new_rev
#print axioms pa_weights_mle_at_rev

end CpVerif.Reverse
end
