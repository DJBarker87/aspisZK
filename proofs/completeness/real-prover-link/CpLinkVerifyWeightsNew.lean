import PlatformWord
import CpLinkVerifyFinalParts

/-! # Cross-Emission Bridge for `weights.Weights.new` (`ProverAspis` → `AspisX1`)

Proves canonical-preserving cross-emission equivalence (`LiftOk`) for:
1. `aspis_core.state_only_prefix.state_only_statement_points` & `r0.statement_points`
2. `weights.double`, `weights.Weights.new_loop0`, `weights.Weights.new_loop1`,
   `weights.Weights.box_from_parts`, and **`weights.Weights.new`**.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace CpLink.VerifyBridge

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8

/-! ## Helpers for `Array.make` -/

theorem mapArray_make2 {α β : Type _} (f : α → β) (x0 x1 : α) :
    mapArray f (Array.make 2#usize [x0, x1]) = Array.make 2#usize [f x0, f x1] := by
  apply array_eq_of_val_eq_l
  rw [mapArray_val, Array.make_val, Array.make_val]; rfl

theorem mapArray_make3 {α β : Type _} (f : α → β) (x0 x1 x2 : α) :
    mapArray f (Array.make 3#usize [x0, x1, x2]) = Array.make 3#usize [f x0, f x1, f x2] := by
  apply array_eq_of_val_eq_l
  rw [mapArray_val, Array.make_val, Array.make_val]; rfl

theorem mapArray_make4 {α β : Type _} (f : α → β) (x0 x1 x2 x3 : α) :
    mapArray f (Array.make 4#usize [x0, x1, x2, x3]) = Array.make 4#usize [f x0, f x1, f x2, f x3] := by
  apply array_eq_of_val_eq_l
  rw [mapArray_val, Array.make_val, Array.make_val]; rfl

theorem canon_make2 {α : Type _} [HasCanon α] {x0 x1 : α}
    (h0 : HasCanon.canon x0) (h1 : HasCanon.canon x1) :
    HasCanon.canon (Array.make 2#usize [x0, x1]) := by
  intro y hy; rw [Array.make_val] at hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl <;> assumption

theorem canon_make3 {α : Type _} [HasCanon α] {x0 x1 x2 : α}
    (h0 : HasCanon.canon x0) (h1 : HasCanon.canon x1) (h2 : HasCanon.canon x2) :
    HasCanon.canon (Array.make 3#usize [x0, x1, x2]) := by
  intro y hy; rw [Array.make_val] at hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl <;> assumption

theorem canon_make4 {α : Type _} [HasCanon α] {x0 x1 x2 x3 : α}
    (h0 : HasCanon.canon x0) (h1 : HasCanon.canon x1)
    (h2 : HasCanon.canon x2) (h3 : HasCanon.canon x3) :
    HasCanon.canon (Array.make 4#usize [x0, x1, x2, x3]) := by
  intro y hy; rw [Array.make_val] at hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> assumption

theorem pa_transport_TAU_eq_x1 :
    ProverAspis.transport.TAU = AspisX1.aspis_r1_cost_probe.transport.TAU := by
  unfold ProverAspis.transport.TAU AspisX1.aspis_r1_cost_probe.transport.TAU; rfl

/-! ## Section 1: `state_only_statement_points` -/

theorem pa_statement_points_loop_lift
    (z : Array ProverAspis.aspis_core.field.QM31 10#usize) (hz : HasCanon.canon z)
    (succ : Array ProverAspis.aspis_core.field.QM31 10#usize) (hsucc : HasCanon.canon succ)
    (carry : ProverAspis.aspis_core.field.QM31) (hcarry : PVQM31.CanonQM31 carry)
    (coord : Usize) :
    LiftOk
      (ProverAspis.aspis_core.state_only_prefix.state_only_statement_points_loop z succ carry coord)
      (AspisX1.aspis_core.state_only_prefix.state_only_statement_points_loop
        (HasTr.tr z) (HasTr.tr succ) (HasTr.tr carry) coord) := by
  unfold ProverAspis.aspis_core.state_only_prefix.state_only_statement_points_loop
    AspisX1.aspis_core.state_only_prefix.state_only_statement_points_loop
  refine LiftOk.loop ?_ (succ, carry, coord) ⟨hsucc, hcarry, trivial⟩
  intro ⟨s1, c1, coord1⟩ ⟨hs1, hc1, _⟩
  unfold ProverAspis.aspis_core.state_only_prefix.state_only_statement_points_loop.body
    AspisX1.aspis_core.state_only_prefix.state_only_statement_points_loop.body
  apply LiftOkWith.ite
  · intro _
    simp only [Aeneas.Std.lift, bind_ok]
    apply LiftOkWith.bind (LiftOk.array_index_usize z (Std.Usize.wrapping_sub coord1 1#usize) hz); intro bit hbit
    apply LiftOkWith.bind (qm31_mul_lift bit c1 hbit hc1); intro bc hbc
    apply LiftOkWith.bind (qm31_add_lift bit c1 hbit hc1); intro q hq
    apply LiftOkWith.bind (qm31_add_lift bc bc hbc hbc); intro q1 hq1
    apply LiftOkWith.bind (qm31_sub_lift q q1 hq hq1); intro q2 hq2
    apply LiftOkWith.bind (LiftOk.array_update s1 (Std.Usize.wrapping_sub coord1 1#usize) q2 hs1 hq2); intro a ha
    exact LiftOkWith.ok (a := ControlFlow.cont (a, bc, Std.Usize.wrapping_sub coord1 1#usize))
      ⟨ha, hbc, trivial⟩
  · intro _
    exact LiftOkWith.ok (a := ControlFlow.done s1) hs1

theorem pa_statement_points_lift
    (z : Array ProverAspis.aspis_core.field.QM31 10#usize) (hz : HasCanon.canon z) :
    LiftOk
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
  apply LiftOkWith.bind
    (pa_statement_points_loop_lift z hz z hz ProverAspis.aspis_core.field.QM31.ONE canon_qm31_one _)
  intro succ hsucc
  apply LiftOkWith.bind (LiftOk.array_index_usize z 7#usize hz); intro q hq
  apply LiftOkWith.bind (qm31_sub_lift ProverAspis.aspis_core.field.QM31.ONE q canon_qm31_one hq); intro q1 hq1
  apply LiftOkWith.bind (LiftOk.array_update z 7#usize q1 hz hq1); intro ab hab
  apply LiftOkWith.bind (LiftOk.array_index_usize ab 6#usize hab); intro q2 hq2
  apply LiftOkWith.bind (qm31_sub_lift ProverAspis.aspis_core.field.QM31.ONE q2 canon_qm31_one hq2); intro q3 hq3
  apply LiftOkWith.bind (LiftOk.array_update ab 6#usize q3 hab hq3); intro ab1 hab1
  rw [← mapArray_make3 (HasTr.tr)]
  exact LiftOkWith.ok (a := Array.make 3#usize [z, succ, ab1]) (canon_make3 hz hsucc hab1)

/-! ## Section 2: `weights.double` and `weights.Weights.new` -/

theorem pa_weights_double_lift (x : ProverAspis.aspis_core.field.QM31) (hx : PVQM31.CanonQM31 x) :
    LiftOk
      (ProverAspis.weights.double x)
      (AspisX1.aspis_r1_cost_probe.weights.double (HasTr.tr x)) := by
  unfold ProverAspis.weights.double AspisX1.aspis_r1_cost_probe.weights.double
  apply LiftOkWith.bind (qm31_mul_lift x x hx hx); intro q hq
  apply LiftOkWith.bind (qm31_add_lift q q hq hq); intro q1 hq1
  rw [← trQM31_one]
  exact qm31_sub_lift q1 ProverAspis.aspis_core.field.QM31.ONE hq1 canon_qm31_one

theorem pa_weights_new_loop0_loop0_lift
    (iter : core.ops.range.Range Usize)
    (points : Array (Array ProverAspis.aspis_core.field.QM31 10#usize) 3#usize) (hp : HasCanon.canon points)
    (factors : Array (Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 5#usize) 5#usize)
    (hf : HasCanon.canon factors) (k : Usize) :
    LiftOk
      (ProverAspis.weights.Weights.new_loop0_loop0 iter points factors k)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop0_loop0 iter (HasTr.tr points) (HasTr.tr factors) k) := by
  unfold ProverAspis.weights.Weights.new_loop0_loop0
    AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop0_loop0
  refine LiftOk.loop ?_ (iter, factors) ⟨trivial, hf⟩
  intro ⟨it, fac⟩ ⟨_, hfac⟩
  unfold ProverAspis.weights.Weights.new_loop0_loop0.body
    AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop0_loop0.body
  apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact LiftOkWith.ok (a := ControlFlow.done fac) hfac
  | some d =>
    rw [← pa_transport_TAU_eq_x1]
    apply LiftOkWith.bind_eq; intro i
    simp only [Aeneas.Std.lift, bind_ok]
    apply LiftOkWith.bind (LiftOk.array_index_usize points k hp); intro a ha
    apply LiftOkWith.bind (LiftOk.array_index_usize a _ ha); intro a1 ha1
    apply LiftOkWith.bind (LiftOk.array_index_usize a _ ha); intro b hb
    rw [← trQM31_one]
    apply LiftOkWith.bind (qm31_sub_lift ProverAspis.aspis_core.field.QM31.ONE a1 canon_qm31_one ha1); intro q hq
    apply LiftOkWith.bind (qm31_sub_lift ProverAspis.aspis_core.field.QM31.ONE b canon_qm31_one hb); intro q1 hq1
    apply LiftOkWith.bind (qm31_mul_lift q q1 hq hq1); intro q2 hq2
    apply LiftOkWith.bind (qm31_mul_lift a1 q1 ha1 hq1); intro q3 hq3
    apply LiftOkWith.bind (qm31_mul_lift q b hq hb); intro q4 hq4
    apply LiftOkWith.bind (qm31_mul_lift a1 b ha1 hb); intro q5 hq5
    apply LiftOk.array_index_mut_usize fac k hfac
    intro a2 b1 b2 ha2 hback
    rw [← mapArray_make4 (HasTr.tr)]
    apply LiftOkWith.bind (LiftOk.array_update a2 d (Array.make 4#usize [q2, q3, q4, q5]) ha2 (canon_make4 hq2 hq3 hq4 hq5))
    intro a3 ha3
    have ⟨hb_eq, hb_c⟩ := hback a3 ha3
    rw [← hb_eq]
    exact LiftOkWith.ok (a := ControlFlow.cont (it1, b1 a3)) ⟨trivial, hb_c⟩

theorem pa_weights_new_loop0_lift
    (iter : core.ops.range.Range Usize)
    (points : Array (Array ProverAspis.aspis_core.field.QM31 10#usize) 3#usize) (hp : HasCanon.canon points)
    (factors : Array (Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 5#usize) 5#usize)
    (hf : HasCanon.canon factors) :
    LiftOk
      (ProverAspis.weights.Weights.new_loop0 iter points factors)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop0 iter (HasTr.tr points) (HasTr.tr factors)) := by
  unfold ProverAspis.weights.Weights.new_loop0
    AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop0
  refine LiftOk.loop ?_ (iter, factors) ⟨trivial, hf⟩
  intro ⟨it, fac⟩ ⟨_, hfac⟩
  unfold ProverAspis.weights.Weights.new_loop0.body
    AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop0.body
  apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact LiftOkWith.ok (a := ControlFlow.done fac) hfac
  | some k =>
    apply LiftOkWith.bind (pa_weights_new_loop0_loop0_lift { start := 0#usize, «end» := 5#usize } points hp fac hfac k)
    intro fac1 hfac1
    exact LiftOkWith.ok (a := ControlFlow.cont (it1, fac1)) ⟨trivial, hfac1⟩

theorem pa_weights_new_loop1_loop0_lift
    (iter : core.ops.range.Range Usize)
    (factors : Array (Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 5#usize) 5#usize)
    (hf : HasCanon.canon factors) (k : Usize)
    (x : ProverAspis.aspis_core.field.QM31) (hx : PVQM31.CanonQM31 x) :
    LiftOk
      (ProverAspis.weights.Weights.new_loop1_loop0 iter factors k x)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop1_loop0 iter (HasTr.tr factors) k (HasTr.tr x)) := by
  unfold ProverAspis.weights.Weights.new_loop1_loop0
    AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop1_loop0
  refine LiftOk.loop ?_ (iter, factors, x) ⟨trivial, hf, hx⟩
  intro ⟨it, fac, x0⟩ ⟨_, hfac, hx0⟩
  unfold ProverAspis.weights.Weights.new_loop1_loop0.body
    AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop1_loop0.body
  apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact LiftOkWith.ok (a := ControlFlow.done fac) hfac
  | some d =>
    apply LiftOkWith.bind (pa_weights_double_lift x0 hx0); intro y hy
    apply LiftOkWith.bind (qm31_mul_lift x0 y hx0 hy); intro q hq
    simp only [Aeneas.Std.lift, bind_ok]
    apply LiftOk.array_index_mut_usize fac (Std.Usize.wrapping_add 3#usize k) hfac
    intro a b1 b2 ha hback
    simp only [uncurry_apply_pair]
    have hmk : HasTr.tr (Array.make 4#usize [ProverAspis.aspis_core.field.QM31.ONE, x0, y, q]) =
        Array.make 4#usize [AspisX1.aspis_core.field.QM31.ONE, HasTr.tr x0, HasTr.tr y, HasTr.tr q] := by
      rw [← trQM31_one]; exact mapArray_make4 trQM31 _ _ _ _
    rw [← hmk]
    apply LiftOkWith.bind
      (LiftOk.array_update a d (Array.make 4#usize [ProverAspis.aspis_core.field.QM31.ONE, x0, y, q])
        ha (canon_make4 canon_qm31_one hx0 hy hq))
    intro a1 ha1
    apply LiftOkWith.bind (pa_weights_double_lift y hy); intro x1 hx1
    have ⟨hb_eq, hb_c⟩ := hback a1 ha1
    rw [← hb_eq]
    exact LiftOkWith.ok (a := ControlFlow.cont (it1, b1 a1, x1)) ⟨trivial, hb_c, hx1⟩

theorem pa_weights_new_loop1_lift
    (iter : core.ops.range.Range Usize)
    (z : Array ProverAspis.aspis_core.circle.SecureCirclePoint 2#usize) (hz : HasCanon.canon z)
    (factors : Array (Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 5#usize) 5#usize)
    (hf : HasCanon.canon factors) :
    LiftOk
      (ProverAspis.weights.Weights.new_loop1 iter z factors)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop1 iter (HasTr.tr z) (HasTr.tr factors)) := by
  unfold ProverAspis.weights.Weights.new_loop1
    AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop1
  refine LiftOk.loop ?_ (iter, factors) ⟨trivial, hf⟩
  intro ⟨it, fac⟩ ⟨_, hfac⟩
  unfold ProverAspis.weights.Weights.new_loop1.body
    AspisX1.aspis_r1_cost_probe.weights.Weights.new_loop1.body
  apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact LiftOkWith.ok (a := ControlFlow.done fac) hfac
  | some k =>
    apply LiftOkWith.bind (LiftOk.array_index_usize z k hz); intro scp hscp
    apply LiftOkWith.bind (qm31_mul_lift scp.x scp.y hscp.1 hscp.2); intro q hq
    simp only [Aeneas.Std.lift, bind_ok]
    apply LiftOk.array_index_mut_usize fac (Std.Usize.wrapping_add 3#usize k) hfac
    intro a b1 b2 ha hback
    simp only [uncurry_apply_pair]
    have hmk : HasTr.tr (Array.make 4#usize [ProverAspis.aspis_core.field.QM31.ONE, scp.y, scp.x, q]) =
        Array.make 4#usize [AspisX1.aspis_core.field.QM31.ONE, (HasTr.tr scp).y, (HasTr.tr scp).x, HasTr.tr q] := by
      rw [← trQM31_one]; exact mapArray_make4 trQM31 _ _ _ _
    rw [← hmk]
    apply LiftOkWith.bind
      (LiftOk.array_update a 0#usize (Array.make 4#usize [ProverAspis.aspis_core.field.QM31.ONE, scp.y, scp.x, q])
        ha (canon_make4 canon_qm31_one hscp.2 hscp.1 hq))
    intro a1 ha1
    apply LiftOkWith.bind (pa_weights_double_lift scp.x hscp.1); intro x hx
    have ⟨hb_eq, hb_c⟩ := hback a1 ha1
    rw [← hb_eq]
    apply LiftOkWith.bind (pa_weights_new_loop1_loop0_lift { start := 1#usize, «end» := 5#usize } (b1 a1) hb_c k x hx)
    intro fac1 hfac1
    exact LiftOkWith.ok (a := ControlFlow.cont (it1, fac1)) ⟨trivial, hfac1⟩

theorem pa_weights_new_lift
    (variant : ProverAspis.transport.Variant)
    (alpha : Array ProverAspis.aspis_core.field.QM31 10#usize) (halpha : HasCanon.canon alpha)
    (z : Array ProverAspis.aspis_core.circle.SecureCirclePoint 2#usize) (hz : HasCanon.canon z) :
    LiftOk
      (ProverAspis.weights.Weights.new variant alpha z)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.new (HasTr.tr variant) (HasTr.tr alpha) (HasTr.tr z)) := by
  unfold ProverAspis.weights.Weights.new AspisX1.aspis_r1_cost_probe.weights.Weights.new
  apply LiftOkWith.bind (pa_statement_points_lift alpha halpha); intro points hpoints
  apply LiftOkWith.bind (LiftOk.array_index_usize alpha 8#usize halpha); intro q hq
  apply LiftOkWith.bind (LiftOk.array_index_usize alpha 9#usize halpha); intro q1 hq1
  dsimp only
  have hrep0 : HasTr.tr (Array.repeat 5#usize (Array.repeat 5#usize (Array.repeat 4#usize ProverAspis.aspis_core.field.QM31.ZERO))) =
      Array.repeat 5#usize (Array.repeat 5#usize (Array.repeat 4#usize AspisX1.aspis_core.field.QM31.ZERO)) := by
    change mapArray (mapArray (mapArray trQM31)) _ = _
    rw [mapArray_repeat, mapArray_repeat, mapArray_repeat, trQM31_zero_l]
  have hrep0_c : HasCanon.canon (Array.repeat 5#usize (Array.repeat 5#usize (Array.repeat 4#usize ProverAspis.aspis_core.field.QM31.ZERO))) :=
    canon_array_repeat (canon_array_repeat (canon_array_repeat canon_qm31_zero))
  rw [← hrep0]
  apply LiftOkWith.bind (pa_weights_new_loop0_lift { start := 0#usize, «end» := 3#usize } points hpoints _ hrep0_c)
  intro fac1 hfac1
  apply LiftOkWith.bind (pa_weights_new_loop1_lift { start := 0#usize, «end» := 2#usize } z hz fac1 hfac1)
  intro fac2 hfac2
  unfold ProverAspis.weights.Weights.box_from_parts AspisX1.aspis_r1_cost_probe.weights.Weights.box_from_parts
  simp only [bind_ok]
  rw [← mapArray_make2 (HasTr.tr)]
  exact LiftOkWith.ok
    (a := core.result.Result.Ok (⟨variant, fac2, points, Array.make 2#usize [q, q1]⟩ : ProverAspis.weights.Weights))
    ⟨hfac2, hpoints, canon_make2 hq hq1⟩

#print axioms pa_statement_points_lift
#print axioms pa_weights_new_lift

end CpLink.VerifyBridge
