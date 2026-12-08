import PlatformWord
import R2LX8Stage8Opening

/-!
# Stage 8 Weights & Materialize Pure Helpers Totality (Exits #7, #8, #10)

Proves totality and output invariants for:
- `aspis_core.r0.heap.filled` (from `try_reserve_exact = ok (.Ok (), out)` with `out.val = []`)
- Exit #7 (`hw`): `weights.Weights.new .S2 alpha z` (`= ok (.Ok w)` with `w.variant = .S2`)
- `weights.Weights.raw w kind j` (for `w.variant = .S2`, `kind < 7`, `j < 1024`)
- Exit #8 (`hinactive`): `prover.opening_inactive q w`
- Exit #10 (`hval1`): `weights.Weights.materialize w kappa` (`= ok (.Ok val1)` with `val1.val.length = 1024`).
-/

noncomputable section
namespace PTOP.R2L.X8

open Aeneas Aeneas.Std Result ProverAspis Pin3Con

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## 1. `aspis_core.r0.heap.filled` totality -/

theorem heap_filled_total {T : Type}
    (copyInst : core.marker.Copy T)
    (hclone : ∀ x : T, copyInst.cloneInst.clone x = ok x)
    (n : Usize) (value : T)
    (htry : ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global (alloc.vec.Vec.new T) n =
      ok (.Ok (), out) ∧ out.val = []) :
    ∃ v : alloc.vec.Vec T,
      aspis_core.r0.heap.filled copyInst n value = ok (.Ok v) ∧ v.val.length = n.val := by
  obtain ⟨out, hres, hout_nil⟩ := htry
  have hsp := alloc.vec.Vec.resize_spec copyInst.cloneInst out n value
    (by simp [hclone, WP.spec_ok])
  obtain ⟨v, hv, hveq⟩ := wp_ok_of_spec_x8 hsp
  refine ⟨v, ?_, ?_⟩
  · unfold aspis_core.r0.heap.filled
    simp only [hres, bind_ok]
    show (do
      let r1 ← core.result.Result.map_err
        (aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError copyInst)
        (core.result.Result.Ok ()) ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let out1 ← alloc.vec.Vec.resize copyInst.cloneInst out n value
        ok (core.result.Result.Ok out1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (alloc.vec.Vec T) (core.convert.FromSame aspis_core.r0.Error) residual) = ok (.Ok v)
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      hv, bind_tc_eq, bind_ok]
  · have hlen := congrArg List.length hveq
    simp [hout_nil] at hlen
    exact hlen

/-! ## 2. Exit #7 (`hw`): `weights.Weights.new .S2` -/

private theorem state_only_statement_points_loop_total (_platform : I1.PlatformWord64)
    (z : Array aspis_core.field.QM31 10#usize) :
    ∀ (k : Nat) (succ_arr : Array aspis_core.field.QM31 10#usize)
      (carry : aspis_core.field.QM31) (coord : Usize),
      coord.val = k → k ≤ 10 →
      ∃ out, aspis_core.state_only_prefix.state_only_statement_points_loop z succ_arr carry coord = ok out := by
  intro k
  induction k with
  | zero =>
    intro succ_arr carry coord hcoord _
    unfold aspis_core.state_only_prefix.state_only_statement_points_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (coord > 0#usize) := by intro hc; change 0 < coord.val at hc; omega
    have hbody : aspis_core.state_only_prefix.state_only_statement_points_loop.body z succ_arr carry coord =
        ok (.done succ_arr) := by
      unfold aspis_core.state_only_prefix.state_only_statement_points_loop.body
      simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨succ_arr, rfl⟩
  | succ k ih =>
    intro succ_arr carry coord hcoord hk
    have h1v : (1#usize).val = 1 := rfl
    have h10v : (10#usize).val = 10 := rfl
    unfold aspis_core.state_only_prefix.state_only_statement_points_loop
    rw [loop.eq_def]; dsimp only
    have hgt : coord > 0#usize := by change 0 < coord.val; omega
    have hc1v : (Usize.wrapping_sub coord 1#usize).val = k := by
      rw [PlatformWord.usize_wrapping_sub_val coord 1#usize (by rw [h1v]; omega), h1v]
      omega
    let c1 := Usize.wrapping_sub coord 1#usize
    have hc1lt : c1.val < (10#usize).val := by
      change (Usize.wrapping_sub coord 1#usize).val < (10#usize).val; rw [hc1v, h10v]; omega
    obtain ⟨bit, hbit⟩ := array_index_ok_x8 z c1 hc1lt
    obtain ⟨bc, hbc⟩ := qm31_mul_total bit carry
    obtain ⟨q, hq⟩ := qm31_add_total bit carry
    obtain ⟨q1, hq1⟩ := qm31_add_total bc bc
    obtain ⟨q2, hq2⟩ := qm31_sub_total q q1
    obtain ⟨a, ha⟩ := array_update_ok_x8 succ_arr c1 q2 hc1lt
    have hbody : aspis_core.state_only_prefix.state_only_statement_points_loop.body z succ_arr carry coord =
        ok (.cont (a, bc, c1)) := by
      unfold aspis_core.state_only_prefix.state_only_statement_points_loop.body
      dsimp only [c1] at hbit ha
      simp only [hgt, ↓reduceIte, hbit, hbc, hq, hq1, hq2, ha, lift, bind_ok]
      rfl
    rw [hbody]; simp only [bind_ok]
    exact ih a bc c1 hc1v (by omega)

private theorem statement_points_total (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) :
    ∃ pts, aspis_core.state_only_prefix.r0.statement_points alpha = ok pts := by
  have h10v : (10#usize).val = 10 := rfl
  have h7v : (7#usize).val = 7 := rfl
  have h6v : (6#usize).val = 6 := rfl
  unfold aspis_core.state_only_prefix.r0.statement_points
    aspis_core.state_only_prefix.state_only_statement_points
  have hlen : (Slice.len (Array.to_slice alpha)).val = 10 := by
    simp [Slice.len, Array.to_slice, alpha.property, h10v]
  obtain ⟨succ_arr, hsucc⟩ := state_only_statement_points_loop_total platform alpha
    10 alpha aspis_core.field.QM31.ONE (Slice.len (Array.to_slice alpha)) hlen (by omega)
  obtain ⟨q, hq⟩ := array_index_ok_x8 alpha 7#usize (by rw [h7v, h10v]; omega)
  obtain ⟨q1, hq1⟩ := qm31_sub_total aspis_core.field.QM31.ONE q
  obtain ⟨abs0, habs0⟩ := array_update_ok_x8 alpha 7#usize q1 (by rw [h7v, h10v]; omega)
  obtain ⟨q2, hq2⟩ := array_index_ok_x8 abs0 6#usize (by rw [h6v, h10v]; omega)
  obtain ⟨q3, hq3⟩ := qm31_sub_total aspis_core.field.QM31.ONE q2
  obtain ⟨abs1, habs1⟩ := array_update_ok_x8 abs0 6#usize q3 (by rw [h6v, h10v]; omega)
  simp only [hsucc, hq, hq1, habs0, hq2, hq3, habs1, lift, bind_ok]
  exact ⟨_, rfl⟩

private theorem tau_entry_lt_5_w (_platform : I1.PlatformWord64) (d : Usize) (hd : d.val < 5) :
    ∃ t : Usize, Array.index_usize transport.TAU d = ok t ∧ t.val < 5 := by
  have h5v : (5#usize).val = 5 := rfl
  obtain ⟨t, ht⟩ := array_index_ok_x8 transport.TAU d (by rw [h5v]; exact hd)
  refine ⟨t, ht, ?_⟩
  have hlen : d.val < transport.TAU.val.length := by rw [transport.TAU.property, h5v]; exact hd
  have hteq : t = transport.TAU.val[d.val]'hlen := by
    have : Array.index_usize transport.TAU d = ok (transport.TAU.val[d.val]'hlen) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hlen]
    rw [ht] at this; simpa using this
  rw [hteq]
  have h0 : (0#usize).val = 0 := rfl
  have h1 : (1#usize).val = 1 := rfl
  have h2 : (2#usize).val = 2 := rfl
  have h3 : (3#usize).val = 3 := rfl
  have h4 : (4#usize).val = 4 := rfl
  have hdv : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 4 := by omega
  rcases hdv with h | h | h | h | h <;>
    simp [transport.TAU, h, h0, h1, h2, h3, h4]

private theorem weights_new_loop0_inner_total (platform : I1.PlatformWord64)
    (points : Array (Array aspis_core.field.QM31 10#usize) 3#usize)
    (k : Usize) (hk : k.val < 3) :
    ∀ (m : Nat) (s : Usize)
      (factors : Array (Array (Array aspis_core.field.QM31 4#usize) 5#usize) 5#usize),
      s.val + m = 5 →
      ∃ out, weights.Weights.new_loop0_loop0 { start := s, «end» := 5#usize } points factors k = ok out := by
  intro m
  induction m with
  | zero =>
    intro s factors hs
    have h5v : (5#usize).val = 5 := rfl
    unfold weights.Weights.new_loop0_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_done_stage8 s 5#usize (by rw [h5v]; omega)
    have hbody : weights.Weights.new_loop0_loop0.body points k { start := s, «end» := 5#usize } factors =
        ok (.done factors) := by
      unfold weights.Weights.new_loop0_loop0.body; simp only [hnext, bind_ok]; rfl
    rw [hbody]; simp only [bind_ok]; exact ⟨factors, rfl⟩
  | succ m ih =>
    intro s factors hs
    have h5v : (5#usize).val = 5 := rfl
    have h3v : (3#usize).val = 3 := rfl
    have h10v : (10#usize).val = 10 := rfl
    have h2v : (2#usize).val = 2 := rfl
    have h9v : (9#usize).val = 9 := rfl
    have h8v : (8#usize).val = 8 := rfl
    unfold weights.Weights.new_loop0_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_stage8 platform s 5#usize (by rw [h5v]; omega)
    obtain ⟨t, ht, ht5⟩ := tau_entry_lt_5_w platform s (by omega)
    have hi1v : (Usize.wrapping_mul 2#usize t).val = 2 * t.val := by
      simpa [h2v] using PlatformWord.usize_wrapping_mul_val 2#usize t (by rw [h2v]; omega)
    have hi2v : (Usize.wrapping_sub 9#usize (Usize.wrapping_mul 2#usize t)).val = 9 - 2 * t.val := by
      simpa [h9v, hi1v] using
        PlatformWord.usize_wrapping_sub_val 9#usize (Usize.wrapping_mul 2#usize t)
          (by rw [h9v, hi1v]; omega)
    have hi4v : (Usize.wrapping_sub 8#usize (Usize.wrapping_mul 2#usize t)).val = 8 - 2 * t.val := by
      simpa [h8v, hi1v] using
        PlatformWord.usize_wrapping_sub_val 8#usize (Usize.wrapping_mul 2#usize t)
          (by rw [h8v, hi1v]; omega)
    obtain ⟨a, ha⟩ := array_index_ok_x8 points k (by rw [h3v]; exact hk)
    obtain ⟨a1, ha1⟩ := array_index_ok_x8 a (Usize.wrapping_sub 9#usize (Usize.wrapping_mul 2#usize t))
      (by rw [h10v, hi2v]; omega)
    obtain ⟨b, hb⟩ := array_index_ok_x8 a (Usize.wrapping_sub 8#usize (Usize.wrapping_mul 2#usize t))
      (by rw [h10v, hi4v]; omega)
    obtain ⟨q, hq⟩ := qm31_sub_total aspis_core.field.QM31.ONE a1
    obtain ⟨q1, hq1⟩ := qm31_sub_total aspis_core.field.QM31.ONE b
    obtain ⟨q2, hq2⟩ := qm31_mul_total q q1
    obtain ⟨q3, hq3⟩ := qm31_mul_total a1 q1
    obtain ⟨q4, hq4⟩ := qm31_mul_total q b
    obtain ⟨q5, hq5⟩ := qm31_mul_total a1 b
    obtain ⟨⟨a2, back⟩, him⟩ := array_index_mut_ok_x8 factors k (by rw [h5v]; omega)
    obtain ⟨a3, ha3⟩ := array_update_ok_x8 a2 s (Array.make 4#usize [q2, q3, q4, q5]) (by rw [h5v]; omega)
    have hs1v : (Usize.wrapping_add s 1#usize).val = s.val + 1 :=
      usize_wrapping_add_one_x8 platform s (by omega)
    have hbody : weights.Weights.new_loop0_loop0.body points k { start := s, «end» := 5#usize } factors =
        ok (.cont ({ start := Usize.wrapping_add s 1#usize, «end» := 5#usize }, back a3)) := by
      unfold weights.Weights.new_loop0_loop0.body
      simp only [hnext, lift, bind_ok]
      show (do
        let i ← Array.index_usize transport.TAU s
        let i1 := Usize.wrapping_mul 2#usize i
        let i2 := Usize.wrapping_sub 9#usize i1
        let a ← Array.index_usize points k
        let a1 ← Array.index_usize a i2
        let i3 := Usize.wrapping_mul 2#usize i
        let i4 := Usize.wrapping_sub 8#usize i3
        let b ← Array.index_usize a i4
        let q ← aspis_core.field.QM31.sub aspis_core.field.QM31.ONE a1
        let q1 ← aspis_core.field.QM31.sub aspis_core.field.QM31.ONE b
        let q2 ← aspis_core.field.QM31.mul q q1
        let q3 ← aspis_core.field.QM31.mul a1 q1
        let q4 ← aspis_core.field.QM31.mul q b
        let q5 ← aspis_core.field.QM31.mul a1 b
        let (a2, index_mut_back) ← Array.index_mut_usize factors k
        let a3 ← Array.update a2 s (Array.make 4#usize [q2, q3, q4, q5])
        ok (ControlFlow.cont (({ start := Usize.wrapping_add s 1#usize, «end» := 5#usize } : core.ops.range.Range Usize), index_mut_back a3))) = _
      simp only [ht, ha, ha1, hb, hq, hq1, hq2, hq3, hq4, hq5, him, bind_tc_eq, bind_ok]
      show (do let a3 ← Array.update a2 s (Array.make 4#usize [q2, q3, q4, q5]); ok (ControlFlow.cont (({ start := Usize.wrapping_add s 1#usize, «end» := 5#usize } : core.ops.range.Range Usize), back a3))) = _
      simp only [ha3, bind_tc_eq, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih (Usize.wrapping_add s 1#usize) (back a3) (by omega)

private theorem weights_new_loop0_total (platform : I1.PlatformWord64)
    (points : Array (Array aspis_core.field.QM31 10#usize) 3#usize) :
    ∀ (m : Nat) (s : Usize)
      (factors : Array (Array (Array aspis_core.field.QM31 4#usize) 5#usize) 5#usize),
      s.val + m = 3 →
      ∃ out, weights.Weights.new_loop0 { start := s, «end» := 3#usize } points factors = ok out := by
  intro m
  induction m with
  | zero =>
    intro s factors hs
    have h3v : (3#usize).val = 3 := rfl
    unfold weights.Weights.new_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_done_stage8 s 3#usize (by rw [h3v]; omega)
    have hbody : weights.Weights.new_loop0.body points { start := s, «end» := 3#usize } factors =
        ok (.done factors) := by
      unfold weights.Weights.new_loop0.body; simp only [hnext, bind_ok]; rfl
    rw [hbody]; simp only [bind_ok]; exact ⟨factors, rfl⟩
  | succ m ih =>
    intro s factors hs
    have h3v : (3#usize).val = 3 := rfl
    have h0v : (0#usize).val = 0 := rfl
    unfold weights.Weights.new_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_stage8 platform s 3#usize (by rw [h3v]; omega)
    obtain ⟨f1, hf1⟩ := weights_new_loop0_inner_total platform points s (by omega) 5 0#usize factors (by omega)
    have hs1v : (Usize.wrapping_add s 1#usize).val = s.val + 1 :=
      usize_wrapping_add_one_x8 platform s (by omega)
    have hbody : weights.Weights.new_loop0.body points { start := s, «end» := 3#usize } factors =
        ok (.cont ({ start := Usize.wrapping_add s 1#usize, «end» := 3#usize }, f1)) := by
      unfold weights.Weights.new_loop0.body
      simp only [hnext, bind_ok]
      show (do let f1 ← weights.Weights.new_loop0_loop0 { start := 0#usize, «end» := 5#usize } points factors s; ok (ControlFlow.cont (({ start := Usize.wrapping_add s 1#usize, «end» := 3#usize } : core.ops.range.Range Usize), f1))) = _
      simp only [hf1, bind_tc_eq, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih (Usize.wrapping_add s 1#usize) f1 (by omega)

private theorem weights_double_total (x : aspis_core.field.QM31) :
    ∃ y, weights.double x = ok y := by
  unfold weights.double
  obtain ⟨q, hq⟩ := qm31_mul_total x x
  obtain ⟨q1, hq1⟩ := qm31_add_total q q
  obtain ⟨q2, hq2⟩ := qm31_sub_total q1 aspis_core.field.QM31.ONE
  simp only [hq, hq1, hq2, bind_ok]; exact ⟨q2, rfl⟩

private theorem weights_new_loop1_inner_total (platform : I1.PlatformWord64)
    (k : Usize) (hk : k.val < 2) :
    ∀ (m : Nat) (s : Usize)
      (factors : Array (Array (Array aspis_core.field.QM31 4#usize) 5#usize) 5#usize)
      (x : aspis_core.field.QM31),
      s.val + m = 5 →
      ∃ out, weights.Weights.new_loop1_loop0 { start := s, «end» := 5#usize } factors k x = ok out := by
  intro m
  induction m with
  | zero =>
    intro s factors x hs
    have h5v : (5#usize).val = 5 := rfl
    unfold weights.Weights.new_loop1_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_done_stage8 s 5#usize (by rw [h5v]; omega)
    have hbody : weights.Weights.new_loop1_loop0.body k { start := s, «end» := 5#usize } factors x =
        ok (.done factors) := by
      unfold weights.Weights.new_loop1_loop0.body; simp only [hnext, bind_ok]; rfl
    rw [hbody]; simp only [bind_ok]; exact ⟨factors, rfl⟩
  | succ m ih =>
    intro s factors x hs
    have h5v : (5#usize).val = 5 := rfl
    have h3v : (3#usize).val = 3 := rfl
    unfold weights.Weights.new_loop1_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_stage8 platform s 5#usize (by rw [h5v]; omega)
    obtain ⟨y, hy⟩ := weights_double_total x
    obtain ⟨q, hq⟩ := qm31_mul_total x y
    have hiv : (Usize.wrapping_add 3#usize k).val = 3 + k.val := by
      simpa [h3v] using PlatformWord.usize_wrapping_add_val 3#usize k (by rw [h3v]; omega)
    obtain ⟨⟨a, back⟩, him⟩ := array_index_mut_ok_x8 factors (Usize.wrapping_add 3#usize k) (by rw [h5v, hiv]; omega)
    obtain ⟨a1, ha1⟩ := array_update_ok_x8 a s (Array.make 4#usize [aspis_core.field.QM31.ONE, x, y, q])
      (by rw [h5v]; omega)
    obtain ⟨x1, hx1⟩ := weights_double_total y
    have hs1v : (Usize.wrapping_add s 1#usize).val = s.val + 1 :=
      usize_wrapping_add_one_x8 platform s (by omega)
    have hbody : weights.Weights.new_loop1_loop0.body k { start := s, «end» := 5#usize } factors x =
        ok (.cont ({ start := Usize.wrapping_add s 1#usize, «end» := 5#usize }, back a1, x1)) := by
      unfold weights.Weights.new_loop1_loop0.body
      simp only [hnext, lift, bind_ok]
      show (do
        let y ← weights.double x
        let q ← aspis_core.field.QM31.mul x y
        let (a, index_mut_back) ← Array.index_mut_usize factors (Usize.wrapping_add 3#usize k)
        let a1 ← Array.update a s (Array.make 4#usize [aspis_core.field.QM31.ONE, x, y, q])
        let x1 ← weights.double y
        ok (ControlFlow.cont (({ start := Usize.wrapping_add s 1#usize, «end» := 5#usize } : core.ops.range.Range Usize), index_mut_back a1, x1))) = _
      simp only [hy, hq, him, bind_tc_eq, bind_ok]
      show (do let a1 ← Array.update a s (Array.make 4#usize [aspis_core.field.QM31.ONE, x, y, q]); let x1 ← weights.double y; ok (ControlFlow.cont (({ start := Usize.wrapping_add s 1#usize, «end» := 5#usize } : core.ops.range.Range Usize), back a1, x1))) = _
      simp only [ha1, hx1, bind_tc_eq, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih (Usize.wrapping_add s 1#usize) (back a1) x1 (by omega)

private theorem weights_new_loop1_total (platform : I1.PlatformWord64)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize) :
    ∀ (m : Nat) (s : Usize)
      (factors : Array (Array (Array aspis_core.field.QM31 4#usize) 5#usize) 5#usize),
      s.val + m = 2 →
      ∃ out, weights.Weights.new_loop1 { start := s, «end» := 2#usize } z factors = ok out := by
  intro m
  induction m with
  | zero =>
    intro s factors hs
    have h2v : (2#usize).val = 2 := rfl
    unfold weights.Weights.new_loop1
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_done_stage8 s 2#usize (by rw [h2v]; omega)
    have hbody : weights.Weights.new_loop1.body z { start := s, «end» := 2#usize } factors =
        ok (.done factors) := by
      unfold weights.Weights.new_loop1.body; simp only [hnext, bind_ok]; rfl
    rw [hbody]; simp only [bind_ok]; exact ⟨factors, rfl⟩
  | succ m ih =>
    intro s factors hs
    have h2v : (2#usize).val = 2 := rfl
    have h3v : (3#usize).val = 3 := rfl
    have h5v : (5#usize).val = 5 := rfl
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    unfold weights.Weights.new_loop1
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_stage8 platform s 2#usize (by rw [h2v]; omega)
    obtain ⟨scp, hscp⟩ := array_index_ok_x8 z s (by rw [h2v]; omega)
    obtain ⟨q, hq⟩ := qm31_mul_total scp.x scp.y
    have hiv : (Usize.wrapping_add 3#usize s).val = 3 + s.val := by
      simpa [h3v] using PlatformWord.usize_wrapping_add_val 3#usize s (by rw [h3v]; omega)
    obtain ⟨⟨a, back⟩, him⟩ := array_index_mut_ok_x8 factors (Usize.wrapping_add 3#usize s) (by rw [h5v, hiv]; omega)
    obtain ⟨a1, ha1⟩ := array_update_ok_x8 a 0#usize
      (Array.make 4#usize [aspis_core.field.QM31.ONE, scp.y, scp.x, q]) (by rw [h0v, h5v]; omega)
    obtain ⟨x0, hx0⟩ := weights_double_total scp.x
    obtain ⟨f1, hf1⟩ := weights_new_loop1_inner_total platform s (by omega) 4 1#usize (back a1) x0 (by omega)
    have hs1v : (Usize.wrapping_add s 1#usize).val = s.val + 1 :=
      usize_wrapping_add_one_x8 platform s (by omega)
    have hbody : weights.Weights.new_loop1.body z { start := s, «end» := 2#usize } factors =
        ok (.cont ({ start := Usize.wrapping_add s 1#usize, «end» := 2#usize }, f1)) := by
      unfold weights.Weights.new_loop1.body
      simp only [hnext, lift, bind_ok]
      show (do
        let scp ← Array.index_usize z s
        let q ← aspis_core.field.QM31.mul scp.x scp.y
        let (a, index_mut_back) ← Array.index_mut_usize factors (Usize.wrapping_add 3#usize s)
        let a1 ← Array.update a 0#usize (Array.make 4#usize [aspis_core.field.QM31.ONE, scp.y, scp.x, q])
        let x ← weights.double scp.x
        let f1 ← weights.Weights.new_loop1_loop0 { start := 1#usize, «end» := 5#usize } (index_mut_back a1) s x
        ok (ControlFlow.cont (({ start := Usize.wrapping_add s 1#usize, «end» := 2#usize } : core.ops.range.Range Usize), f1))) = _
      simp only [hscp, hq, him, bind_tc_eq, bind_ok]
      show (do let a1 ← Array.update a 0#usize (Array.make 4#usize [aspis_core.field.QM31.ONE, scp.y, scp.x, q]); let x ← weights.double scp.x; let f1 ← weights.Weights.new_loop1_loop0 { start := 1#usize, «end» := 5#usize } (back a1) s x; ok (ControlFlow.cont (({ start := Usize.wrapping_add s 1#usize, «end» := 2#usize } : core.ops.range.Range Usize), f1))) = _
      simp only [ha1, hx0, hf1, bind_tc_eq, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih (Usize.wrapping_add s 1#usize) f1 (by omega)

/-- Exit #7 (`hw`): `weights.Weights.new .S2 alpha z` always returns `ok (.Ok w)` with `w.variant = .S2`. -/
theorem weights_new_s2_total (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize) :
    ∃ w, weights.Weights.new .S2 alpha z = ok (.Ok w) ∧ w.variant = .S2 := by
  have h10v : (10#usize).val = 10 := rfl
  have h8v : (8#usize).val = 8 := rfl
  have h9v : (9#usize).val = 9 := rfl
  have h0v : (0#usize).val = 0 := rfl
  unfold weights.Weights.new weights.Weights.box_from_parts
  obtain ⟨pts, hpts⟩ := statement_points_total platform alpha
  obtain ⟨q, hq⟩ := array_index_ok_x8 alpha 8#usize (by rw [h8v, h10v]; omega)
  obtain ⟨q1, hq1⟩ := array_index_ok_x8 alpha 9#usize (by rw [h9v, h10v]; omega)
  obtain ⟨f1, hf1⟩ := weights_new_loop0_total platform pts 3 0#usize
    (Array.repeat 5#usize (Array.repeat 5#usize (Array.repeat 4#usize aspis_core.field.QM31.ZERO))) (by omega)
  obtain ⟨f2, hf2⟩ := weights_new_loop1_total platform z 2 0#usize f1 (by omega)
  simp only [hpts, hq, hq1, hf1, hf2, bind_ok]
  exact ⟨{ variant := .S2, factors := f2, points := pts, extra := Array.make 2#usize [q, q1] }, rfl, rfl⟩

/-! ## 3. `weights.Weights.raw`, Exit #8 (`hinactive`), and Exit #10 (`hval1`) -/

private theorem qm31_pow_loop_total :
    ∀ (fuel : Nat) (exp : U64) (base acc : aspis_core.field.QM31),
      exp.val ≤ fuel →
      ∃ out, aspis_core.field.QM31.pow_loop exp base acc = ok out := by
  intro fuel
  induction fuel with
  | zero =>
    intro exp base acc hexp
    unfold aspis_core.field.QM31.pow_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (exp > 0#u64) := by intro hc; change 0 < exp.val at hc; omega
    have hbody : aspis_core.field.QM31.pow_loop.body exp base acc = ok (.done acc) := by
      unfold aspis_core.field.QM31.pow_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨acc, rfl⟩
  | succ fuel ih =>
    intro exp base acc hexp
    unfold aspis_core.field.QM31.pow_loop
    rw [loop.eq_def]; dsimp only
    by_cases hgt : exp > 0#u64
    · have hexp_pos : 0 < exp.val := hgt
      obtain ⟨acc1, hacc1⟩ : ∃ acc1,
          (if exp &&& 1#u64 = 1#u64 then aspis_core.field.QM31.mul acc base else ok acc) = ok acc1 := by
        split_ifs
        · exact qm31_mul_total acc base
        · exact ⟨acc, rfl⟩
      obtain ⟨base1, hbase1⟩ := qm31_square_total base
      have hshr : (U64.wrapping_shr exp 1#u32).val = exp.val / 2 := by
        change (exp.bv >>> (1 % 64)).toNat = exp.bv.toNat / 2
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hbody : aspis_core.field.QM31.pow_loop.body exp base acc =
          ok (.cont (U64.wrapping_shr exp 1#u32, base1, acc1)) := by
        unfold aspis_core.field.QM31.pow_loop.body
        simp only [hgt, ↓reduceIte, hacc1, hbase1, lift, bind_ok]
      rw [hbody]; simp only [bind_ok]
      exact ih (U64.wrapping_shr exp 1#u32) base1 acc1 (by omega)
    · have hbody : aspis_core.field.QM31.pow_loop.body exp base acc = ok (.done acc) := by
        unfold aspis_core.field.QM31.pow_loop.body; simp only [hgt, ↓reduceIte]
      rw [hbody]; simp only [bind_ok]; exact ⟨acc, rfl⟩

private theorem raw_factor_product_loop_total (platform : I1.PlatformWord64)
    (factors : Array (Array aspis_core.field.QM31 4#usize) 5#usize) (j : Usize) :
    ∀ (k : Nat) (v : aspis_core.field.QM31) (d : Usize) (shift : U32),
      d.val + k = 5 →
      ∃ out, weights.raw_factor_product_loop factors j v d shift = ok out := by
  intro k
  induction k with
  | zero =>
    intro v d shift hd
    have h5v : (5#usize).val = 5 := rfl
    unfold weights.raw_factor_product_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (d < 5#usize) := by intro hc; change d.val < (5#usize).val at hc; omega
    have hbody : weights.raw_factor_product_loop.body factors j v d shift = ok (.done v) := by
      unfold weights.raw_factor_product_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨v, rfl⟩
  | succ k ih =>
    intro v d shift hd
    have h5v : (5#usize).val = 5 := rfl
    have h4v : (4#usize).val = 4 := rfl
    have h3v : (3#usize).val = 3 := rfl
    unfold weights.raw_factor_product_loop
    rw [loop.eq_def]; dsimp only
    have hlt : d < 5#usize := by change d.val < (5#usize).val; omega
    let i := Usize.wrapping_shr j shift
    let i1 := i &&& 3#usize
    have hi1lt : i1.val < (4#usize).val := by
      have hand : (i &&& 3#usize).val = i.val &&& (3#usize).val := BitVec.toNat_and i.bv (3#usize).bv
      have := Nat.and_le_right (n := i.val) (m := 3)
      rw [h4v]; change (i &&& 3#usize).val < 4; rw [hand, h3v]; omega
    obtain ⟨a, ha⟩ := array_index_ok_x8 factors d (by rw [h5v]; omega)
    obtain ⟨q, hq⟩ := array_index_ok_x8 a i1 hi1lt
    obtain ⟨v1, hv1⟩ := qm31_mul_total v q
    have hd1v : (Usize.wrapping_add d 1#usize).val = d.val + 1 :=
      usize_wrapping_add_one_x8 platform d (by omega)
    have hbody : weights.raw_factor_product_loop.body factors j v d shift =
        ok (.cont (v1, Usize.wrapping_add d 1#usize, U32.wrapping_add shift 2#u32)) := by
      unfold weights.raw_factor_product_loop.body
      dsimp only [i1, i] at hq
      simp only [hlt, ↓reduceIte, ha, hq, hv1, lift, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih v1 (Usize.wrapping_add d 1#usize) (U32.wrapping_add shift 2#u32) (by omega)

private theorem opening_inactive_row_total (_platform : I1.PlatformWord64)
    (r : Usize) (hr : r.val < 1024) :
    ∃ b : Bool, aspis_core.r0.opening.inactive r = ok (.Ok b) := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have h16 : (16#usize).val = 16 := rfl
  have h64 : (64#usize).val = 64 := rfl
  have hnotge : ¬ (r ≥ 1024#usize) := by intro hc; change (1024#usize).val ≤ r.val at hc; omega
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := r) (y := 16#usize) (by omega)
  obtain ⟨m, hm, hmv⟩ := wp_ok_of_spec_x8 (UScalar.rem_spec (x := r) (y := 16#usize) (by omega))
  obtain ⟨i1, hi1⟩ := array_index_ok_x8 aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS q (by rw [h64, hqv, h16]; omega)
  obtain ⟨i3, hi3⟩ := array_index_ok_x8 aspis_core.r0.opening.ROW_BIT m (by rw [h16, hmv, h16]; omega)
  unfold aspis_core.r0.opening.inactive
  simp only [hnotge, ↓reduceIte, hq, hi1, hm, hi3, lift, bind_ok]
  exact ⟨_, rfl⟩

theorem weights_raw_s2_total (platform : I1.PlatformWord64)
    (w : weights.Weights) (hw : w.variant = .S2)
    (kind j : Usize) (hk : kind.val < 7) :
    ∃ q, weights.Weights.raw w kind j = ok q := by
  have h0v : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h3v : (3#usize).val = 3 := rfl
  have h4v : (4#usize).val = 4 := rfl
  have h5v : (5#usize).val = 5 := rfl
  have h28v : (28#usize).val = 28 := rfl
  have h56v : (56#usize).val = 56 := rfl
  unfold weights.Weights.raw
  have hkcases : kind.val = 0 ∨ kind.val = 4 ∨ (kind.val = 1 ∨ kind.val = 2 ∨ kind.val = 3 ∨ kind.val = 5 ∨ kind.val = 6) := by omega
  rcases hkcases with hk0 | hk4 | hkrest
  · simp only [hk0]
    rw [hw]
    obtain ⟨r, hr, hr1024⟩ := variant_s2_row_total platform j
    obtain ⟨b, hb⟩ := opening_inactive_row_total platform r hr1024
    simp only [hr, hb, core.result.Result.unwrap, bind_ok]
    split_ifs <;> exact ⟨_, rfl⟩
  · simp only [hk4]
    by_cases hj56 : j < 56#usize
    · have hjlt : j.val < 56 := by change j.val < (56#usize).val at hj56; omega
      obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := j) (y := 28#usize) (by omega)
      obtain ⟨m, hm, hmv⟩ := wp_ok_of_spec_x8 (UScalar.rem_spec (x := j) (y := 28#usize) (by omega))
      obtain ⟨ex, hex⟩ := array_index_ok_x8 w.extra q (by rw [h2v, hqv, h28v]; omega)
      obtain ⟨res, hres⟩ : ∃ res, aspis_core.field.QM31.pow ex (UScalar.cast .U64 m) = ok res := by
        unfold aspis_core.field.QM31.pow
        exact qm31_pow_loop_total (UScalar.cast .U64 m).val (UScalar.cast .U64 m) ex
          aspis_core.field.QM31.ONE (le_refl _)
      simp only [hj56, ↓reduceIte, hq, hex, hm, hres, lift, bind_ok]
      exact ⟨res, rfl⟩
    · simp only [hj56, ↓reduceIte]; exact ⟨_, rfl⟩
  · have hne0 : kind.val ≠ 0 := by omega
    have hne4 : kind.val ≠ 4 := by omega
    have hheq : transport.Variant.Insts.CoreCmpPartialEqVariant.eq w.variant .D = ok false := by
      rw [hw]; simp [transport.Variant.Insts.CoreCmpPartialEqVariant.eq, transport.Variant.read_discriminant]
    have hfactor : ∀ (kidx : Usize), kidx.val < 5 →
        ∃ q, (do let a ← Array.index_usize w.factors kidx; weights.raw_factor_product a j) = ok q := by
      intro kidx hkidx
      obtain ⟨a, ha⟩ := array_index_ok_x8 w.factors kidx (by rw [h5v]; exact hkidx)
      obtain ⟨res, hres⟩ : ∃ res, weights.raw_factor_product a j = ok res := by
        unfold weights.raw_factor_product
        exact raw_factor_product_loop_total platform a j 5 aspis_core.field.QM31.ONE 0#usize 0#u32 (by omega)
      simp only [ha, hres, bind_tc_eq, bind_ok]; exact ⟨res, rfl⟩
    have hsub1 : kind.val < 4 → (Usize.wrapping_sub kind 1#usize).val < 5 := by
      intro hlt4
      rw [PlatformWord.usize_wrapping_sub_val kind 1#usize (by rw [h1v]; omega), h1v]
      omega
    have hsub2 : ¬ (kind.val < 4) → (Usize.wrapping_sub kind 2#usize).val < 5 := by
      intro hge4
      rw [PlatformWord.usize_wrapping_sub_val kind 2#usize (by rw [h2v]; omega), h2v]
      omega
    have hbranch : ∃ q, (do
        let k ← if kind < 4#usize then ok (Usize.wrapping_sub kind 1#usize)
                else ok (Usize.wrapping_sub kind 2#usize)
        let a ← Array.index_usize w.factors k
        weights.raw_factor_product a j) = ok q := by
      by_cases hlt4 : kind < 4#usize
      · simp only [hlt4, ↓reduceIte, bind_tc_eq, bind_ok]
        exact hfactor _ (hsub1 (by change kind.val < (4#usize).val at hlt4; omega))
      · simp only [hlt4, ↓reduceIte, bind_tc_eq, bind_ok]
        exact hfactor _ (hsub2 (by change ¬ kind.val < (4#usize).val at hlt4; omega))
    split
    · omega
    · omega
    · by_cases h1 : 1#usize ≤ kind
      · simp only [h1, ↓reduceIte]
        by_cases h3 : kind ≤ 3#usize
        · simp only [h3, ↓reduceIte, hheq, Bool.false_eq_true, bind_ok]
          exact hbranch
        · simp only [h3, ↓reduceIte]
          exact hbranch
      · simp only [h1, ↓reduceIte]
        exact hbranch

private theorem opening_inactive_loop_total (platform : I1.PlatformWord64)
    (q : Slice aspis_core.field.wide_exact.WideExact) (hq : q.val.length = 1024)
    (w : weights.Weights) (hw : w.variant = .S2) :
    ∀ (k : Nat) (acc : aspis_core.field.wide_exact.WideExact) (row : Usize),
      row.val + k = 1024 →
      ∃ out, prover.opening_inactive_loop q w acc row = ok out := by
  intro k
  induction k with
  | zero =>
    intro acc row hrow
    have h1024 : (1024#usize).val = 1024 := rfl
    unfold prover.opening_inactive_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (row < 1024#usize) := by intro hc; change row.val < (1024#usize).val at hc; omega
    have hbody : prover.opening_inactive_loop.body q w acc row = ok (.done acc) := by
      unfold prover.opening_inactive_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨acc, rfl⟩
  | succ k ih =>
    intro acc row hrow
    have h1024 : (1024#usize).val = 1024 := rfl
    have h0v : (0#usize).val = 0 := rfl
    unfold prover.opening_inactive_loop
    rw [loop.eq_def]; dsimp only
    have hlt : row < 1024#usize := by change row.val < (1024#usize).val; omega
    obtain ⟨we, hwe⟩ := slice_index_ok_x8 q row (by omega)
    obtain ⟨q1, hq1⟩ := weights_raw_s2_total platform w hw 0#usize row (by omega)
    obtain ⟨we1, hwe1⟩ := wide_exact_mul_qm31_total we q1
    obtain ⟨acc1, hacc1⟩ := wide_exact_add_total acc we1
    have hrow1 : (Usize.wrapping_add row 1#usize).val = row.val + 1 :=
      usize_wrapping_add_one_x8 platform row (by omega)
    have hbody : prover.opening_inactive_loop.body q w acc row =
        ok (.cont (acc1, Usize.wrapping_add row 1#usize)) := by
      unfold prover.opening_inactive_loop.body
      simp only [hlt, ↓reduceIte, hwe, hq1, hwe1, hacc1, lift, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih acc1 (Usize.wrapping_add row 1#usize) (by omega)

/-- Exit #8 (`hinactive`): `prover.opening_inactive q w` returns `ok inactive`. -/
theorem opening_inactive_total (platform : I1.PlatformWord64)
    (q : Slice aspis_core.field.wide_exact.WideExact) (hq : q.val.length = 1024)
    (w : weights.Weights) (hw : w.variant = .S2) :
    ∃ inactive, prover.opening_inactive q w = ok inactive := by
  unfold prover.opening_inactive
  have h0v : (0#usize).val = 0 := rfl
  exact opening_inactive_loop_total platform q hq w hw 1024
    aspis_core.field.wide_exact.WideExact.ZERO 0#usize (by omega)

#print axioms heap_filled_total
#print axioms weights_new_s2_total
#print axioms weights_raw_s2_total
#print axioms opening_inactive_total

end PTOP.R2L.X8
end
