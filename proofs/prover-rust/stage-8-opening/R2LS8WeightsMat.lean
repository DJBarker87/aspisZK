import R2LS8WeightsRaw
import R2LS8Round

/-!
# Stage 8 `weights.Weights.materialize` Exact Value Spec (`R2LS8WeightsMat`)

Proves:
1. `heap_filled_val_spec`: `aspis_core.r0.heap.filled` returns a `Vec` whose list is `List.replicate n.val value`.
2. `weights_materialize_spec`: `weights.Weights.materialize w kappa = ok (.Ok val1)` with
   `val1.val.length = 1024` and every entry `val1.val[j]!` canonical with
   `absWide val1.val[j]! = ∑ kind : Fin 7, (absWide kappa) ^ kind.val * algebraMap QM31 WideE (rawVals kind j)`.
-/

noncomputable section
namespace PTOP.R2L.S8

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PTOP.R2L PTOP.R2L.C PTOP.R2L.X8 PTOP.QuickPin3
open FieldInstance54

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

theorem heap_filled_val_spec {T : Type}
    (copyInst : core.marker.Copy T)
    (hclone : ∀ x : T, copyInst.cloneInst.clone x = ok x)
    (n : Usize) (value : T)
    (htry : ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global (alloc.vec.Vec.new T) n =
      ok (.Ok (), out) ∧ out.val = []) :
    ∃ v : alloc.vec.Vec T,
      aspis_core.r0.heap.filled copyInst n value = ok (.Ok v) ∧
      v.val = List.replicate n.val value := by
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
  · rw [hveq, hout_nil]
    simp [List.resize]

private theorem materialize_at_loop_spec (platform : I1.PlatformWord64)
    (w : weights.Weights)
    (kp : Array aspis_core.field.wide_exact.WideExact 7#usize)
    (kappaE : FieldInstance54.WideE)
    (hkp_c : ∀ k : Fin 7, CanonWide kp.val[k.val]!)
    (hkp_e : ∀ k : Fin 7, absWide kp.val[k.val]! = kappaE ^ k.val)
    (j : Fin 1024)
    (rawVals : Fin 7 → FieldInstance54.QM31)
    (hraw : ∀ k : Fin 7, ∃ out,
      weights.Weights.raw w
        (Usize.ofNatCore k.val (by have := k.isLt; scalar_tac))
        (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok out ∧
      CanonQM31 out ∧ absQ out = rawVals k) :
    let ju : Usize := Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)
    ∀ (rem : Nat) (v : aspis_core.field.wide_exact.WideExact) (kind : Usize),
      kind.val + rem = 7 →
      CanonWide v →
      absWide v = (∑ k : Fin 7, if k.val < kind.val then
        kappaE ^ k.val * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (rawVals k) else 0) →
      ∃ out, weights.Weights.materialize_at_loop w kp ju v kind = ok out ∧
        CanonWide out ∧
        absWide out = ∑ k : Fin 7,
          kappaE ^ k.val * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (rawVals k) := by
  intro ju rem
  induction rem with
  | zero =>
    intro v kind hkr cv ev
    have h7 : (7#usize).val = 7 := rfl
    have hnot : ¬ (kind < 7#usize) := by intro h; change kind.val < (7#usize).val at h; omega
    have hbody : weights.Weights.materialize_at_loop.body w kp ju v kind = ok (.done v) := by
      unfold weights.Weights.materialize_at_loop.body; simp only [hnot, ↓reduceIte]
    unfold weights.Weights.materialize_at_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    refine ⟨v, rfl, cv, ?_⟩
    rw [ev]; apply Finset.sum_congr rfl; intro k _; simp [show k.val < kind.val by omega]
  | succ rem ih =>
    intro v kind hkr cv ev
    have h7 : (7#usize).val = 7 := rfl
    have hk_lt : kind.val < 7 := by omega
    have hlt : kind < 7#usize := by change kind.val < (7#usize).val; omega
    let kFin : Fin 7 := ⟨kind.val, hk_lt⟩
    have hwe : Array.index_usize kp kind = ok kp.val[kFin.val]! := by
      have hl : kind.val < kp.val.length := by rw [kp.property, h7]; exact hk_lt
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Array.index_usize_spec kp kind (by simpa [Array.length] using hl))
      rw [hx, hval, ← getElem!_pos kp.val kind.val hl]
    have hku_eq : Usize.ofNatCore kFin.val (by have := kFin.isLt; scalar_tac) = kind :=
      UScalar.eq_of_val_eq (by simp [kFin])
    obtain ⟨q, hq, cq, eq⟩ := hraw kFin
    rw [hku_eq] at hq
    change weights.Weights.raw w kind ju = ok q at hq
    obtain ⟨we1, hwe1, cwe1, ewe1⟩ := wide_mul_qm31_spec kp.val[kFin.val]! q (hkp_c kFin) cq
    obtain ⟨v1, hv1, cv1, ev1⟩ := wide_add_spec v we1 cv cwe1
    have hk1 : (Usize.wrapping_add kind 1#usize).val = kind.val + 1 :=
      usize_wrapping_add_one_x8 platform kind (by omega)
    have hbody : weights.Weights.materialize_at_loop.body w kp ju v kind =
        ok (.cont (v1, Usize.wrapping_add kind 1#usize)) := by
      unfold weights.Weights.materialize_at_loop.body
      simp only [hlt, ↓reduceIte, hwe, hq, hwe1, hv1, lift, bind_tc_eq, bind_ok]
    unfold weights.Weights.materialize_at_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    apply ih v1 (Usize.wrapping_add kind 1#usize) (by omega) cv1
    rw [ev1, ev, ewe1, hkp_e kFin, eq, hk1]
    have hsplit : ∀ k : Fin 7,
        (if k.val < kind.val + 1 then
          kappaE ^ k.val * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (rawVals k) else 0) =
        (if k.val < kind.val then
          kappaE ^ k.val * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (rawVals k) else 0) +
        (if k = kFin then
          kappaE ^ k.val * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (rawVals k) else 0) := by
      intro k
      by_cases h1 : k.val < kind.val
      · have hne : k ≠ kFin := fun h => by have hv := congrArg Fin.val h; dsimp [kFin] at hv; omega
        simp [h1, show k.val < kind.val + 1 by omega, hne]
      · by_cases h2 : k = kFin
        · subst h2; simp [kFin]
        · have h3 : ¬ (k.val < kind.val + 1) := by intro hlt'; exact h2 (Fin.ext (show k.val = kind.val by omega))
          simp [h1, h2, h3]
    rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, kFin]

private theorem materialize_loop_spec (platform : I1.PlatformWord64)
    (w : weights.Weights)
    (kp : Array aspis_core.field.wide_exact.WideExact 7#usize)
    (kappaE : FieldInstance54.WideE)
    (hkp_c : ∀ k : Fin 7, CanonWide kp.val[k.val]!)
    (hkp_e : ∀ k : Fin 7, absWide kp.val[k.val]! = kappaE ^ k.val)
    (rawVals : Fin 7 → Fin 1024 → FieldInstance54.QM31)
    (hraw : ∀ (k : Fin 7) (j : Fin 1024), ∃ out,
      weights.Weights.raw w
        (Usize.ofNatCore k.val (by have := k.isLt; scalar_tac))
        (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok out ∧
      CanonQM31 out ∧ absQ out = rawVals k j) :
    ∀ (rem : Nat) (vec : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (j : Usize),
      j.val + rem = 1024 →
      vec.val.length = 1024 →
      (∀ idx : Fin 1024, idx.val < j.val →
        CanonWide vec.val[idx.val]! ∧
        absWide vec.val[idx.val]! = ∑ k : Fin 7,
          kappaE ^ k.val * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (rawVals k idx)) →
      (∀ idx : Fin 1024, j.val ≤ idx.val → vec.val[idx.val]! = aspis_core.field.wide_exact.WideExact.ZERO) →
      ∃ out, weights.Weights.materialize_loop w kp vec j = ok out ∧
        out.val.length = 1024 ∧
        (∀ idx : Fin 1024,
          CanonWide out.val[idx.val]! ∧
          absWide out.val[idx.val]! = ∑ k : Fin 7,
            kappaE ^ k.val * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (rawVals k idx)) := by
  intro rem
  induction rem with
  | zero =>
    intro vec j hjr hlen hdone _
    have hnot : ¬ (j < alloc.vec.Vec.len vec) := by
      intro h; change j.val < vec.val.length at h; omega
    have hbody : weights.Weights.materialize_loop.body w kp vec j = ok (.done vec) := by
      unfold weights.Weights.materialize_loop.body; simp only [hnot, ↓reduceIte]
    unfold weights.Weights.materialize_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    exact ⟨vec, rfl, hlen, fun idx => hdone idx (by omega)⟩
  | succ rem ih =>
    intro vec j hjr hlen hdone hrem
    have h0v : (0#usize).val = 0 := rfl
    have hj_lt : j.val < 1024 := by omega
    have hlt : j < alloc.vec.Vec.len vec := by change j.val < vec.val.length; omega
    let jFin : Fin 1024 := ⟨j.val, hj_lt⟩
    have hju_eq : Usize.ofNatCore jFin.val (by have := jFin.isLt; scalar_tac) = j :=
      UScalar.eq_of_val_eq (by simp [jFin])
    have hjlt' : j.val < vec.slice.val.length := by change j.val < vec.val.length; omega
    have hwe : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.wide_exact.WideExact) vec j =
        ok vec.val[j.val]! := by
      rw [getElem!_pos vec.val j.val (by omega)]
      simp [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index, Slice.index_usize, List.getElem?_eq_getElem hjlt']
      rfl
    have hwe_zero : vec.val[j.val]! = aspis_core.field.wide_exact.WideExact.ZERO :=
      hrem jFin (by simp [jFin])
    obtain ⟨we1, hwe1, cwe1, ewe1⟩ :=
      materialize_at_loop_spec platform w kp kappaE hkp_c hkp_e jFin (fun k => rawVals k jFin)
        (fun k => hraw k jFin) 7 aspis_core.field.wide_exact.WideExact.ZERO 0#usize
        (by omega) canonWide_zero (by rw [absWide_zero, h0v]; simp)
    rw [hju_eq] at hwe1
    let back : aspis_core.field.wide_exact.WideExact → alloc.vec.Vec aspis_core.field.wide_exact.WideExact :=
      fun o' => { slice := vec.slice.set j o' }
    have hmut : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice aspis_core.field.wide_exact.WideExact) vec j =
        ok (vec.slice.val[j.val]'hjlt', back) := by
      simp [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index_mut, Slice.index_mut_usize, Slice.index_usize,
        List.getElem?_eq_getElem hjlt', Functor.map, back]
    have hmut_val : ∀ x, (back x).val = vec.val.set j.val x := by
      intro x; change (vec.slice.set j x).val = vec.slice.val.set j.val x; simp [Slice.set, Slice.setAtNat]
    have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_wrapping_add_one_x8 platform j (by omega)
    have hbody : weights.Weights.materialize_loop.body w kp vec j =
        ok (.cont (back we1, Usize.wrapping_add j 1#usize)) := by
      unfold weights.Weights.materialize_loop.body weights.Weights.materialize_at
      simp only [hlt, ↓reduceIte, hwe, hwe_zero, hwe1, hmut, lift, bind_tc_eq, bind_ok]
      rfl
    unfold weights.Weights.materialize_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    have hback_val : (back we1).val = vec.val.set j.val we1 := hmut_val we1
    have hback_len : (back we1).val.length = 1024 := by rw [hback_val, List.length_set, hlen]
    apply ih (back we1) (Usize.wrapping_add j 1#usize) (by omega) hback_len
    · intro idx hidx
      rw [hj1] at hidx
      by_cases heq : idx.val = j.val
      · have hget : (back we1).val[idx.val]! = we1 := by
          rw [hback_val, heq, getElem!_pos _ _ (by rw [List.length_set, hlen]; exact hj_lt),
              List.getElem_set_self (by rw [List.length_set, hlen]; exact hj_lt)]
        rw [hget]
        have hidx_eq : idx = jFin := Fin.ext heq
        rw [hidx_eq]
        exact ⟨cwe1, ewe1⟩
      · have hget : (back we1).val[idx.val]! = vec.val[idx.val]! := by
          rw [hback_val, getElem!_pos _ _ (by rw [List.length_set, hlen]; exact idx.isLt),
              List.getElem_set_ne (by omega), ← getElem!_pos vec.val idx.val (by omega)]
        rw [hget]
        exact hdone idx (by omega)
    · intro idx hidx
      rw [hj1] at hidx
      have hget : (back we1).val[idx.val]! = vec.val[idx.val]! := by
        rw [hback_val, getElem!_pos _ _ (by rw [List.length_set, hlen]; exact idx.isLt),
            List.getElem_set_ne (by omega), ← getElem!_pos vec.val idx.val (by omega)]
      rw [hget]
      exact hrem idx (by omega)

theorem weights_materialize_spec (platform : I1.PlatformWord64)
    (w : weights.Weights)
    (kappa : aspis_core.field.wide_exact.WideExact) (hk_c : CanonWide kappa)
    (rawVals : Fin 7 → Fin 1024 → FieldInstance54.QM31)
    (hraw : ∀ (k : Fin 7) (j : Fin 1024), ∃ out,
      weights.Weights.raw w
        (Usize.ofNatCore k.val (by have := k.isLt; scalar_tac))
        (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok out ∧
      CanonQM31 out ∧ absQ out = rawVals k j)
    (htry : ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) 1024#usize =
      ok (.Ok (), out) ∧ out.val = []) :
    ∃ val1, weights.Weights.materialize w kappa = ok (.Ok val1) ∧
      val1.val.length = 1024 ∧
      (∀ j : Fin 1024,
        CanonWide val1.val[j.val]! ∧
        absWide val1.val[j.val]! = ∑ k : Fin 7,
          (absWide kappa) ^ k.val * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (rawVals k j)) := by
  have h7 : (7#usize).val = 7 := rfl
  have h1024 : (1024#usize).val = 1024 := rfl
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨kp, hkp, hkp_spec⟩ := weights_powers_spec platform (N := 7#usize) (by omega) kappa hk_c
  obtain ⟨v, hv, hv_rep⟩ := heap_filled_val_spec
    aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy
    (fun _ => rfl) 1024#usize aspis_core.field.wide_exact.WideExact.ZERO htry
  obtain ⟨val1, hval1, hval1_len, hval1_spec⟩ :=
    materialize_loop_spec platform w kp (absWide kappa)
      (fun k => (hkp_spec k.val (by omega)).1)
      (fun k => (hkp_spec k.val (by omega)).2)
      rawVals hraw 1024 v 0#usize (by omega)
      (by rw [hv_rep, List.length_replicate, h1024])
      (fun _ h => by omega)
      (fun idx _ => by
        rw [hv_rep, getElem!_pos _ idx.val (by rw [List.length_replicate, h1024]; exact idx.isLt),
            List.getElem_replicate])
  refine ⟨val1, ?_, hval1_len, hval1_spec⟩
  unfold weights.Weights.materialize
  simp only [hkp, hv, hval1, bind_ok]

#print axioms weights_materialize_spec

end PTOP.R2L.S8
end
