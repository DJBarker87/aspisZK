import R2LGuardsRows
import R2LBridge4AggOps

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

theorem wide_mul_qm31_refines (x : aspis_core.field.wide_exact.WideExact)
    (q : aspis_core.field.QM31) (hx : CanonWideExact x) (hq : CanonQM31 q) :
    ∃ z, aspis_core.field.wide_exact.WideExact.mul_qm31 x q = ok z ∧
      CanonWideExact z ∧ absWide z = absWide x * PTOP.GuardModel.embed (absQ q) := by
  obtain ⟨r0, hr0, cr0, er0⟩ := qm31_mul_refines x.c0 q hx.1 hq
  obtain ⟨r1, hr1, cr1, er1⟩ := qm31_mul_refines x.c1 q hx.2 hq
  refine ⟨{ c0 := r0, c1 := r1 }, ?_, ⟨cr0, cr1⟩, ?_⟩
  · unfold aspis_core.field.wide_exact.WideExact.mul_qm31
      aspis_core.field.wide_exact.canonical_qm31
      aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
    simp only [m31_rem_P_of_canon q.c0.a hq.1.1, m31_rem_P_of_canon q.c0.b hq.1.2,
      m31_rem_P_of_canon q.c1.a hq.2.1, m31_rem_P_of_canon q.c1.b hq.2.2, bind_ok,
      hr0, hr1]
  · apply QuadraticAlgebra.ext
    · change absQ r0 = (absWide x * PTOP.GuardModel.embed (absQ q)).re
      rw [show absQ r0 = absQ x.c0 * absQ q from er0]
      simp [absWide, PTOP.GuardModel.embed]
    · change absQ r1 = (absWide x * PTOP.GuardModel.embed (absQ q)).im
      rw [show absQ r1 = absQ x.c1 * absQ q from er1]
      simp [absWide, PTOP.GuardModel.embed]

private theorem powers_loop_7_abs (platform : I1.PlatformWord64)
    (x : aspis_core.field.wide_exact.WideExact) (hx : CanonWideExact x) :
    ∀ (fuel : Nat) (out : Array aspis_core.field.wide_exact.WideExact 7#usize)
      (p : aspis_core.field.wide_exact.WideExact) (i : Usize),
      i.val + fuel = 7 →
      CanonWideExact p → absWide p = absWide x ^ i.val →
      (∀ k : Fin 7, k.val < i.val → CanonWideExact out[k.val]! ∧ absWide out[k.val]! = absWide x ^ k.val) →
      ∃ a : Array aspis_core.field.wide_exact.WideExact 7#usize,
        weights.powers_loop x out p i = ok a ∧
        (∀ k : Fin 7, CanonWideExact a[k.val]!) ∧
        (∀ k : Fin 7, absWide a[k.val]! = absWide x ^ k.val) := by
  intro fuel
  induction fuel with
  | zero =>
    intro out p i hfuel _ _ hprev
    have hi7 : ¬ (i < 7#usize) := by change ¬ (i.val < 7); omega
    refine ⟨out, ?_, fun k => (hprev k (by omega)).1, fun k => (hprev k (by omega)).2⟩
    unfold weights.powers_loop
    rw [loop.eq_1]
    unfold weights.powers_loop.body
    simp [hi7]
  | succ fuel ih =>
    intro out p i hfuel hp ep hprev
    have hilt7 : i < 7#usize := by change i.val < 7; omega
    have hi1_val : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      indexed_usize_progress platform 7 (by decide) i hilt7
    have hidx_mut : Array.index_mut_usize out i =
        ok (out[i.val]!, fun v => out.set i v) := by
      unfold Array.index_mut_usize Array.index_usize
      have hlen : out.val.length = 7 := out.property
      have hlt : i.val < out.val.length := by omega
      simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt,
        getElem!_pos out.val i.val hlt]
    have hset_prev : ∀ k : Fin 7, k.val < i.val + 1 →
        CanonWideExact (out.set i p)[k.val]! ∧ absWide (out.set i p)[k.val]! = absWide x ^ k.val := by
      intro k hk
      have hread : (out.set i p)[k.val]! = if k.val = i.val then p else out[k.val]! := by
        have hlen1 : (out.set i p).val.length = 7 := (out.set i p).property
        have hlen0 : out.val.length = 7 := out.property
        simp only [Array.getElem!_Nat_eq]
        rw [getElem!_pos (out.set i p).val k.val (by omega)]
        by_cases hki : k.val = i.val
        · rw [if_pos hki]
          simp [Array.set, hki, hlen0, show i.val < 7 by omega]
        · rw [if_neg hki, getElem!_pos out.val k.val (by omega)]
          simp [Array.set, hki]
      rw [hread]
      by_cases hki : k.val = i.val
      · rw [if_pos hki, hki]; exact ⟨hp, ep⟩
      · rw [if_neg hki]; exact hprev k (by omega)
    by_cases hlast : Usize.wrapping_add i 1#usize = 7#usize
    · have hi6 : i.val = 6 := by
        have := congrArg UScalar.val hlast
        change (Usize.wrapping_add i 1#usize).val = 7 at this
        omega
      have hbody : weights.powers_loop.body x out p i = ok (.done (out.set i p)) := by
        unfold weights.powers_loop.body
        rw [if_pos hilt7, hidx_mut, bind_ok]
        simp [lift, hlast]
      refine ⟨out.set i p, ?_, fun k => (hset_prev k (by omega)).1, fun k => (hset_prev k (by omega)).2⟩
      unfold weights.powers_loop
      rw [loop.eq_1]
      dsimp only
      rw [hbody, bind_ok]
    · obtain ⟨p1, hp1, cp1, ep1⟩ := wide_mul_refines p x hp hx
      have ep1' : absWide p1 = absWide x ^ (Usize.wrapping_add i 1#usize).val := by
        rw [hi1_val, ep1, ep, pow_succ]
      obtain ⟨a, ha, ca, ea⟩ := ih (out.set i p) p1 (Usize.wrapping_add i 1#usize)
        (by omega) cp1 ep1' (fun k hk => hset_prev k (by omega))
      have hbody : weights.powers_loop.body x out p i =
          ok (.cont (out.set i p, p1, Usize.wrapping_add i 1#usize)) := by
        unfold weights.powers_loop.body
        rw [if_pos hilt7, hidx_mut, bind_ok]
        simp [lift, hlast, hp1]
      refine ⟨a, ?_, ca, ea⟩
      unfold weights.powers_loop at ha ⊢
      rw [loop.eq_1]
      dsimp only
      rw [hbody, bind_ok]
      exact ha

theorem weights_powers_7_abs (platform : I1.PlatformWord64)
    (x : aspis_core.field.wide_exact.WideExact) (hx : CanonWideExact x) :
    ∃ a : Array aspis_core.field.wide_exact.WideExact 7#usize,
      weights.powers 7#usize x = ok a ∧
      (∀ k : Fin 7, CanonWideExact a[k.val]!) ∧
      (∀ k : Fin 7, absWide a[k.val]! = absWide x ^ k.val) := by
  unfold weights.powers
  exact powers_loop_7_abs platform x hx 7
    (Array.repeat 7#usize aspis_core.field.wide_exact.WideExact.ZERO)
    aspis_core.field.wide_exact.WideExact.ONE 0#usize rfl wide_one_canon
    (by simp [absWide_one]) (fun k hk => by change k.val < 0 at hk; omega)

theorem heap_filled_1024_spec (tryReserve : StdVecTryReserveExactContents)
    (v : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (h : aspis_core.r0.heap.filled
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy 1024#usize
      aspis_core.field.wide_exact.WideExact.ZERO = ok (.Ok v)) :
    v.val = List.replicate 1024 aspis_core.field.wide_exact.WideExact.ZERO := by
  unfold aspis_core.r0.heap.filled at h
  obtain ⟨⟨r, out⟩, hres, h⟩ := I1.bind_returns _ _ _ h
  have hout_val : out.val = [] := by
    have := tryReserve _ _ _ _ _ _ hres
    simpa [alloc.vec.Vec.new] using this
  cases r with
  | Err e =>
    unfold core.result.Result.map_err core.result.Result.Insts.CoreOpsTry.branch at h
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame,
      aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once] at h
  | Ok u =>
    obtain ⟨r1, hr1, h⟩ := I1.bind_returns _ _ _ h
    have hr1_eq : r1 = core.result.Result.Ok u := by
      unfold core.result.Result.map_err at hr1
      dsimp only at hr1
      exact (Result.ok_injective hr1).symm
    subst hr1_eq
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok] at h
    obtain ⟨out1, hresize, h⟩ := I1.bind_returns _ _ _ h
    have hv : out1 = v := core.result.Result.Ok.inj (Result.ok_injective h)
    subst hv
    have hspec := alloc.vec.Vec.resize_spec
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy.cloneInst out
      1024#usize aspis_core.field.wide_exact.WideExact.ZERO rfl
    rw [hresize] at hspec
    simp only [WP.spec_ok, hout_val] at hspec
    have hnil : ∀ (n : Nat) (a : aspis_core.field.wide_exact.WideExact),
        ([] : List _).resize n a = List.replicate n a := by
      intro n a; cases n <;> simp [List.resize]
    rw [hspec, hnil]
    rfl

private theorem materialize_at_loop_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch)
    (w : weights.Weights)
    (kp : Array aspis_core.field.wide_exact.WideExact 7#usize)
    (hkp_c : ∀ k : Fin 7, CanonWideExact kp[k.val]!)
    (hkp_e : ∀ k : Fin 7, absWide kp[k.val]! = c.kappa ^ k.val)
    (j : Fin 1024)
    (hraw : ∀ kind : Fin 7,
      ∃ q, weights.Weights.raw w
          (Usize.ofNatCore kind.val (by have := kind.isLt; scalar_tac))
          (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok q ∧
        CanonQM31 q ∧ absQ q = PTOP.GuardModel.weightAtFixed c kind (c.order j)) :
    ∀ (fuel : Nat) (v : aspis_core.field.wide_exact.WideExact) (kind : Usize),
      kind.val + fuel = 7 →
      CanonWideExact v →
      ∃ out, weights.Weights.materialize_at_loop w kp
          (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) v kind = ok out ∧
        CanonWideExact out ∧
        absWide out = absWide v +
          ∑ k : Fin 7, if kind.val ≤ k.val then
            c.kappa ^ k.val * PTOP.GuardModel.embed (PTOP.GuardModel.weightAtFixed c k (c.order j))
          else 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro v kind hfuel hv
    have hnotlt : ¬ (kind < 7#usize) := by change ¬ (kind.val < 7); omega
    refine ⟨v, ?_, hv, ?_⟩
    · unfold weights.Weights.materialize_at_loop
      rw [loop.eq_1]
      unfold weights.Weights.materialize_at_loop.body
      simp [hnotlt]
    · have hsum : (∑ k : Fin 7, if kind.val ≤ k.val then
          c.kappa ^ k.val * PTOP.GuardModel.embed (PTOP.GuardModel.weightAtFixed c k (c.order j))
        else 0) = 0 := Finset.sum_eq_zero (fun k _ => by rw [if_neg (by omega)])
      rw [hsum, add_zero]
  | succ fuel ih =>
    intro v kind hfuel hv
    have hklt7 : kind < 7#usize := by change kind.val < 7; omega
    let kf : Fin 7 := ⟨kind.val, by omega⟩
    have hkeq : Usize.ofNatCore kf.val (by have := kf.isLt; scalar_tac) = kind :=
      UScalar.eq_of_val_eq (Usize.ofNatCore_val_eq _)
    obtain ⟨q, hq, cq, eq⟩ := hraw kf
    rw [hkeq] at hq
    have hidx : Array.index_usize kp kind = ok kp[kind.val]! := by
      unfold Array.index_usize
      have hlen : kp.val.length = 7 := kp.property
      have hlt : kind.val < kp.val.length := by omega
      simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt,
        getElem!_pos kp.val kind.val hlt]
    obtain ⟨we1, hwe1, cwe1, ewe1⟩ := wide_mul_qm31_refines kp[kind.val]! q (hkp_c kf) cq
    obtain ⟨v1, hv1, cv1, ev1⟩ := wide_add_refines v we1 hv cwe1
    have hk1_val : (Usize.wrapping_add kind 1#usize).val = kind.val + 1 :=
      indexed_usize_progress platform 7 (by decide) kind hklt7
    obtain ⟨out, hout, cout, eout⟩ := ih v1 (Usize.wrapping_add kind 1#usize) (by omega) cv1
    refine ⟨out, ?_, cout, ?_⟩
    · unfold weights.Weights.materialize_at_loop at hout ⊢
      rw [loop.eq_1]
      dsimp only
      unfold weights.Weights.materialize_at_loop.body
      rw [if_pos hklt7, hidx, bind_ok, hq, bind_ok, hwe1, bind_ok, hv1, bind_ok]
      dsimp only [lift]
      rw [bind_ok, bind_ok]
      exact hout
    · rw [eout, ev1, ewe1, hkp_e kf, eq, add_assoc]
      congr 1
      have hsplit : ∀ k : Fin 7,
          (if kind.val ≤ k.val then
            c.kappa ^ k.val * PTOP.GuardModel.embed (PTOP.GuardModel.weightAtFixed c k (c.order j))
          else 0) =
          (if k = kf then
            c.kappa ^ kf.val * PTOP.GuardModel.embed (PTOP.GuardModel.weightAtFixed c kf (c.order j))
          else 0) +
          (if (Usize.wrapping_add kind 1#usize).val ≤ k.val then
            c.kappa ^ k.val * PTOP.GuardModel.embed (PTOP.GuardModel.weightAtFixed c k (c.order j))
          else 0) := by
        intro k
        by_cases hke : k = kf
        · subst hke
          simp [kf, hk1_val]
        · have hne : k.val ≠ kind.val := fun h => hke (Fin.ext h)
          by_cases hle : kind.val ≤ k.val
          · have hle1 : (Usize.wrapping_add kind 1#usize).val ≤ k.val := by omega
            rw [if_pos hle, if_neg hke, if_pos hle1, zero_add]
          · have hle1 : ¬ ((Usize.wrapping_add kind 1#usize).val ≤ k.val) := by omega
            rw [if_neg hle, if_neg hke, if_neg hle1, zero_add]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ kf]
      simp [kf]

private theorem materialize_loop_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch)
    (w : weights.Weights)
    (kp : Array aspis_core.field.wide_exact.WideExact 7#usize)
    (hkp_c : ∀ k : Fin 7, CanonWideExact kp[k.val]!)
    (hkp_e : ∀ k : Fin 7, absWide kp[k.val]! = c.kappa ^ k.val)
    (hraw : ∀ (j : Fin 1024) (kind : Fin 7),
      ∃ q, weights.Weights.raw w
          (Usize.ofNatCore kind.val (by have := kind.isLt; scalar_tac))
          (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok q ∧
        CanonQM31 q ∧ absQ q = PTOP.GuardModel.weightAtFixed c kind (c.order j)) :
    ∀ (fuel : Nat) (acc : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (j : Usize),
      j.val + fuel = 1024 →
      acc.val.length = 1024 →
      (∀ k : Fin 1024, k.val < j.val →
        CanonWideExact acc.val[k.val]! ∧ absWide acc.val[k.val]! = PTOP.GuardModel.publicWeightFixed c k) →
      (∀ k : Fin 1024, j.val ≤ k.val → acc.val[k.val]! = aspis_core.field.wide_exact.WideExact.ZERO) →
      ∃ out : alloc.vec.Vec aspis_core.field.wide_exact.WideExact,
        weights.Weights.materialize_loop w kp acc j = ok out ∧
        out.val.length = 1024 ∧
        (∀ k : Fin 1024, CanonWideExact out.val[k.val]!) ∧
        (∀ k : Fin 1024, absWide out.val[k.val]! = PTOP.GuardModel.publicWeightFixed c k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc j hfuel hlen hprev _
    have hj_len : alloc.vec.Vec.len acc = 1024#usize := UScalar.eq_of_val_eq (by
      simpa [alloc.vec.Vec.len] using hlen)
    have hnotlt : ¬ (j < alloc.vec.Vec.len acc) := by
      rw [hj_len]; change ¬ (j.val < 1024); omega
    refine ⟨acc, ?_, hlen, fun k => (hprev k (by omega)).1, fun k => (hprev k (by omega)).2⟩
    unfold weights.Weights.materialize_loop
    rw [loop.eq_1]
    unfold weights.Weights.materialize_loop.body
    simp [hnotlt]
  | succ fuel ih =>
    intro acc j hfuel hlen hprev hzero
    have hj_len : alloc.vec.Vec.len acc = 1024#usize := UScalar.eq_of_val_eq (by
      simpa [alloc.vec.Vec.len] using hlen)
    have hjlt : j < alloc.vec.Vec.len acc := by
      rw [hj_len]; change j.val < 1024; omega
    let jf : Fin 1024 := ⟨j.val, by omega⟩
    have hjeq : Usize.ofNatCore jf.val (by have := jf.isLt; scalar_tac) = j :=
      UScalar.eq_of_val_eq (Usize.ofNatCore_val_eq _)
    have hlt_acc : j.val < acc.val.length := by omega
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        aspis_core.field.wide_exact.WideExact) acc j = ok acc.val[j.val]! := by
      rw [alloc.vec.Vec.index_slice_index]
      unfold alloc.vec.Vec.index_usize
      simp [List.getElem?_eq_getElem hlt_acc, getElem!_pos acc.val j.val hlt_acc]
    have hacc_j : acc.val[j.val]! = aspis_core.field.wide_exact.WideExact.ZERO :=
      hzero jf (Nat.le_refl _)
    obtain ⟨we1, hwe1, cwe1, ewe1⟩ := materialize_at_loop_abs platform c w kp hkp_c hkp_e jf (hraw jf)
      7 aspis_core.field.wide_exact.WideExact.ZERO 0#usize rfl wide_zero_canon
    rw [hjeq] at hwe1
    have ewe1' : absWide we1 = PTOP.GuardModel.publicWeightFixed c jf := by
      rw [ewe1, absWide_zero, zero_add]
      unfold PTOP.GuardModel.publicWeightFixed
      apply Finset.sum_congr rfl
      intro k _
      simp
    have hidx_mut : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        aspis_core.field.wide_exact.WideExact) acc j =
        ok (acc.val[j.val]!, fun v => acc.set j v) := by
      rw [alloc.vec.Vec.index_mut_slice_index]
      unfold alloc.vec.Vec.index_mut_usize alloc.vec.Vec.index_usize
      simp [List.getElem?_eq_getElem hlt_acc, getElem!_pos acc.val j.val hlt_acc]
    let acc1 := acc.set j we1
    have hacc1_val : acc1.val = acc.val.set j.val we1 := by
      simp [acc1, alloc.vec.Vec.set, Slice.set, Slice.setAtNat, Slice.from_val]
    have hacc1_len : acc1.val.length = 1024 := by rw [hacc1_val, List.length_set, hlen]
    have hacc1_get : ∀ k : Fin 1024,
        acc1.val[k.val]! = if j.val = k.val then we1 else acc.val[k.val]! := by
      intro k
      rw [hacc1_val, getElem!_pos (acc.val.set j.val we1) k.val (by rw [List.length_set, hlen]; exact k.isLt),
        List.getElem_set]
      by_cases hjk : j.val = k.val
      · simp [hjk]
      · simp [hjk, getElem!_pos acc.val k.val (by omega)]
    have hj1_val : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      indexed_usize_progress platform 1024 (by decide) j (by change j.val < 1024; omega)
    have hprev1 : ∀ k : Fin 1024, k.val < (Usize.wrapping_add j 1#usize).val →
        CanonWideExact acc1.val[k.val]! ∧
        absWide acc1.val[k.val]! = PTOP.GuardModel.publicWeightFixed c k := by
      intro k hk
      rw [hacc1_get k]
      by_cases hjk : j.val = k.val
      · simp only [hjk, ↓reduceIte]
        have hkfin : k = jf := Fin.ext hjk.symm
        rw [hkfin]
        exact ⟨cwe1, ewe1'⟩
      · simp only [hjk, ↓reduceIte]
        exact hprev k (by omega)
    have hzero1 : ∀ k : Fin 1024, (Usize.wrapping_add j 1#usize).val ≤ k.val →
        acc1.val[k.val]! = aspis_core.field.wide_exact.WideExact.ZERO := by
      intro k hk
      rw [hacc1_get k]
      have hne : j.val ≠ k.val := by omega
      simp only [hne, ↓reduceIte]
      exact hzero k (by omega)
    obtain ⟨out, hout, hlen_out, cout, eout⟩ :=
      ih acc1 (Usize.wrapping_add j 1#usize) (by omega) hacc1_len hprev1 hzero1
    refine ⟨out, ?_, hlen_out, cout, eout⟩
    have hbody : weights.Weights.materialize_loop.body w kp acc j =
        ok (.cont (acc1, Usize.wrapping_add j 1#usize)) := by
      unfold weights.Weights.materialize_loop.body
      rw [if_pos hjlt, hidx, bind_ok, hacc_j]
      dsimp only [weights.Weights.materialize_at]
      rw [hwe1, bind_ok, hidx_mut, bind_ok]
      simp [lift, acc1]
    unfold weights.Weights.materialize_loop at hout ⊢
    rw [loop.eq_1]
    dsimp only
    rw [hbody, bind_ok]
    exact hout

/-- Discharges `pubw_len`, `pubw_canon`, and `pubw_eq` in `AggregateInputsMatch`
from `weights.Weights.materialize w kappa = ok (.Ok val1)`. -/
theorem materialize_public_weights_spec {Ch : Type} (R : GuardLibraryRows)
    (c : PTOP.GuardModel.Public Ch)
    (w : weights.Weights)
    (kappa : aspis_core.field.wide_exact.WideExact)
    (hkappa_c : CanonWideExact kappa) (hkappa_e : absWide kappa = c.kappa)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (hmat : weights.Weights.materialize w kappa = ok (.Ok val1))
    (hraw : ∀ (j : Fin 1024) (kind : Fin 7),
      ∃ q, weights.Weights.raw w
          (Usize.ofNatCore kind.val (by have := kind.isLt; scalar_tac))
          (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok q ∧
        CanonQM31 q ∧ absQ q = PTOP.GuardModel.weightAtFixed c kind (c.order j)) :
    (alloc.vec.Vec.deref val1).val.length = 1024 ∧
    (∀ j : Fin 1024, CanonWideExact (alloc.vec.Vec.deref val1).val[j.val]!) ∧
    (∀ j : Fin 1024, absWide (alloc.vec.Vec.deref val1).val[j.val]! =
      PTOP.GuardModel.publicWeightFixed c j) := by
  obtain ⟨kp, hkp, ckp, ekp⟩ := weights_powers_7_abs R.toPlatform kappa hkappa_c
  have ekp' : ∀ k : Fin 7, absWide kp[k.val]! = c.kappa ^ k.val := by
    intro k; rw [ekp k, hkappa_e]
  unfold weights.Weights.materialize at hmat
  rw [hkp, bind_ok] at hmat
  obtain ⟨r, hr, hmat⟩ := I1.bind_returns _ _ _ hmat
  cases r with
  | Err e => simp at hmat
  | Ok v =>
    have hv_val := heap_filled_1024_spec R.toTryReserveContents v hr
    have hv_len : v.val.length = 1024 := by rw [hv_val]; exact List.length_replicate
    have hv_zero : ∀ k : Fin 1024, 0 ≤ k.val →
        v.val[k.val]! = aspis_core.field.wide_exact.WideExact.ZERO := by
      intro k _
      rw [hv_val, getElem!_pos (List.replicate 1024 aspis_core.field.wide_exact.WideExact.ZERO) k.val
        (by rw [List.length_replicate]; exact k.isLt), List.getElem_replicate]
    obtain ⟨out, hout, hlen_out, cout, eout⟩ :=
      materialize_loop_abs R.toPlatform c w kp ckp ekp' hraw 1024 v 0#usize rfl hv_len
        (fun k hk => by change k.val < 0 at hk; omega) hv_zero
    simp only [hout, bind_ok] at hmat
    have hout_eq : out = val1 := core.result.Result.Ok.inj (Result.ok_injective hmat)
    subst hout_eq
    simpa [alloc.vec.Vec.deref] using And.intro hlen_out (And.intro cout eout)

#print axioms wide_mul_qm31_refines
#print axioms weights_powers_7_abs
#print axioms heap_filled_1024_spec
#print axioms materialize_public_weights_spec

end PTOP.R2L.C
end
