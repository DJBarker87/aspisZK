import R2LGuards2Rows
import R2LGuardsPublicWeights

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

private theorem materialize_at_loop_abs2 {Ch : Type} (platform : I1.PlatformWord64)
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

private theorem materialize_loop_abs2 {Ch : Type} (platform : I1.PlatformWord64)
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
    obtain ⟨we1, hwe1, cwe1, ewe1⟩ := materialize_at_loop_abs2 platform c w kp hkp_c hkp_e jf (hraw jf)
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
from `weights.Weights.materialize w kappa = ok (.Ok val1)` under `GuardLibraryRows2`
(using only `PlatformWord64` and `StdVecTryReserveExactContents`). -/
theorem materialize_public_weights_spec2 {Ch : Type} (R : GuardLibraryRows2)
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
      materialize_loop_abs2 R.toPlatform c w kp ckp ekp' hraw 1024 v 0#usize rfl hv_len
        (fun k hk => by change k.val < 0 at hk; omega) hv_zero
    simp only [hout, bind_ok] at hmat
    have hout_eq : out = val1 := core.result.Result.Ok.inj (Result.ok_injective hmat)
    subst hout_eq
    simpa [alloc.vec.Vec.deref] using And.intro hlen_out (And.intro cout eout)

#print axioms materialize_public_weights_spec2

end PTOP.R2L.C
end
