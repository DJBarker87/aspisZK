import Pin3FoldProveFull
import I3NativeMLE

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Redo
open Aeneas Aeneas.Std Result ProverAspis Pin3Fold

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

private lemma array_index_ok' {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) :
    ∃ x, Array.index_usize a i = ok x ∧ x = a.val[i.val]! := by
  have hlen : i.val < a.length := by rw [Array.length, a.property]; exact hi
  refine ⟨a.val[i.val]!, ?_, rfl⟩
  exact I2.array_index_known12 a i a.val[i.val]! hlen (Array.getElem!_Nat_eq a i.val)

private lemma array_update_ok' {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (hi : i.val < n.val) :
    ∃ a', Array.update a i v = ok a' ∧
      ∀ j < n.val, a'.val[j]! = if j = i.val then v else a.val[j]! := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  have hupd : ∃ a', Array.update a i v = ok a' ∧ a'.val = a.val.set i.val v := by
    simp [Array.update, List.getElem?_eq_getElem hlen]
  obtain ⟨a', ha', hval⟩ := hupd
  refine ⟨a', ha', ?_⟩
  intro j hj
  rw [hval]
  have hj' : j < a.val.length := by rw [a.property]; exact hj
  by_cases hji : j = i.val
  · subst hji
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hlen]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji),
      List.getElem?_eq_getElem hj', hji]

private lemma eqWeight_eq_tensorWeight
    (pt : Array aspis_core.field.QM31 10#usize) (r : Nat) :
    eqWeight 10 (fun c => Pin3Fold.absQM31 pt.val[c]!) r = I3.tensorWeight pt r := by
  unfold eqWeight eqBit I3.tensorWeight
  apply Finset.prod_congr rfl
  intro i hi
  have hi10 : i < 10 := Finset.mem_range.mp hi
  have hlen : i < pt.val.length := by have hl : pt.val.length = 10 := pt.property; omega
  simp only [show 10 - 1 - i = 9 - i from rfl, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem hlen, Option.getD_some]
  rfl

private lemma mle_eq_dense_sum
    (col : Slice aspis_core.field.QM31) (hlen : col.val.length = 1024)
    (pt : Array aspis_core.field.QM31 10#usize) :
    mle 10 (fun row => Pin3Fold.absQM31 col.val[row]!) (fun c => Pin3Fold.absQM31 pt.val[c]!) =
      ∑ r ∈ Finset.range 1024, PVQM31.absQM31 col.val[r]! * I3.tensorWeight pt r := by
  unfold mle
  rw [show (2 : Nat) ^ 10 = 1024 by decide]
  apply Finset.sum_congr rfl
  intro r hr
  have hr1024 : r < 1024 := Finset.mem_range.mp hr
  have hrl : r < col.val.length := by omega
  rw [eqWeight_eq_tensorWeight, mul_comm]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hrl, Option.getD_some]
  rfl

private lemma mle_congr_point (f : Nat → Pin3Fold.QM31Exact) (z1 z2 : Nat → Pin3Fold.QM31Exact)
    (hz : ∀ c < 10, z1 c = z2 c) :
    mle 10 f z1 = mle 10 f z2 := by
  unfold mle eqWeight
  apply Finset.sum_congr rfl
  intro r _
  refine congrArg (· * f r) ?_
  apply Finset.prod_congr rfl
  intro c hc
  rw [hz c (Finset.mem_range.mp hc)]

private theorem lane_claims_loop_spec
    (platform : I1.PlatformWord64)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : Pin3Fold.ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, Pin3Fold.CanonQM31 x)
    (pt : Array aspis_core.field.QM31 10#usize)
    (cpt : ∀ c < 10, Pin3Fold.CanonQM31 pt.val[c]!) :
    ∀ (rem : Nat) (out : Array aspis_core.field.QM31 29#usize) (lane : Usize),
      lane.val + rem = 29 →
      (∀ l < lane.val, Pin3Fold.CanonQM31 out.val[l]!) →
      (∀ l < lane.val, Pin3Fold.absQM31 out.val[l]! =
        mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l]!).val[row]!)
          (fun c => Pin3Fold.absQM31 pt.val[c]!)) →
      ∃ res, host_semantic.lane_claims_loop columns pt out lane = ok (.Ok res) ∧
        (∀ l < 29, Pin3Fold.CanonQM31 res.val[l]!) ∧
        (∀ l < 29, Pin3Fold.absQM31 res.val[l]! =
          mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l]!).val[row]!)
            (fun c => Pin3Fold.absQM31 pt.val[c]!)) := by
  intro rem
  induction rem with
  | zero =>
    intro out lane hrem cout eout
    unfold host_semantic.lane_claims_loop
    refine ⟨out, ?_, fun l hl => cout l (by omega), fun l hl => eout l (by omega)⟩
    apply loop_done_step
    unfold host_semantic.lane_claims_loop.body
    have hnl : ¬ (lane < 29#usize) := by change ¬ (lane.val < 29); omega
    simp only [hnl, ↓reduceIte]
  | succ m ih =>
    intro out lane hrem cout eout
    have h29 : (29#usize).val = 29 := rfl
    have hlt : lane < 29#usize := by change lane.val < 29; omega
    have hlane29 : lane.val < 29 := by omega
    obtain ⟨v, hv, hveq⟩ := array_index_ok' columns lane (by rw [h29]; exact hlane29)
    have hlen_v : v.val.length = 1024 := by rw [hveq]; exact hcols lane.val hlane29
    have hs_len : Slice.len (alloc.vec.Vec.deref v) = 1024#usize := by
      apply UScalar.eq_of_val_eq
      change (alloc.vec.Vec.deref v).val.length = 1024
      simpa [alloc.vec.Vec.deref] using hlen_v
    have hcv : ∀ i, i < (alloc.vec.Vec.deref v).length →
        PVQM31.CanonQM31 (alloc.vec.Vec.deref v).val[i]! := by
      intro i hi
      have hil : i < v.val.length := by simpa [alloc.vec.Vec.deref, Slice.length] using hi
      have hmem : v.val[i] ∈ (columns.val[lane.val]!).val := by
        rw [← hveq]; exact List.getElem_mem hil
      have hc := ccols lane.val hlane29 _ hmem
      have hget : (alloc.vec.Vec.deref v).val[i]! = v.val[i] := by
        simp [alloc.vec.Vec.deref, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hil]
      rw [hget]; exact hc
    have hcp : ∀ i, i < 10 → PVQM31.CanonQM31 pt.val[i]! := by
      intro i hi
      have hli : i < pt.val.length := by have hl : pt.val.length = 10 := pt.property; omega
      have hc := cpt i hi
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hli] at hc
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hli, Option.getD_some]
      exact hc
    obtain ⟨val, hval, cval, eval⟩ := I3.multilinear_dense platform (alloc.vec.Vec.deref v) pt hs_len hcv hcp
    obtain ⟨out1, hout1, hout1eq⟩ := array_update_ok' out lane val (by rw [h29]; exact hlane29)
    have hlane1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
      usize_wrapping_add_val lane 1#usize (by change lane.val + 1 < 4294967296; omega)
    have hstep : host_semantic.lane_claims_loop.body columns pt out lane =
        ok (.cont (out1, Usize.wrapping_add lane 1#usize)) := by
      unfold host_semantic.lane_claims_loop.body
      simp only [hlt, ↓reduceIte, hv, hval, hout1, lift, bind_tc_eq, bind_ok]
    have cout1 : ∀ l < (Usize.wrapping_add lane 1#usize).val, Pin3Fold.CanonQM31 out1.val[l]! := by
      intro l hl
      rw [hout1eq l (by rw [h29]; omega)]
      split_ifs with heq
      · exact cval
      · exact cout l (by omega)
    have eout1 : ∀ l < (Usize.wrapping_add lane 1#usize).val, Pin3Fold.absQM31 out1.val[l]! =
        mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l]!).val[row]!)
          (fun c => Pin3Fold.absQM31 pt.val[c]!) := by
      intro l hl
      rw [hout1eq l (by rw [h29]; omega)]
      split_ifs with heq
      · subst heq
        have hcol_eq : (alloc.vec.Vec.deref v).val = (columns.val[lane.val]!).val := by
          simp [alloc.vec.Vec.deref, hveq]
        have heq_mle := mle_eq_dense_sum (alloc.vec.Vec.deref v) (by rw [hcol_eq]; exact hcols lane.val hlane29) pt
        rw [← hcol_eq]
        exact eval.trans heq_mle.symm
      · exact eout l (by omega)
    obtain ⟨res, hres, cres, eres⟩ := ih out1 (Usize.wrapping_add lane 1#usize) (by omega) cout1 eout1
    exact ⟨res, loop_cont_step _ _ _ _ hstep hres, cres, eres⟩

theorem lane_claims_spec
    (platform : I1.PlatformWord64)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : Pin3Fold.ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, Pin3Fold.CanonQM31 x)
    (pt : Array aspis_core.field.QM31 10#usize)
    (cpt : ∀ c < 10, Pin3Fold.CanonQM31 pt.val[c]!) :
    ∃ res, host_semantic.lane_claims columns pt = ok (.Ok res) ∧
      (∀ l < 29, Pin3Fold.CanonQM31 res.val[l]!) ∧
      (∀ l < 29, Pin3Fold.absQM31 res.val[l]! =
        mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l]!).val[row]!)
          (fun c => Pin3Fold.absQM31 pt.val[c]!)) := by
  unfold host_semantic.lane_claims
  exact lane_claims_loop_spec platform columns hcols ccols pt cpt 29 _ 0#usize
    (by decide) (fun l hl => absurd hl (Nat.not_lt_zero l)) (fun l hl => absurd hl (Nat.not_lt_zero l))

theorem point_claims_spec
    (platform : I1.PlatformWord64)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : Pin3Fold.ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, Pin3Fold.CanonQM31 x) :
    Pin3Fold.PointClaimsSpec columns := by
  refine ⟨?_⟩
  intro pt cpt
  unfold host_semantic.point_claims
  obtain ⟨pts, hpts, hpt0, cpt1, ept1, cpt2, ept2⟩ := statement_points_spec pt cpt
  obtain ⟨p0, hp0, hp0eq⟩ := array_index_ok' pts 0#usize (by decide)
  obtain ⟨p1, hp1, hp1eq⟩ := array_index_ok' pts 1#usize (by decide)
  obtain ⟨p2, hp2, hp2eq⟩ := array_index_ok' pts 2#usize (by decide)
  have hp0' : p0 = pt := by rw [hp0eq, show (0#usize).val = 0 from rfl, hpt0]
  have cpt1' : ∀ c < 10, Pin3Fold.CanonQM31 p1.val[c]! := by
    rw [hp1eq, show (1#usize).val = 1 from rfl]; exact cpt1
  have cpt2' : ∀ c < 10, Pin3Fold.CanonQM31 p2.val[c]! := by
    rw [hp2eq, show (2#usize).val = 2 from rfl]; exact cpt2
  obtain ⟨v0, hv0, cv0, ev0⟩ := lane_claims_spec platform columns hcols ccols p0 (hp0' ▸ cpt)
  obtain ⟨v1, hv1, cv1, ev1⟩ := lane_claims_spec platform columns hcols ccols p1 cpt1'
  obtain ⟨v2, hv2, cv2, ev2⟩ := lane_claims_spec platform columns hcols ccols p2 cpt2'
  refine ⟨Array.make 3#usize [v0, v1, v2], ?_, ?_, ?_⟩
  · rw [hpts, bind_ok, hp0, bind_ok, hv0, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    rw [hp1, bind_ok, hv1, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    rw [hp2, bind_ok, hv2, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
  · intro k hk l hl
    interval_cases k
    · exact cv0 l hl
    · exact cv1 l hl
    · exact cv2 l hl
  · intro k l hl
    fin_cases k
    · change Pin3Fold.absQM31 v0.val[l]! = _
      rw [ev0 l hl, hp0']
      rfl
    · change Pin3Fold.absQM31 v1.val[l]! = _
      rw [ev1 l hl]
      apply mle_congr_point
      intro c hc
      rw [hp1eq, show (1#usize).val = 1 from rfl]
      exact ept1 c hc
    · change Pin3Fold.absQM31 v2.val[l]! = _
      rw [ev2 l hl]
      apply mle_congr_point
      intro c hc
      rw [hp2eq, show (2#usize).val = 2 from rfl]
      exact ept2 c hc

#print axioms point_claims_spec
end Pin3Redo
