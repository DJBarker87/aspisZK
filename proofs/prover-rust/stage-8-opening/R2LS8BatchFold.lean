import PlatformWord
import R2LS8WideArith

/-!
# Stage 8 Arithmetic Value Specs: `opening_batch`, `opening_inactive`, `prover.fold` (`R2LS8BatchFold`)

Proves exact value-level equalities (in `FieldInstance54.WideE`) for:
1. `wide_mul_quarter_spec` & `wide_mul_qm31_spec`
2. `opening_batch_spec`: `prover.opening_batch coeffs gp` computes `∑ l : Fin 29, gp[l] * coeffs[l][j]`.
3. `opening_inactive_spec`: `prover.opening_inactive q w` computes `∑ j : Fin 1024, q[j] * w.raw(0, j)`.
4. `prover_fold_spec`: `prover.fold q alpha dual` computes `ProtocolRecords.fold` (`dual = false`)
   or `ProtocolRecords.dual` (`dual = true`) for any `m ≤ 256` (`q.len = 4 * m`).
-/

noncomputable section
namespace PTOP.R2L.S8

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PVSim PVSim.Causal
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.X8 PTOP.QuickPin3
open FieldInstance54

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

abbrev WideRow := Array aspis_core.field.wide_exact.WideExact 1024#usize

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited WideRow :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩

/-! ## 1. `WideExact.mul_m31` with `QUARTER` and `WideExact.mul_qm31` -/

theorem wide_mul_quarter_spec (a : aspis_core.field.wide_exact.WideExact) (ha : CanonWide a) :
    ∃ b, aspis_core.field.wide_exact.WideExact.mul_m31 a weights.QUARTER = ok b ∧
      CanonWide b ∧ absWide b = (4 : FieldInstance54.WideE)⁻¹ * absWide a := by
  obtain ⟨b, hb, cb, eb⟩ := wide_mul_m31_refines a weights.QUARTER ha m31_quarter_canon
  refine ⟨b, hb, cb, ?_⟩
  rw [eb, algebraMap_m31_wide_quarter, mul_comm]

theorem canonical_qm31_of_canon (q : aspis_core.field.QM31) (hq : CanonQM31 q) :
    aspis_core.field.wide_exact.canonical_qm31 q = ok q := by
  have hrem : ∀ x : U32, x.val < 2147483647 → x % aspis_core.field.P = ok x := by
    intro x hx
    have hP : aspis_core.field.P.val = 2147483647 := by
      unfold aspis_core.field.P; decide
    have hne : (aspis_core.field.P.val != 0) = true := by rw [hP]; decide
    simp only [HMod.hMod, UScalar.rem, hne, ↓reduceIte, Result.ok.injEq]
    apply UScalar.eq_of_val_eq
    show x.val % aspis_core.field.P.val = x.val
    rw [hP]
    exact Nat.mod_eq_of_lt hx
  unfold aspis_core.field.wide_exact.canonical_qm31
    aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
  simp only [hrem q.c0.a hq.1.1, hrem q.c0.b hq.1.2, hrem q.c1.a hq.2.1, hrem q.c1.b hq.2.2,
    bind_ok]

theorem wide_mul_qm31_spec (a : aspis_core.field.wide_exact.WideExact)
    (q : aspis_core.field.QM31) (ha : CanonWide a) (hq : CanonQM31 q) :
    ∃ b, aspis_core.field.wide_exact.WideExact.mul_qm31 a q = ok b ∧
      CanonWide b ∧
      absWide b = absWide a * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (absQ q) := by
  obtain ⟨r0, hr0, cr0, er0⟩ := qm31_mul_refines a.c0 q ha.1 hq
  obtain ⟨r1, hr1, cr1, er1⟩ := qm31_mul_refines a.c1 q ha.2 hq
  refine ⟨⟨r0, r1⟩, ?_, ⟨cr0, cr1⟩, ?_⟩
  · unfold aspis_core.field.wide_exact.WideExact.mul_qm31
    rw [canonical_qm31_of_canon q hq, bind_ok, hr0, bind_ok, hr1, bind_ok]
  · apply QuadraticAlgebra.ext
    · have hre : (absWide a * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (absQ q)).re =
          absQ a.c0 * absQ q := by
        simp [absWide, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
          QuadraticAlgebra.algebraMap_im]
      rw [hre]; exact er0
    · have him : (absWide a * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (absQ q)).im =
          absQ a.c1 * absQ q := by
        simp [absWide, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
          QuadraticAlgebra.algebraMap_im]
      rw [him]; exact er1

/-! ## 2. `prover.opening_batch` Exact Value Specification -/

private theorem opening_row_loop_spec (platform : I1.PlatformWord64)
    (coeffs : Slice WideRow)
    (hcoeffs : coeffs.val.length = 29)
    (gp : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (row : Usize) (hrow : row.val < 1024)
    (cVals : Fin 29 → FieldInstance54.WideE)
    (gVals : Fin 29 → FieldInstance54.WideE)
    (hc_c : ∀ l : Fin 29, CanonWide (coeffs.val[l.val]!).val[row.val]!)
    (hc_e : ∀ l : Fin 29, absWide (coeffs.val[l.val]!).val[row.val]! = cVals l)
    (hg_c : ∀ l : Fin 29, CanonWide gp.val[l.val]!)
    (hg_e : ∀ l : Fin 29, absWide gp.val[l.val]! = gVals l) :
    ∀ (k : Nat) (acc : aspis_core.field.wide_exact.WideExact) (lane : Usize),
      lane.val + k = 29 →
      CanonWide acc →
      absWide acc = (∑ l : Fin 29, if l.val < lane.val then gVals l * cVals l else 0) →
      ∃ res, prover.opening_row_loop coeffs gp row acc lane = ok res ∧
        CanonWide res ∧ absWide res = ∑ l : Fin 29, gVals l * cVals l := by
  intro k
  induction k with
  | zero =>
    intro acc lane hlk hacc_c hacc_e
    have h29v : (29#usize).val = 29 := rfl
    unfold prover.opening_row_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (lane < 29#usize) := by intro h; change lane.val < (29#usize).val at h; omega
    have hbody : prover.opening_row_loop.body coeffs gp row acc lane = ok (.done acc) := by
      unfold prover.opening_row_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, bind_ok]
    refine ⟨acc, rfl, hacc_c, ?_⟩
    rw [hacc_e]
    apply Finset.sum_congr rfl
    intro l _
    have hlt : l.val < lane.val := by omega
    simp [hlt]
  | succ k ih =>
    intro acc lane hlk hacc_c hacc_e
    have h29v : (29#usize).val = 29 := rfl
    have h1024v : (1024#usize).val = 1024 := rfl
    have hl_lt : lane.val < 29 := by omega
    have hlt : lane < 29#usize := by change lane.val < (29#usize).val; omega
    let lFin : Fin 29 := ⟨lane.val, hl_lt⟩
    have hgp_idx : Array.index_usize gp lane = ok gp.val[lane.val]! := by
      have hlen : lane.val < gp.val.length := by rw [gp.property, h29v]; exact hl_lt
      simp [Array.index_usize, List.getElem?_eq_getElem hlen, getElem!_pos gp.val lane.val hlen]
    have hc_idx1 : Slice.index_usize coeffs lane = ok coeffs.val[lane.val]! := by
      have hlen : lane.val < coeffs.val.length := by rw [hcoeffs]; exact hl_lt
      simp [Slice.index_usize, List.getElem?_eq_getElem hlen, getElem!_pos coeffs.val lane.val hlen]
    have hc_idx2 : Array.index_usize (coeffs.val[lane.val]!) row = ok (coeffs.val[lane.val]!).val[row.val]! := by
      have hlen : row.val < (coeffs.val[lane.val]!).val.length := by
        rw [(coeffs.val[lane.val]!).property, h1024v]; exact hrow
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Array.index_usize_spec (coeffs.val[lane.val]!) row (by simpa [Array.length] using hlen))
      rw [hx, hval, ← getElem!_pos (coeffs.val[lane.val]!).val row.val hlen]
    obtain ⟨prod, hprod, cprod, eprod⟩ :=
      wide_mul_spec gp.val[lane.val]! (coeffs.val[lane.val]!).val[row.val]! (hg_c lFin) (hc_c lFin)
    obtain ⟨acc1, hacc1, cacc1, eacc1⟩ := wide_add_spec acc prod hacc_c cprod
    have hl1v : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
      usize_wrapping_add_one_x8 platform lane (by omega)
    have hbody : prover.opening_row_loop.body coeffs gp row acc lane =
        ok (.cont (acc1, Usize.wrapping_add lane 1#usize)) := by
      unfold prover.opening_row_loop.body
      simp only [hlt, ↓reduceIte, hgp_idx, hc_idx1, hc_idx2, hprod, hacc1, lift, bind_tc_eq, bind_ok]
    unfold prover.opening_row_loop
    rw [loop.eq_def]; dsimp only
    rw [hbody, bind_ok]
    apply ih acc1 (Usize.wrapping_add lane 1#usize) (by omega) cacc1
    rw [eacc1, hacc_e, eprod, hg_e lFin, hc_e lFin, hl1v]
    have hsplit : ∀ l : Fin 29,
        (if l.val < lane.val + 1 then gVals l * cVals l else 0) =
        (if l.val < lane.val then gVals l * cVals l else 0) +
        (if l = lFin then gVals l * cVals l else 0) := by
      intro l
      by_cases h1 : l.val < lane.val
      · have hne : l ≠ lFin := fun h => by have hv := congrArg Fin.val h; dsimp [lFin] at hv; omega
        have h2 : l.val < lane.val + 1 := by omega
        simp [h1, h2, hne]
      · by_cases h2 : l = lFin
        · subst h2; simp [lFin]
        · have h3 : ¬ (l.val < lane.val + 1) := by
            intro hlt'; exact h2 (Fin.ext (show l.val = lane.val by omega))
          simp [h1, h2, h3]
    rw [Finset.sum_congr rfl (fun l _ => hsplit l), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem opening_batch_loop_spec (platform : I1.PlatformWord64)
    (coeffs : Slice WideRow)
    (hcoeffs : coeffs.val.length = 29)
    (gp : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (cVals : Fin 29 → Fin 1024 → FieldInstance54.WideE)
    (gVals : Fin 29 → FieldInstance54.WideE)
    (hc_c : ∀ (l : Fin 29) (j : Fin 1024), CanonWide (coeffs.val[l.val]!).val[j.val]!)
    (hc_e : ∀ (l : Fin 29) (j : Fin 1024), absWide (coeffs.val[l.val]!).val[j.val]! = cVals l j)
    (hg_c : ∀ l : Fin 29, CanonWide gp.val[l.val]!)
    (hg_e : ∀ l : Fin 29, absWide gp.val[l.val]! = gVals l) :
    ∀ (k : Nat) (q : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (row : Usize),
      row.val + k = 1024 →
      q.val.length = row.val →
      (∀ j : Fin 1024, j.val < row.val →
        CanonWide q.val[j.val]! ∧ absWide q.val[j.val]! = ∑ l : Fin 29, gVals l * cVals l j) →
      ∃ q', prover.opening_batch_loop coeffs gp q row = ok q' ∧
        q'.val.length = 1024 ∧
        (∀ j : Fin 1024,
          CanonWide q'.val[j.val]! ∧ absWide q'.val[j.val]! = ∑ l : Fin 29, gVals l * cVals l j) := by
  intro k
  induction k with
  | zero =>
    intro q row hrk hqlen hinv
    have h1024v : (1024#usize).val = 1024 := rfl
    unfold prover.opening_batch_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (row < 1024#usize) := by intro h; change row.val < (1024#usize).val at h; omega
    have hbody : prover.opening_batch_loop.body coeffs gp q row = ok (.done q) := by
      unfold prover.opening_batch_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, bind_ok]
    exact ⟨q, rfl, by omega, fun j => hinv j (by omega)⟩
  | succ k ih =>
    intro q row hrk hqlen hinv
    have h1024v : (1024#usize).val = 1024 := rfl
    have h0v : (0#usize).val = 0 := rfl
    have hr_lt : row.val < 1024 := by omega
    have hlt : row < 1024#usize := by change row.val < (1024#usize).val; omega
    let rFin : Fin 1024 := ⟨row.val, hr_lt⟩
    obtain ⟨val, hval, cval, eval_v⟩ :=
      opening_row_loop_spec platform coeffs hcoeffs gp row hr_lt
        (fun l => cVals l rFin) gVals (fun l => hc_c l rFin) (fun l => hc_e l rFin) hg_c hg_e
        29 aspis_core.field.wide_exact.WideExact.ZERO 0#usize (by omega) canonWide_zero
        (by rw [absWide_zero, h0v]; simp)
    have hrow_eq : prover.opening_row coeffs gp row = ok val := by
      unfold prover.opening_row; exact hval
    have hmax := PlatformWord.usize_max_ge
    have hpush_sp := alloc.vec.Vec.push_spec q val (by change q.val.length < Usize.max; omega)
    obtain ⟨q1, hq1, hq1_val⟩ := I2.spec_to_ok29 hpush_sp
    have hr1v : (Usize.wrapping_add row 1#usize).val = row.val + 1 :=
      usize_wrapping_add_one_x8 platform row (by omega)
    have hbody : prover.opening_batch_loop.body coeffs gp q row =
        ok (.cont (q1, Usize.wrapping_add row 1#usize)) := by
      unfold prover.opening_batch_loop.body
      simp only [hlt, ↓reduceIte, hrow_eq, hq1, lift, bind_tc_eq, bind_ok]
    unfold prover.opening_batch_loop
    rw [loop.eq_def]; dsimp only
    rw [hbody, bind_ok]
    apply ih q1 (Usize.wrapping_add row 1#usize) (by omega)
      (by rw [hq1_val, List.length_append]; simp [hqlen, hr1v])
    intro j hj
    rw [hr1v] at hj
    by_cases hje : j.val = row.val
    · have hjfin : j = rFin := Fin.ext hje
      subst hjfin
      have hget : q1.val[row.val]! = val := by
        rw [hq1_val, getElem!_pos _ _ (by simp [hqlen]), List.getElem_append_right (by omega)]
        simp [hqlen]
      rw [hget]; exact ⟨cval, eval_v⟩
    · have hjlt : j.val < row.val := by omega
      have hget : q1.val[j.val]! = q.val[j.val]! := by
        rw [hq1_val, getElem!_pos _ _ (by rw [List.length_append]; omega),
            List.getElem_append_left (by omega), ← getElem!_pos q.val j.val (by omega)]
      rw [hget]; exact hinv j hjlt

theorem opening_batch_spec (platform : I1.PlatformWord64)
    (coeffs : Slice WideRow)
    (hcoeffs : coeffs.val.length = 29)
    (gp : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (cVals : Fin 29 → Fin 1024 → FieldInstance54.WideE)
    (gVals : Fin 29 → FieldInstance54.WideE)
    (hc_c : ∀ (l : Fin 29) (j : Fin 1024), CanonWide (coeffs.val[l.val]!).val[j.val]!)
    (hc_e : ∀ (l : Fin 29) (j : Fin 1024), absWide (coeffs.val[l.val]!).val[j.val]! = cVals l j)
    (hg_c : ∀ l : Fin 29, CanonWide gp.val[l.val]!)
    (hg_e : ∀ l : Fin 29, absWide gp.val[l.val]! = gVals l) :
    ∃ q, prover.opening_batch coeffs gp = ok q ∧
      q.val.length = 1024 ∧
      (∀ j : Fin 1024,
        CanonWide q.val[j.val]! ∧ absWide q.val[j.val]! = ∑ l : Fin 29, gVals l * cVals l j) := by
  unfold prover.opening_batch
  have h0v : (0#usize).val = 0 := rfl
  exact opening_batch_loop_spec platform coeffs hcoeffs gp cVals gVals hc_c hc_e hg_c hg_e
    1024 (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact 1024#usize) 0#usize
    (by omega) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, h0v])
    (fun j hj => by omega)

/-! ## 3. `prover.opening_inactive` Exact Value Specification -/

private theorem opening_inactive_loop_spec (platform : I1.PlatformWord64)
    (q : Slice aspis_core.field.wide_exact.WideExact) (hqlen : q.val.length = 1024)
    (w : weights.Weights)
    (qVals : Fin 1024 → FieldInstance54.WideE)
    (wVals : Fin 1024 → FieldInstance54.QM31)
    (hq_c : ∀ j : Fin 1024, CanonWide q.val[j.val]!)
    (hq_e : ∀ j : Fin 1024, absWide q.val[j.val]! = qVals j)
    (hw_raw : ∀ j : Fin 1024,
      ∃ r, weights.Weights.raw w 0#usize
          (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok r ∧
        CanonQM31 r ∧ absQ r = wVals j) :
    ∀ (k : Nat) (acc : aspis_core.field.wide_exact.WideExact) (row : Usize),
      row.val + k = 1024 →
      CanonWide acc →
      absWide acc = (∑ j : Fin 1024,
        if j.val < row.val then
          qVals j * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (wVals j) else 0) →
      ∃ res, prover.opening_inactive_loop q w acc row = ok res ∧
        CanonWide res ∧
        absWide res = ∑ j : Fin 1024,
          qVals j * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (wVals j) := by
  intro k
  induction k with
  | zero =>
    intro acc row hrk hacc_c hacc_e
    have h1024v : (1024#usize).val = 1024 := rfl
    unfold prover.opening_inactive_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (row < 1024#usize) := by intro h; change row.val < (1024#usize).val at h; omega
    have hbody : prover.opening_inactive_loop.body q w acc row = ok (.done acc) := by
      unfold prover.opening_inactive_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, bind_ok]
    refine ⟨acc, rfl, hacc_c, ?_⟩
    rw [hacc_e]
    apply Finset.sum_congr rfl
    intro j _
    have hlt : j.val < row.val := by omega
    simp [hlt]
  | succ k ih =>
    intro acc row hrk hacc_c hacc_e
    have h1024v : (1024#usize).val = 1024 := rfl
    have hr_lt : row.val < 1024 := by omega
    have hlt : row < 1024#usize := by change row.val < (1024#usize).val; omega
    let rFin : Fin 1024 := ⟨row.val, hr_lt⟩
    have hq_idx : Slice.index_usize q row = ok q.val[row.val]! := by
      have hlen : row.val < q.val.length := by rw [hqlen]; exact hr_lt
      simp [Slice.index_usize, List.getElem?_eq_getElem hlen, getElem!_pos q.val row.val hlen]
    have hrow_ofNat : Usize.ofNatCore rFin.val (by have := rFin.isLt; scalar_tac) = row := by
      apply UScalar.eq_of_val_eq; rfl
    obtain ⟨rawv, hrawv, crawv, erawv⟩ := hw_raw rFin
    rw [hrow_ofNat] at hrawv
    obtain ⟨prod, hprod, cprod, eprod⟩ := wide_mul_qm31_spec q.val[row.val]! rawv (hq_c rFin) crawv
    obtain ⟨acc1, hacc1, cacc1, eacc1⟩ := wide_add_spec acc prod hacc_c cprod
    have hr1v : (Usize.wrapping_add row 1#usize).val = row.val + 1 :=
      usize_wrapping_add_one_x8 platform row (by omega)
    have hbody : prover.opening_inactive_loop.body q w acc row =
        ok (.cont (acc1, Usize.wrapping_add row 1#usize)) := by
      unfold prover.opening_inactive_loop.body
      simp only [hlt, ↓reduceIte, hq_idx, hrawv, hprod, hacc1, lift, bind_tc_eq, bind_ok]
    unfold prover.opening_inactive_loop
    rw [loop.eq_def]; dsimp only
    rw [hbody, bind_ok]
    apply ih acc1 (Usize.wrapping_add row 1#usize) (by omega) cacc1
    rw [eacc1, hacc_e, eprod, hq_e rFin, erawv, hr1v]
    have hsplit : ∀ j : Fin 1024,
        (if j.val < row.val + 1 then
          qVals j * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (wVals j) else 0) =
        (if j.val < row.val then
          qVals j * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (wVals j) else 0) +
        (if j = rFin then
          qVals j * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (wVals j) else 0) := by
      intro j
      by_cases h1 : j.val < row.val
      · have hne : j ≠ rFin := fun h => by have hv := congrArg Fin.val h; dsimp [rFin] at hv; omega
        have h2 : j.val < row.val + 1 := by omega
        simp [h1, h2, hne]
      · by_cases h2 : j = rFin
        · subst h2; simp [rFin]
        · have h3 : ¬ (j.val < row.val + 1) := by
            intro hlt'; exact h2 (Fin.ext (show j.val = row.val by omega))
          simp [h1, h2, h3]
    rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem opening_inactive_spec (platform : I1.PlatformWord64)
    (q : Slice aspis_core.field.wide_exact.WideExact) (hqlen : q.val.length = 1024)
    (w : weights.Weights)
    (qVals : Fin 1024 → FieldInstance54.WideE)
    (wVals : Fin 1024 → FieldInstance54.QM31)
    (hq_c : ∀ j : Fin 1024, CanonWide q.val[j.val]!)
    (hq_e : ∀ j : Fin 1024, absWide q.val[j.val]! = qVals j)
    (hw_raw : ∀ j : Fin 1024,
      ∃ r, weights.Weights.raw w 0#usize
          (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok r ∧
        CanonQM31 r ∧ absQ r = wVals j) :
    ∃ res, prover.opening_inactive q w = ok res ∧
      CanonWide res ∧
      absWide res = ∑ j : Fin 1024,
        qVals j * algebraMap FieldInstance54.QM31 FieldInstance54.WideE (wVals j) := by
  unfold prover.opening_inactive
  have h0v : (0#usize).val = 0 := rfl
  exact opening_inactive_loop_spec platform q hqlen w qVals wVals hq_c hq_e hw_raw
    1024 aspis_core.field.wide_exact.WideExact.ZERO 0#usize (by omega) canonWide_zero
    (by rw [absWide_zero, h0v]; simp)

/-! ## 4. `prover.fold` Exact Value Specification (Both Primal and Dual, Any `m ≤ 256`) -/

private theorem fold_group_spec (platform : I1.PlatformWord64)
    {m : Nat} (hm : m ≤ 256)
    (q : Slice aspis_core.field.wide_exact.WideExact) (hqlen : q.val.length = 4 * m)
    (qVals : Fin (4 * m) → FieldInstance54.WideE)
    (hq_c : ∀ j : Fin (4 * m), CanonWide q.val[j.val]!)
    (hq_e : ∀ j : Fin (4 * m), absWide q.val[j.val]! = qVals j)
    (alpha : aspis_core.field.wide_exact.WideExact) (ha_c : CanonWide alpha)
    (dual : Bool) (d : Fin m) (at_idx : Usize) (hat : at_idx.val = 4 * d.val) :
    ∃ out, prover.fold_group q at_idx alpha dual = ok out ∧
      CanonWide out ∧
      absWide out =
        (if dual then PTOP.ProtocolRecords.dual (absWide alpha) qVals d
         else PTOP.ProtocolRecords.fold (absWide alpha) qVals d) := by
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h3v : (3#usize).val = 3 := rfl
  have ha1 : (Usize.wrapping_add at_idx 1#usize).val = 4 * d.val + 1 := by
    rw [usize_wrapping_add_one_x8 platform at_idx (by omega), hat]
  have ha2 : (Usize.wrapping_add at_idx 2#usize).val = 4 * d.val + 2 := by
    rw [PlatformWord.usize_wrapping_add_val at_idx 2#usize (by rw [h2v, hat]; omega), h2v, hat]
  have ha3 : (Usize.wrapping_add at_idx 3#usize).val = 4 * d.val + 3 := by
    rw [PlatformWord.usize_wrapping_add_val at_idx 3#usize (by rw [h3v, hat]; omega), h3v, hat]
  let w0f : Fin (4 * m) := PTOP.ProtocolRecords.wire d 0
  let w1f : Fin (4 * m) := PTOP.ProtocolRecords.wire d 1
  let w2f : Fin (4 * m) := PTOP.ProtocolRecords.wire d 2
  let w3f : Fin (4 * m) := PTOP.ProtocolRecords.wire d 3
  have hw0v : at_idx.val = w0f.val := by
    show at_idx.val = 4 * d.val + 0; omega
  have hw1v : (Usize.wrapping_add at_idx 1#usize).val = w1f.val := ha1
  have hw2v : (Usize.wrapping_add at_idx 2#usize).val = w2f.val := ha2
  have hw3v : (Usize.wrapping_add at_idx 3#usize).val = w3f.val := ha3
  have hw0 : Slice.index_usize q at_idx = ok q.val[w0f.val]! := by
    have hl : at_idx.val < q.val.length := by omega
    obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Slice.index_usize_spec q at_idx hl)
    rw [hx, hval, ← getElem!_pos q.val at_idx.val hl, hw0v]
  have hw1 : Slice.index_usize q (Usize.wrapping_add at_idx 1#usize) = ok q.val[w1f.val]! := by
    have hl : (Usize.wrapping_add at_idx 1#usize).val < q.val.length := by omega
    obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Slice.index_usize_spec q (Usize.wrapping_add at_idx 1#usize) hl)
    rw [hx, hval, ← getElem!_pos q.val (Usize.wrapping_add at_idx 1#usize).val hl, hw1v]
  have hw2 : Slice.index_usize q (Usize.wrapping_add at_idx 2#usize) = ok q.val[w2f.val]! := by
    have hl : (Usize.wrapping_add at_idx 2#usize).val < q.val.length := by omega
    obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Slice.index_usize_spec q (Usize.wrapping_add at_idx 2#usize) hl)
    rw [hx, hval, ← getElem!_pos q.val (Usize.wrapping_add at_idx 2#usize).val hl, hw2v]
  have hw3 : Slice.index_usize q (Usize.wrapping_add at_idx 3#usize) = ok q.val[w3f.val]! := by
    have hl : (Usize.wrapping_add at_idx 3#usize).val < q.val.length := by omega
    obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Slice.index_usize_spec q (Usize.wrapping_add at_idx 3#usize) hl)
    rw [hx, hval, ← getElem!_pos q.val (Usize.wrapping_add at_idx 3#usize).val hl, hw3v]
  unfold prover.fold_group
  cases dual with
  | true =>
    obtain ⟨a4, ha4, ca4, ea4⟩ := wide_mul_spec alpha q.val[w1f.val]! ha_c (hq_c w1f)
    obtain ⟨a5, ha5, ca5, ea5⟩ := wide_add_spec q.val[w2f.val]! a4 (hq_c w2f) ca4
    obtain ⟨a6, ha6, ca6, ea6⟩ := wide_mul_spec alpha a5 ha_c ca5
    obtain ⟨a7, ha7, ca7, ea7⟩ := wide_add_spec q.val[w3f.val]! a6 (hq_c w3f) ca6
    obtain ⟨a8, ha8, ca8, ea8⟩ := wide_mul_spec alpha a7 ha_c ca7
    obtain ⟨a9, ha9, ca9, ea9⟩ := wide_add_spec q.val[w0f.val]! a8 (hq_c w0f) ca8
    obtain ⟨r, hr, cr, er⟩ := wide_mul_quarter_spec a9 ca9
    refine ⟨r, ?_, cr, ?_⟩
    · simp only [↓reduceIte, hw0, hw3, hw2, hw1, ha4, ha5, ha6, ha7, ha8, ha9, hr, lift, bind_ok]
    · simp only [↓reduceIte, PTOP.ProtocolRecords.dual, Fin.sum_univ_four, PTOP.ProtocolRecords.perm]
      rw [er, ea9, ea8, ea7, ea6, ea5, ea4, hq_e w0f, hq_e w1f, hq_e w2f, hq_e w3f]
      dsimp [w0f, w1f, w2f, w3f]
      ring
  | false =>
    obtain ⟨a4, ha4, ca4, ea4⟩ := wide_mul_spec alpha q.val[w3f.val]! ha_c (hq_c w3f)
    obtain ⟨a5, ha5, ca5, ea5⟩ := wide_add_spec q.val[w2f.val]! a4 (hq_c w2f) ca4
    obtain ⟨a6, ha6, ca6, ea6⟩ := wide_mul_spec alpha a5 ha_c ca5
    obtain ⟨a7, ha7, ca7, ea7⟩ := wide_add_spec q.val[w1f.val]! a6 (hq_c w1f) ca6
    obtain ⟨a8, ha8, ca8, ea8⟩ := wide_mul_spec alpha a7 ha_c ca7
    obtain ⟨r, hr, cr, er⟩ := wide_add_spec q.val[w0f.val]! a8 (hq_c w0f) ca8
    refine ⟨r, ?_, cr, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, hw0, hw1, hw2, hw3, ha4, ha5, ha6, ha7, ha8, hr,
        lift, bind_ok]
    · simp only [Bool.false_eq_true, ↓reduceIte, PTOP.ProtocolRecords.fold, Fin.sum_univ_four]
      rw [er, ea8, ea7, ea6, ea5, ea4, hq_e w0f, hq_e w1f, hq_e w2f, hq_e w3f]
      dsimp [w0f, w1f, w2f, w3f]
      ring

private theorem fold_loop_spec (platform : I1.PlatformWord64)
    {m : Nat} (hm : m ≤ 256)
    (q : Slice aspis_core.field.wide_exact.WideExact) (hqlen : q.val.length = 4 * m)
    (qVals : Fin (4 * m) → FieldInstance54.WideE)
    (hq_c : ∀ j : Fin (4 * m), CanonWide q.val[j.val]!)
    (hq_e : ∀ j : Fin (4 * m), absWide q.val[j.val]! = qVals j)
    (alpha : aspis_core.field.wide_exact.WideExact) (ha_c : CanonWide alpha)
    (dual : Bool) (count : Usize) (hcount : count.val = m) :
    ∀ (k : Nat) (out : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (i : Usize),
      i.val + k = m →
      out.val.length = i.val →
      (∀ d : Fin m, d.val < i.val →
        CanonWide out.val[d.val]! ∧
        absWide out.val[d.val]! =
          (if dual then PTOP.ProtocolRecords.dual (absWide alpha) qVals d
           else PTOP.ProtocolRecords.fold (absWide alpha) qVals d)) →
      ∃ out', prover.fold_loop q alpha dual count out i = ok out' ∧
        out'.val.length = m ∧
        (∀ d : Fin m,
          CanonWide out'.val[d.val]! ∧
          absWide out'.val[d.val]! =
            (if dual then PTOP.ProtocolRecords.dual (absWide alpha) qVals d
             else PTOP.ProtocolRecords.fold (absWide alpha) qVals d)) := by
  intro k
  induction k with
  | zero =>
    intro out i hik hout_len hinv
    unfold prover.fold_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (i < count) := by intro h; change i.val < count.val at h; omega
    have hbody : prover.fold_loop.body q alpha dual count out i = ok (.done out) := by
      unfold prover.fold_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, bind_ok]
    exact ⟨out, rfl, by omega, fun d => hinv d (by omega)⟩
  | succ k ih =>
    intro out i hik hout_len hinv
    have h4v : (4#usize).val = 4 := rfl
    have hi_lt : i.val < m := by omega
    have hlt : i < count := by change i.val < count.val; omega
    let dFin : Fin m := ⟨i.val, hi_lt⟩
    have h4i : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
      rw [PlatformWord.usize_wrapping_mul_val 4#usize i (by rw [h4v]; omega), h4v]
    obtain ⟨v, hv, cv, ev⟩ :=
      fold_group_spec platform hm q hqlen qVals hq_c hq_e alpha ha_c dual dFin
        (Usize.wrapping_mul 4#usize i) h4i
    have hmax := PlatformWord.usize_max_ge
    have hpush_sp := alloc.vec.Vec.push_spec out v (by change out.val.length < Usize.max; omega)
    obtain ⟨out1, hout1, hout1_val⟩ := I2.spec_to_ok29 hpush_sp
    have hi1v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_x8 platform i (by omega)
    have hbody : prover.fold_loop.body q alpha dual count out i =
        ok (.cont (out1, Usize.wrapping_add i 1#usize)) := by
      unfold prover.fold_loop.body
      simp only [hlt, ↓reduceIte, hv, hout1, lift, bind_tc_eq, bind_ok]
    unfold prover.fold_loop
    rw [loop.eq_def]; dsimp only
    rw [hbody, bind_ok]
    apply ih out1 (Usize.wrapping_add i 1#usize) (by omega)
      (by rw [hout1_val, List.length_append]; simp [hout_len, hi1v])
    intro d hd
    rw [hi1v] at hd
    by_cases hde : d.val = i.val
    · have hdfin : d = dFin := Fin.ext hde
      subst hdfin
      have hget : out1.val[i.val]! = v := by
        rw [hout1_val, getElem!_pos _ _ (by simp [hout_len]), List.getElem_append_right (by omega)]
        simp [hout_len]
      rw [hget]; exact ⟨cv, ev⟩
    · have hdlt : d.val < i.val := by omega
      have hget : out1.val[d.val]! = out.val[d.val]! := by
        rw [hout1_val, getElem!_pos _ _ (by rw [List.length_append]; omega),
            List.getElem_append_left (by omega), ← getElem!_pos out.val d.val (by omega)]
      rw [hget]; exact hinv d hdlt

theorem prover_fold_spec (platform : I1.PlatformWord64)
    {m : Nat} (hm : m ≤ 256)
    (q : Slice aspis_core.field.wide_exact.WideExact) (hqlen : q.val.length = 4 * m)
    (qVals : Fin (4 * m) → FieldInstance54.WideE)
    (hq_c : ∀ j : Fin (4 * m), CanonWide q.val[j.val]!)
    (hq_e : ∀ j : Fin (4 * m), absWide q.val[j.val]! = qVals j)
    (alpha : aspis_core.field.wide_exact.WideExact) (ha_c : CanonWide alpha)
    (dual : Bool) :
    ∃ out, prover.fold q alpha dual = ok out ∧
      out.val.length = m ∧
      (∀ d : Fin m,
        CanonWide out.val[d.val]! ∧
        absWide out.val[d.val]! =
          (if dual then PTOP.ProtocolRecords.dual (absWide alpha) qVals d
           else PTOP.ProtocolRecords.fold (absWide alpha) qVals d)) := by
  have h4v : (4#usize).val = 4 := rfl
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨count, hdiv, hcv⟩ := UScalar.div_spec (x := Slice.len q) (y := 4#usize) (by omega)
  have hcount : count.val = m := by
    have : count.val = q.val.length / 4 := by simpa [Slice.len, h4v] using hcv
    omega
  unfold prover.fold
  dsimp only
  rw [hdiv, bind_ok]
  exact fold_loop_spec platform hm q hqlen qVals hq_c hq_e alpha ha_c dual count hcount m
    (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact count) 0#usize
    (by omega) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, h0v])
    (fun d hd => by omega)

#print axioms wide_mul_quarter_spec
#print axioms wide_mul_qm31_spec
#print axioms opening_batch_spec
#print axioms opening_inactive_spec
#print axioms prover_fold_spec

end PTOP.R2L.S8
end
