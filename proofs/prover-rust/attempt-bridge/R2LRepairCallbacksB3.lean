import PlatformWord
import R2LRepairCallbacksB2

/-!
# Stage 7 Callback Equivalences Part 3 (`R2LRepairCallbacksB3`)

Closes the remaining Stage 7 callbacks (`claimsRecord`, `endpointRecord`) and assembles the
complete Stage 7 suffix congruence theorem (`s57_suffixCode4_eq_model_allSlots`) for Work Order Item 3:
1. `column_extras_spec` & `before_z0_values_spec`: exact value specifications of
   `host_semantic.column_extras` and `host_semantic.before_z0_values`.
2. `s57Arith4_claimsRecord_eq`: `(s57Arith4 ...).claimsRecord = (liftArith421 (arithmetic423 ...)).claimsRecord`.
3. `basis_values_qm31_spec`, `eval_pair_loop_qm31_spec`, `eval_message_qm31_spec`: exact `QM31`
   value specification of `aspis_core.r0.encoder.eval_message` = `circleEval` (QM31 twin of
   `R2LS8EvalMessage.eval_message_wide_spec`).
4. `endpoint_values_spec` & `s57Arith4_endpointRecord_eq`: `(s57Arith4 ...).endpointRecord =
   (liftArith421 (arithmetic423 ...)).endpointRecord`.
5. `s57_suffixCode4_eq_model_allSlots`: complete Stage 7 congruence between `s57Arith4` and
   `liftArith421 (arithmetic423 ... realModelEarlyGuard)` covering EVERY refusal (`boundary`,
   `extraMask`, `terminal`, `equalCirclePoints`) and honest acceptance.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace PTOP.R2L.Repair

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.Satisfier PTOP.Satisfier.Native
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P

attribute [local instance high] AspisV8R15.ExactTowerBase.m31PrimeFact
  AspisV8R15.ExactTowerBase.cm31Rootless AspisV8R15.ExactTowerBase.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

/-! ## 1. Small Index & Canonicality Helpers -/

private theorem mrepF_symm_absQM31_eq_qm31ToQ4_b3 (q : aspis_core.field.QM31) (hq : CanonQM31 q) :
    MRepF.symm (absQM31 q) = qm31ToQ4 q := by
  funext k
  apply Fin.ext
  have h1 := qm31_rep_limbs_val q k
  have h2 : (qm31ToQ4 q k).val =
      match k with
      | ⟨0, _⟩ => q.c0.a.val % 2147483647
      | ⟨1, _⟩ => q.c0.b.val % 2147483647
      | ⟨2, _⟩ => q.c1.a.val % 2147483647
      | ⟨3, _⟩ => q.c1.b.val % 2147483647 := by
    fin_cases k <;> rfl
  rw [show (MRepF.symm (absQM31 q) k).val = (MRep.symm (absQM31 q) k).val from rfl, h1, h2]
  have hP : AspisV8R15.ExactTowerBase.P = 2147483647 := rfl
  rcases hq with ⟨⟨h0, h1'⟩, ⟨h2', h3'⟩⟩
  unfold CanonM31 at h0 h1' h2' h3'
  rw [hP] at h0 h1' h2' h3'
  fin_cases k <;> simp [Nat.mod_eq_of_lt, h0, h1', h2', h3']

private theorem absQM31_q4ToQM31_eq_mrepF_b3 (x : Q4) :
    absQM31 (q4ToQM31 x) = MRepF x := by
  have h := mrepF_symm_absQM31_eq_qm31ToQ4_b3 (q4ToQM31 x) (q4ToQM31_canon x)
  rw [qm31ToQ4_q4ToQM31] at h
  exact MRepF.symm_apply_eq.mp h

private theorem wideExactToQ4_of_c0 (q : aspis_core.field.QM31) :
    wideExactToQ4 { c0 := q, c1 := aspis_core.field.QM31.ZERO } = qm31ToQ4 q := by
  funext k
  fin_cases k <;> rfl

private theorem list_getElem!_irrel_any_b3 {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (h1 h2 : Inhabited α) :
    @getElem! (List α) Nat α (fun a i => i < a.length) List.instGetElem?NatLtLength h1 l i =
    @getElem! (List α) Nat α (fun a i => i < a.length) List.instGetElem?NatLtLength h2 l i := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem array_index_ok_b3 {α : Type} [Inhabited α] {n : Usize}
    (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    ∃ x, Array.index_usize a i = ok x ∧ x = a.val[i.val]! := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨a.val[i.val]!, by
    simp [Array.index_usize, List.getElem?_eq_getElem hlen, getElem!_pos a.val i.val hlen], rfl⟩

private theorem array_update_ok_b3 {α : Type} [Inhabited α] {n : Usize}
    (a : Array α n) (i : Usize) (v : α) (hi : i.val < n.val) :
    ∃ a', Array.update a i v = ok a' ∧
      ∀ j < n.val, a'.val[j]! = if j = i.val then v else a.val[j]! := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  have hupd : ∃ a', Array.update a i v = ok a' ∧ a'.val = a.val.set i.val v := by
    simp [Array.update, List.getElem?_eq_getElem hlen]
  obtain ⟨a', ha', hval⟩ := hupd
  refine ⟨a', ha', fun j hj => ?_⟩
  rw [hval]
  have hj' : j < a.val.length := by rw [a.property]; exact hj
  by_cases hji : j = i.val
  · subst hji
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hlen]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj', hji]

private theorem column_vec_to_s2_coeffs_spec (platform : I1.PlatformWord64)
    (v : alloc.vec.Vec aspis_core.field.QM31)
    (col : Column PTOP.Satisfier.F 10)
    (hv_len : v.val.length = 1024)
    (hv_canon : ∀ x ∈ v.val, CanonQM31 x)
    (hv_val : ∀ r : Fin 1024, absQM31 v.val[r.val]! = col (TracePhysP.physEquiv r)) :
    ∃ (r : core.result.Result (Array aspis_core.field.QM31 1024#usize) core.array.TryFromSliceError)
      (rows coeffs : Array aspis_core.field.QM31 1024#usize),
      core.array.TryFromSharedArraySlice.try_from 1024#usize (alloc.vec.Vec.deref v) = ok r ∧
      core.result.Result.unwrap core.fmt.DebugTryFromSliceError r = ok rows ∧
      transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy .S2 rows = ok coeffs ∧
      (∀ i < 1024, CanonQM31 coeffs.val[i]!) ∧
      (∀ y ∈ coeffs.val, CanonQM31 y) ∧
      (∀ j : Fin 1024, absQM31 coeffs.val[j.val]! = coefficient Native.g.order col j) := by
  have h1024 : (1024#usize).val = 1024 := rfl
  let s : Slice aspis_core.field.QM31 := alloc.vec.Vec.deref v
  have hs_val : s.val = v.val := by simp only [s, alloc.vec.Vec.deref, Slice.from_val]
  have hslen : s.len = 1024#usize := by
    apply UScalar.eq_of_val_eq
    change s.val.length = (1024#usize).val
    rw [hs_val, hv_len, h1024]
  let rows : Array aspis_core.field.QM31 1024#usize :=
    Array.from s.val (by rw [hs_val, hv_len, h1024])
  have hrows_val : rows.val = v.val := by simp [rows, Array.from_val, hs_val]
  have htry : core.array.TryFromSharedArraySlice.try_from 1024#usize s = ok (.Ok rows) := by
    unfold core.array.TryFromSharedArraySlice.try_from
    simp only [hslen, ↓reduceDIte]
    rfl
  have hunw : core.result.Result.unwrap core.fmt.DebugTryFromSliceError (.Ok rows) = ok rows := rfl
  obtain ⟨coeffs, hcoeffs, hcoeffs_at⟩ := variant_coefficients_s2_qm31 platform rows
  have hcoeffs_idx : ∀ i < 1024, CanonQM31 coeffs.val[i]! := by
    intro i hi
    rw [hcoeffs_at i hi, hrows_val]
    have hr : (ProtocolRecords.s2Row ⟨i, hi⟩).val < v.val.length := by
      rw [hv_len]; exact (ProtocolRecords.s2Row ⟨i, hi⟩).isLt
    rw [getElem!_pos v.val _ hr]
    exact hv_canon _ (List.getElem_mem hr)
  have hcoeffs_mem : ∀ y ∈ coeffs.val, CanonQM31 y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hi1024 : i < 1024 := by simpa [coeffs.property, h1024] using hi
    have h1 := hcoeffs_idx i hi1024
    rwa [getElem!_pos coeffs.val i hi] at h1
  have hcoeffs_spec : ∀ j : Fin 1024, absQM31 coeffs.val[j.val]! = coefficient Native.g.order col j := by
    intro j
    rw [hcoeffs_at j.val j.isLt, hrows_val, hv_val (ProtocolRecords.s2Row j)]
    rfl
  exact ⟨.Ok rows, rows, coeffs, htry, hunw, hcoeffs, hcoeffs_idx, hcoeffs_mem, hcoeffs_spec⟩

/-! ## 2. `column_extras`, `before_z0_values`, and `claimsRecord` Equivalence -/

theorem column_extras_spec (platform : I1.PlatformWord64)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (C : Columns PTOP.Satisfier.F 10)
    (hcols_len : ∀ l < 29, (columns.val[l]!).val.length = 1024)
    (hcols_can : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (hcols_val : ∀ (l : Fin 29) (r : Fin 1024),
      absQM31 (columns.val[l.val]!).val[r.val]! = C l (TracePhysP.physEquiv r))
    (q4 q5 : aspis_core.field.QM31) (cq4 : CanonQM31 q4) (cq5 : CanonQM31 q5) :
    ∃ extras, host_semantic.column_extras columns .S2 q4 q5 = ok extras ∧
      (∀ l < 29, CanonQM31 extras.val[l]!) ∧
      (∀ l : Fin 29, absQM31 extras.val[l.val]! =
        extraL (extraCoefficients Native.g.order Native.g.first) (absQM31 q4) (absQM31 q5) (C l)) := by
  have h29 : (29#usize).val = 29 := rfl
  have h0v : (0#usize).val = 0 := rfl
  have hloop : ∀ (k : Nat) (out : Array aspis_core.field.QM31 29#usize) (l : Usize),
      l.val + k = 29 →
      (∀ j < l.val, CanonQM31 out.val[j]!) →
      (∀ (j : Fin 29), j.val < l.val →
        absQM31 out.val[j.val]! =
          extraL (extraCoefficients Native.g.order Native.g.first) (absQM31 q4) (absQM31 q5) (C j)) →
      ∃ out', host_semantic.column_extras_loop columns .S2 q4 q5 out l = ok out' ∧
        (∀ j < 29, CanonQM31 out'.val[j]!) ∧
        (∀ j : Fin 29, absQM31 out'.val[j.val]! =
          extraL (extraCoefficients Native.g.order Native.g.first) (absQM31 q4) (absQM31 q5) (C j)) := by
    intro k
    induction k with
    | zero =>
      intro out l hl cout vout
      unfold host_semantic.column_extras_loop
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (l < 29#usize) := by intro hc; change l.val < (29#usize).val at hc; omega
      have hbody : host_semantic.column_extras_loop.body columns .S2 q4 q5 out l = ok (.done out) := by
        unfold host_semantic.column_extras_loop.body; simp only [hnot, ↓reduceIte]
      rw [hbody, bind_ok]
      exact ⟨out, rfl, fun j hj => cout j (by omega), fun j => vout j (by omega)⟩
    | succ k ih =>
      intro out l hl cout vout
      unfold host_semantic.column_extras_loop
      rw [loop.eq_def]; dsimp only
      have hlt : l < 29#usize := by change l.val < (29#usize).val; omega
      have hl29 : l.val < 29 := by omega
      let lFin : Fin 29 := ⟨l.val, hl29⟩
      obtain ⟨v, hv, hveq⟩ := array_index_ok_b3 columns l (by rw [h29]; exact hl29)
      have hv_len : v.val.length = 1024 := by rw [hveq]; exact hcols_len l.val hl29
      have hv_can : ∀ x ∈ v.val, CanonQM31 x := by rw [hveq]; exact hcols_can l.val hl29
      have hv_val : ∀ r : Fin 1024, absQM31 v.val[r.val]! = C lFin (TracePhysP.physEquiv r) := by
        intro r; rw [hveq]; exact hcols_val lFin r
      obtain ⟨r, rows, coeffs, htry, hunw, hcoeffs, _, hcoeffs_mem, hcoeffs_spec⟩ :=
        column_vec_to_s2_coeffs_spec platform v (C lFin) hv_len hv_can hv_val
      obtain ⟨q, hq, cq, eq_extra⟩ := I3.extra_refines platform coeffs hcoeffs_mem q4 q5 cq4 cq5
      have hq_val : absQM31 q =
          extraL (extraCoefficients Native.g.order Native.g.first) (absQM31 q4) (absQM31 q5) (C lFin) := by
        have h1024 : (1024#usize).val = 1024 := rfl
        have hclen : coeffs.val.length = 1024 := by rw [coeffs.property, h1024]
        rw [eq_extra, I3.extraSidePolynomial_eval, I3.extraSidePolynomial_eval]
        simp only [extraL, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        refine congrArg₂ (· + ·) ?_ ?_
        · apply Finset.sum_congr rfl
          intro i _
          rw [Nat.zero_mul, Nat.zero_add]
          have hget : absQM31 (@getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31
              _ _ I3.qm31InhabitedI3 coeffs.val i.val) =
              extraCoefficients Native.g.order Native.g.first (C lFin) ⟨i.val, by omega⟩ :=
            (congrArg absQM31 (list_getElem!_irrel_any_b3 coeffs.val i.val (by omega) _ _)).trans
              (hcoeffs_spec ⟨i.val, by omega⟩)
          exact congrArg (· * (absQM31 q4) ^ i.val) hget
        · apply Finset.sum_congr rfl
          intro i _
          rw [Nat.one_mul]
          have hget : absQM31 (@getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31
              _ _ I3.qm31InhabitedI3 coeffs.val (28 + i.val)) =
              extraCoefficients Native.g.order Native.g.first (C lFin) ⟨28 + i.val, by omega⟩ :=
            (congrArg absQM31 (list_getElem!_irrel_any_b3 coeffs.val (28 + i.val) (by omega) _ _)).trans
              (hcoeffs_spec ⟨28 + i.val, by omega⟩)
          exact congrArg (· * (absQM31 q5) ^ i.val) hget
      obtain ⟨out1, hout1, hout1_spec⟩ := array_update_ok_b3 out l q (by rw [h29]; exact hl29)
      have hl1 : (Usize.wrapping_add l 1#usize).val = l.val + 1 := I2.usize_succ30 platform l (by omega)
      have hbody : host_semantic.column_extras_loop.body columns .S2 q4 q5 out l =
          ok (.cont (out1, Usize.wrapping_add l 1#usize)) := by
        unfold host_semantic.column_extras_loop.body
        simp only [hlt, ↓reduceIte, hv, htry, hunw, hcoeffs, hq, hout1, lift, bind_ok]
      rw [hbody, bind_ok]
      refine ih out1 (Usize.wrapping_add l 1#usize) (by omega) ?_ ?_
      · intro j hj
        rw [hout1_spec j (by rw [h29]; omega)]
        split_ifs with heq
        · exact cq
        · exact cout j (by omega)
      · intro j hj
        rw [hout1_spec j.val (by rw [h29]; exact j.isLt)]
        split_ifs with heq
        · have hjf : j = lFin := Fin.ext heq
          rw [hjf]; exact hq_val
        · exact vout j (by omega)
  unfold host_semantic.column_extras
  exact hloop 29 (Array.repeat 29#usize aspis_core.field.QM31.ZERO) 0#usize (by omega)
    (fun j hj => by omega) (fun j hj => by omega)

theorem before_z0_values_spec (platform : I1.PlatformWord64)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (cclaims : ∀ p < 3, ∀ l < 29, CanonQM31 (claims.val[p]!).val[l]!)
    (extras : Array aspis_core.field.QM31 29#usize)
    (cextras : ∀ l < 29, CanonQM31 extras.val[l]!) :
    ∃ a1, host_semantic.before_z0_values claims extras = ok a1 ∧
      ∀ i : Fin 116,
        a1.val[i.val]! =
          { c0 := if i.val < 87 then (claims.val[i.val / 29]!).val[i.val % 29]!
                  else extras.val[i.val - 87]!,
            c1 := aspis_core.field.QM31.ZERO } := by
  have h3 : (3#usize).val = 3 := rfl
  have h29 : (29#usize).val = 29 := rfl
  have h87 : (87#usize).val = 87 := rfl
  have h116 : (116#usize).val = 116 := rfl
  have h0v : (0#usize).val = 0 := rfl
  let ClaimCell (j : Nat) : aspis_core.field.wide_exact.WideExact :=
    { c0 := (claims.val[j / 29]!).val[j % 29]!, c1 := aspis_core.field.QM31.ZERO }
  let ExtraCell (j : Nat) : aspis_core.field.wide_exact.WideExact :=
    { c0 := extras.val[j - 87]!, c1 := aspis_core.field.QM31.ZERO }
  have hinner : ∀ (p : Usize), p.val < 3 →
      ∀ (k : Nat) (out : Array aspis_core.field.wide_exact.WideExact 116#usize) (lane : Usize),
        lane.val + k = 29 →
        (∀ j < 29 * p.val + lane.val, out.val[j]! = ClaimCell j) →
        ∃ out', host_semantic.before_z0_values_loop0_loop0 claims out p lane = ok out' ∧
          (∀ j < 29 * p.val + 29, out'.val[j]! = ClaimCell j) := by
    intro p hp k
    induction k with
    | zero =>
      intro out lane hlane hinv
      unfold host_semantic.before_z0_values_loop0_loop0
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (lane < 29#usize) := by intro hc; change lane.val < (29#usize).val at hc; omega
      have hbody : host_semantic.before_z0_values_loop0_loop0.body claims p out lane = ok (.done out) := by
        unfold host_semantic.before_z0_values_loop0_loop0.body; simp only [hnot, ↓reduceIte]
      rw [hbody, bind_ok]
      exact ⟨out, rfl, fun j hj => hinv j (by omega)⟩
    | succ k ih =>
      intro out lane hlane hinv
      unfold host_semantic.before_z0_values_loop0_loop0
      rw [loop.eq_def]; dsimp only
      have hlt : lane < 29#usize := by change lane.val < (29#usize).val; omega
      obtain ⟨row, hrow, hroweq⟩ := array_index_ok_b3 claims p (by rw [h3]; exact hp)
      obtain ⟨q, hq, hqeq⟩ := array_index_ok_b3 row lane (by rw [h29]; omega)
      have hq_at : q = (claims.val[p.val]!).val[lane.val]! := by rw [hqeq, hroweq]
      have cq : CanonQM31 q := by rw [hq_at]; exact cclaims p.val hp lane.val (by omega)
      have hwe := Pin3Con.wide_exact_from_qm31_canon q cq
      have hmul : (Usize.wrapping_mul 29#usize p).val = 29 * p.val := by
        simpa [h29] using PlatformWord.usize_wrapping_mul_val 29#usize p (by rw [h29]; omega)
      have hadd : (Usize.wrapping_add (Usize.wrapping_mul 29#usize p) lane).val = 29 * p.val + lane.val := by
        simpa [hmul] using PlatformWord.usize_wrapping_add_val (Usize.wrapping_mul 29#usize p) lane (by rw [hmul]; omega)
      obtain ⟨out1, hout1, hout1_spec⟩ := array_update_ok_b3 out
        (Usize.wrapping_add (Usize.wrapping_mul 29#usize p) lane)
        { c0 := q, c1 := aspis_core.field.QM31.ZERO } (by rw [h116, hadd]; omega)
      have hl1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 := I2.usize_succ30 platform lane (by omega)
      have hbody : host_semantic.before_z0_values_loop0_loop0.body claims p out lane =
          ok (.cont (out1, Usize.wrapping_add lane 1#usize)) := by
        unfold host_semantic.before_z0_values_loop0_loop0.body
        simp only [hlt, ↓reduceIte, hrow, hq, hwe, hout1, lift, bind_ok]
      rw [hbody, bind_ok]
      refine ih out1 (Usize.wrapping_add lane 1#usize) (by omega) (fun j hj => ?_)
      rw [hout1_spec j (by rw [h116]; omega)]
      rw [hadd]
      split_ifs with heq
      · subst heq
        have hdiv : (29 * p.val + lane.val) / 29 = p.val := by omega
        have hmod : (29 * p.val + lane.val) % 29 = lane.val := by omega
        simp only [ClaimCell, hdiv, hmod, hq_at]
      · exact hinv j (by omega)
  have houter : ∀ (k : Nat) (out : Array aspis_core.field.wide_exact.WideExact 116#usize) (p : Usize),
      p.val + k = 3 →
      (∀ j < 29 * p.val, out.val[j]! = ClaimCell j) →
      ∃ out', host_semantic.before_z0_values_loop0 claims out p = ok out' ∧
        (∀ j < 87, out'.val[j]! = ClaimCell j) := by
    intro k
    induction k with
    | zero =>
      intro out p hp hinv
      unfold host_semantic.before_z0_values_loop0
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (p < 3#usize) := by intro hc; change p.val < (3#usize).val at hc; omega
      have hbody : host_semantic.before_z0_values_loop0.body claims out p = ok (.done out) := by
        unfold host_semantic.before_z0_values_loop0.body; simp only [hnot, ↓reduceIte]
      rw [hbody, bind_ok]
      exact ⟨out, rfl, fun j hj => hinv j (by omega)⟩
    | succ k ih =>
      intro out p hp hinv
      unfold host_semantic.before_z0_values_loop0
      rw [loop.eq_def]; dsimp only
      have hlt : p < 3#usize := by change p.val < (3#usize).val; omega
      obtain ⟨out1, hout1, hinv1⟩ := hinner p (by omega) 29 out 0#usize (by omega) (fun j hj => hinv j (by omega))
      have hp1 : (Usize.wrapping_add p 1#usize).val = p.val + 1 := I2.usize_succ30 platform p (by omega)
      have hbody : host_semantic.before_z0_values_loop0.body claims out p =
          ok (.cont (out1, Usize.wrapping_add p 1#usize)) := by
        unfold host_semantic.before_z0_values_loop0.body
        simp only [hlt, ↓reduceIte, hout1, lift, bind_ok]
      rw [hbody, bind_ok]
      exact ih out1 (Usize.wrapping_add p 1#usize) (by omega) (fun j hj => hinv1 j (by omega))
  have hloop1 : ∀ (k : Nat) (out : Array aspis_core.field.wide_exact.WideExact 116#usize) (lane : Usize),
      lane.val + k = 29 →
      (∀ j < 87, out.val[j]! = ClaimCell j) →
      (∀ j, 87 ≤ j → j < 87 + lane.val → out.val[j]! = ExtraCell j) →
      ∃ out', host_semantic.before_z0_values_loop1 extras out lane = ok out' ∧
        (∀ j < 87, out'.val[j]! = ClaimCell j) ∧
        (∀ j, 87 ≤ j → j < 116 → out'.val[j]! = ExtraCell j) := by
    intro k
    induction k with
    | zero =>
      intro out lane hlane hc he
      unfold host_semantic.before_z0_values_loop1
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (lane < 29#usize) := by intro hc'; change lane.val < (29#usize).val at hc'; omega
      have hbody : host_semantic.before_z0_values_loop1.body extras out lane = ok (.done out) := by
        unfold host_semantic.before_z0_values_loop1.body; simp only [hnot, ↓reduceIte]
      rw [hbody, bind_ok]
      exact ⟨out, rfl, hc, fun j h1 h2 => he j h1 (by omega)⟩
    | succ k ih =>
      intro out lane hlane hc he
      unfold host_semantic.before_z0_values_loop1
      rw [loop.eq_def]; dsimp only
      have hlt : lane < 29#usize := by change lane.val < (29#usize).val; omega
      obtain ⟨q, hq, hqeq⟩ := array_index_ok_b3 extras lane (by rw [h29]; omega)
      have cq : CanonQM31 q := by rw [hqeq]; exact cextras lane.val (by omega)
      have hwe := Pin3Con.wide_exact_from_qm31_canon q cq
      have hadd : (Usize.wrapping_add 87#usize lane).val = 87 + lane.val := by
        simpa [h87] using PlatformWord.usize_wrapping_add_val 87#usize lane (by rw [h87]; omega)
      obtain ⟨out1, hout1, hout1_spec⟩ := array_update_ok_b3 out
        (Usize.wrapping_add 87#usize lane)
        { c0 := q, c1 := aspis_core.field.QM31.ZERO } (by rw [h116, hadd]; omega)
      have hl1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 := I2.usize_succ30 platform lane (by omega)
      have hbody : host_semantic.before_z0_values_loop1.body extras out lane =
          ok (.cont (out1, Usize.wrapping_add lane 1#usize)) := by
        unfold host_semantic.before_z0_values_loop1.body
        simp only [hlt, ↓reduceIte, hq, hwe, hout1, lift, bind_ok]
      rw [hbody, bind_ok]
      refine ih out1 (Usize.wrapping_add lane 1#usize) (by omega) ?_ ?_
      · intro j hj
        rw [hout1_spec j (by rw [h116]; omega), hadd]
        have hne : j ≠ 87 + lane.val := by omega
        simp only [hne, ↓reduceIte]
        exact hc j hj
      · intro j h1 h2
        rw [hout1_spec j (by rw [h116]; omega), hadd]
        split_ifs with heq
        · subst heq
          simp only [ExtraCell, Nat.add_sub_cancel_left, hqeq]
        · exact he j h1 (by omega)
  unfold host_semantic.before_z0_values
  let we0 : aspis_core.field.wide_exact.WideExact :=
    { c0 := aspis_core.field.QM31.ZERO, c1 := aspis_core.field.QM31.ZERO }
  have hdef : aspis_core.field.wide_exact.WideExact.Insts.CoreDefaultDefault.default = ok we0 := by
    unfold aspis_core.field.wide_exact.WideExact.Insts.CoreDefaultDefault.default
      aspis_core.field.QM31.Insts.CoreDefaultDefault.default
      aspis_core.field.CM31.Insts.CoreDefaultDefault.default
      aspis_core.field.M31.Insts.CoreDefaultDefault.default
    simp only [we0, aspis_core.field.QM31.ZERO, bind_ok]
    rfl
  rw [hdef, bind_ok]
  dsimp only
  obtain ⟨out1, hout1, hinv1⟩ := houter 3 (Array.repeat 116#usize we0) 0#usize (by omega) (fun j hj => by omega)
  rw [hout1, bind_ok]
  obtain ⟨a1, ha1, hcl, hex⟩ := hloop1 29 out1 0#usize (by omega) hinv1 (fun j h1 h2 => by omega)
  refine ⟨a1, ha1, fun i => ?_⟩
  split_ifs with hlt
  · exact hcl i.val hlt
  · exact hex i.val (by omega) i.isLt

private theorem field_exact_eq_54 :
    (@QuadraticAlgebra.instField _
      (@QuadraticAlgebra.instField _
        (@ZMod.instField _ AspisV8R15.ExactTowerBase.m31PrimeFact)
        _ _ AspisV8R15.ExactTowerBase.cm31Rootless)
      _ _ AspisV8R15.ExactTowerBase.qm31Rootless) =
    (@QuadraticAlgebra.instField _
      (@QuadraticAlgebra.instField _
        (@ZMod.instField _ FieldInstance54.m31PrimeFact)
        _ _ FieldInstance54.cm31Rootless)
      _ _ FieldInstance54.qm31Rootless) := by
  have h1 : AspisV8R15.ExactTowerBase.m31PrimeFact = FieldInstance54.m31PrimeFact := Subsingleton.elim _ _
  have h2 : AspisV8R15.ExactTowerBase.cm31Rootless = FieldInstance54.cm31Rootless := Subsingleton.elim _ _
  have h3 : AspisV8R15.ExactTowerBase.qm31Rootless = FieldInstance54.qm31Rootless := Subsingleton.elim _ _
  rw [h1, h2, h3]
  rfl

private theorem early_mle_congr_field (f1 f2 : Field PTOP.Satisfier.F) (hf : f1 = f2)
    (c : Column PTOP.Satisfier.F 10) (pt : List PTOP.Satisfier.F) :
    @EarlyRows.mle _ f1 10 c pt = @EarlyRows.mle _ f2 10 c pt := by
  subst hf; rfl

private theorem mle_congr_lt10_b3 (f g : Nat → Pin3Fold.QM31Exact) (pt : Nat → Pin3Fold.QM31Exact)
    (hfg : ∀ r < 1024, f r = g r) :
    Pin3Fold.mle 10 f pt = Pin3Fold.mle 10 g pt := by
  unfold Pin3Fold.mle
  apply Finset.sum_congr rfl
  intro r hr
  rw [hfg r (Finset.mem_range.mp hr)]

theorem s57Arith4_claimsRecord_eq (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (columns : I3.QColumns) (dc : Array aspis_core.field.QM31 1024#usize)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (C : Columns PTOP.Satisfier.F 10)
    (hcols_shape : Pin3Fold.ColumnShape columns)
    (hcols_can : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (hcols_val : ∀ (l : Fin 29) (r : Fin 1024),
      absQM31 (columns.val[l.val]!).val[r.val]! = C l (TracePhysP.physEquiv r))
    (alpha : List Q4) (halpha : alpha.length = 10) :
    (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).claimsRecord
        (columns, dc, c, eta) alpha =
      fun i : Fin 116 =>
        let claims := row25 (extraCoefficients Native.g.order Native.g.first) Native.g.shift (alpha.map MRepF) C
        MRepF.symm (if h : i.val < 87 then claims.1 ⟨i.val / 29, by omega⟩ ⟨i.val % 29, by omega⟩
          else claims.2 ⟨i.val - 87, by omega⟩) := by
  have h10 : (10#usize).val = 10 := rfl
  have h3 : (3#usize).val = 3 := rfl
  have h29 : (29#usize).val = 29 := rfl
  let pt := q4ListToArray10 alpha
  have hpt_at : ∀ (inst : Inhabited aspis_core.field.QM31) (i : Nat), i < 10 →
      @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _ inst pt.val i =
        q4ToQM31 (alpha.getD i Semantic.zero) := by
    intro inst i hi
    unfold pt q4ListToArray10
    rw [Array.from_val, getElem!_pos _ i (by simp; exact hi), List.getElem_map, List.getElem_range]
  have hpt_can : ∀ i < 10, Pin3Fold.CanonQM31 pt.val[i]! := by
    intro i hi; rw [hpt_at _ i hi]; exact q4ToQM31_canon _
  have hpt_abs : ∀ (inst : Inhabited aspis_core.field.QM31) (i : Nat), i < 10 →
      Pin3Fold.absQM31 (@getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _ inst pt.val i) =
        (alpha.map MRepF).getD i 0 := by
    intro inst i hi
    rw [hpt_at inst i hi]
    change absQM31 (q4ToQM31 (alpha.getD i Semantic.zero)) = _
    rw [absQM31_q4ToQM31_eq_mrepF_b3]
    have hi' : i < alpha.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
      Option.map_some, Option.getD_some]
  obtain ⟨claims, hcl_ok, cclaims, aclaims⟩ :=
    (Pin3Redo.point_claims_spec platform columns hcols_shape hcols_can).point_claims_ok pt
      (fun i hi => by rw [hpt_at _ i hi]; exact q4ToQM31_canon _)
  have cclaims' : ∀ p < 3, ∀ l < 29, CanonQM31 (claims.val[p]!).val[l]! := by
    intro p hp l hl
    have hp' : p < claims.val.length := by rw [claims.property, h3]; exact hp
    have hl' : l < (claims.val[p]!).val.length := by rw [(claims.val[p]!).property, h29]; exact hl
    have houter : claims.val[p]! =
        @getElem! (List (Array aspis_core.field.QM31 29#usize)) Nat _ _ _
          (@instInhabitedArray _ _ Pin3Fold.instInhabitedQM31_pin3FoldProveFull)
          claims.val p :=
      list_getElem!_irrel_any_b3 claims.val p hp' _ _
    have hinner : (claims.val[p]!).val[l]! =
        @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _
          Pin3Fold.instInhabitedQM31_pin3FoldProveFull
          (@getElem! (List (Array aspis_core.field.QM31 29#usize)) Nat _ _ _
            (@instInhabitedArray _ _ Pin3Fold.instInhabitedQM31_pin3FoldProveFull)
            claims.val p).val l := by
      rw [list_getElem!_irrel_any_b3 (claims.val[p]!).val l hl' _ Pin3Fold.instInhabitedQM31_pin3FoldProveFull]
      exact congrArg (fun a : Array aspis_core.field.QM31 29#usize =>
        @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _
          Pin3Fold.instInhabitedQM31_pin3FoldProveFull a.val l) houter
    rw [hinner]
    exact cclaims p hp l hl
  have h8v : (8#usize).val = 8 := rfl
  have h9v : (9#usize).val = 9 := rfl
  obtain ⟨q4, hq4, hq4eq⟩ := array_index_ok_b3 pt 8#usize (by rw [h10, h8v]; omega)
  obtain ⟨q5, hq5, hq5eq⟩ := array_index_ok_b3 pt 9#usize (by rw [h10, h9v]; omega)
  have cq4 : CanonQM31 q4 := by rw [hq4eq, h8v, hpt_at _ 8 (by decide)]; exact q4ToQM31_canon _
  have cq5 : CanonQM31 q5 := by rw [hq5eq, h9v, hpt_at _ 9 (by decide)]; exact q4ToQM31_canon _
  obtain ⟨extras, hextras_ok, cextras, vextras⟩ :=
    column_extras_spec platform columns C hcols_shape
      hcols_can hcols_val q4 q5 cq4 cq5
  obtain ⟨a1, ha1_ok, ha1_at⟩ := before_z0_values_spec platform claims cclaims' extras cextras
  let rClaims : Result (Array aspis_core.field.wide_exact.WideExact 116#usize) := do
    let r1 ← host_semantic.point_claims columns pt
    match r1 with
    | core.result.Result.Err _ => fail .panic
    | core.result.Result.Ok val39 =>
      let q4' ← Array.index_usize pt 8#usize
      let q5' ← Array.index_usize pt 9#usize
      let ex' ← host_semantic.column_extras columns .S2 q4' q5'
      host_semantic.before_z0_values val39 ex'
  have hr_ok : rClaims = ok a1 := by
    dsimp only [rClaims]
    rw [hcl_ok, bind_ok]
    dsimp only
    rw [hq4, bind_ok, hq5, bind_ok, hextras_ok, bind_ok, ha1_ok]
  have hs57 : (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).claimsRecord
      (columns, dc, c, eta) alpha = fun i => wideExactToQ4 a1.val[i.val]! := by
    change (if h : ∃ a, rClaims = ok a then
      fun i : Fin 116 => wideExactToQ4 (Classical.choose h).val[i.val]! else fun _ => Semantic.zero) =
      fun i => wideExactToQ4 a1.val[i.val]!
    have hex : ∃ a, rClaims = ok a := ⟨a1, hr_ok⟩
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = a1 := Result.ok_injective ((Classical.choose_spec hex).symm.trans hr_ok)
    rw [hch]
  rw [hs57]
  funext i
  rw [ha1_at i, wideExactToQ4_of_c0]
  dsimp only
  split_ifs with hlt
  · have hp : i.val / 29 < 3 := by omega
    have hl : i.val % 29 < 29 := by omega
    have hc_cell := cclaims' (i.val / 29) hp (i.val % 29) hl
    rw [← mrepF_symm_absQM31_eq_qm31ToQ4_b3 _ hc_cell]
    refine congrArg MRepF.symm ?_
    have hp' : i.val / 29 < claims.val.length := by rw [claims.property, h3]; exact hp
    have hl' : i.val % 29 < (claims.val[i.val / 29]!).val.length := by rw [(claims.val[i.val / 29]!).property, h29]; exact hl
    have ha1 := aclaims ⟨i.val / 29, hp⟩ (i.val % 29) hl
    have houter : claims.val[i.val / 29]! =
        @getElem! (List (Array aspis_core.field.QM31 29#usize)) Nat _ _ _
          (@instInhabitedArray _ _ Pin3Fold.instInhabitedQM31_pin3FoldProveFull)
          claims.val (i.val / 29) :=
      list_getElem!_irrel_any_b3 claims.val (i.val / 29) hp' _ _
    have hinner : (claims.val[i.val / 29]!).val[i.val % 29]! =
        @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _
          Pin3Fold.instInhabitedQM31_pin3FoldProveFull
          (@getElem! (List (Array aspis_core.field.QM31 29#usize)) Nat _ _ _
            (@instInhabitedArray _ _ Pin3Fold.instInhabitedQM31_pin3FoldProveFull)
            claims.val (i.val / 29)).val (i.val % 29) := by
      rw [list_getElem!_irrel_any_b3 (claims.val[i.val / 29]!).val (i.val % 29) hl' _ Pin3Fold.instInhabitedQM31_pin3FoldProveFull]
      exact congrArg (fun a : Array aspis_core.field.QM31 29#usize =>
        @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _
          Pin3Fold.instInhabitedQM31_pin3FoldProveFull a.val (i.val % 29)) houter
    rw [hinner]
    have hmle_eq :
        Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31 (columns.val[i.val % 29]!).val[row]!)
          (Pin3Fold.stmtPoint (fun c => Pin3Fold.absQM31
            (@getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _
              Pin3Fold.instInhabitedQM31_pin3FoldProveFull pt.val c)) ⟨i.val / 29, hp⟩) =
        Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31 (columns.val[i.val % 29]!).val[row]!)
          (Pin3Fold.stmtPoint (fun j => (alpha.map MRepF).getD j (0 : Pin3Fold.QM31Exact)) ⟨i.val / 29, hp⟩) :=
      mle_stmtPoint_congr_lt10 _ _ _ (fun j hj => hpt_abs Pin3Fold.instInhabitedQM31_pin3FoldProveFull j hj) ⟨i.val / 29, hp⟩
    have hmle_col :
        Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31
            (@getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _
              Pin3Fold.instInhabitedQM31_pin3FoldProveFull
              (@getElem! (List (alloc.vec.Vec aspis_core.field.QM31)) Nat _ _ _
                inferInstance columns.val (i.val % 29)).val row))
          (Pin3Fold.stmtPoint (fun c => Pin3Fold.absQM31
            (@getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _
              Pin3Fold.instInhabitedQM31_pin3FoldProveFull pt.val c)) ⟨i.val / 29, hp⟩) =
        Pin3Fold.mle 10 (fun row => Pin3Fold.absQM31 (columns.val[i.val % 29]!).val[row]!)
          (Pin3Fold.stmtPoint (fun c => Pin3Fold.absQM31
            (@getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _
              Pin3Fold.instInhabitedQM31_pin3FoldProveFull pt.val c)) ⟨i.val / 29, hp⟩) := by
      apply mle_congr_lt10_b3
      intro r hr
      have hcl : i.val % 29 < columns.val.length := by rw [columns.property, h29]; exact hl
      have hrl : r < (columns.val[i.val % 29]!).val.length := by rw [hcols_shape (i.val % 29) hl]; exact hr
      have hc_irrel :
          @getElem! (List (alloc.vec.Vec aspis_core.field.QM31)) Nat _ _ _
            inferInstance columns.val (i.val % 29) =
          columns.val[i.val % 29]! :=
        list_getElem!_irrel_any_b3 columns.val (i.val % 29) hcl _ _
      rw [hc_irrel]
      exact congrArg Pin3Fold.absQM31 (list_getElem!_irrel_any_b3 _ r hrl _ _)
    have hcols_mle := mle_columns_eq_early_mle columns C hcols_val
      (alpha.map MRepF) ⟨i.val / 29, hp⟩ ⟨i.val % 29, hl⟩
    have hfin : Pin3Fold.absQM31
        (@getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 _ _
          Pin3Fold.instInhabitedQM31_pin3FoldProveFull
          (@getElem! (List (Array aspis_core.field.QM31 29#usize)) Nat _ _ _
            (@instInhabitedArray _ _ Pin3Fold.instInhabitedQM31_pin3FoldProveFull)
            claims.val (i.val / 29)).val (i.val % 29)) =
        EarlyRows.mle (C ⟨i.val % 29, hl⟩) (claimPoints Native.g.shift (alpha.map MRepF) ⟨i.val / 29, hp⟩) :=
      ((ha1.trans hmle_col).trans hmle_eq).trans hcols_mle
    dsimp only [row25]
    exact hfin.trans (early_mle_congr_field _ _ field_exact_eq_54 _ _)
  · have hl : i.val - 87 < 29 := by omega
    rw [← mrepF_symm_absQM31_eq_qm31ToQ4_b3 _ (cextras (i.val - 87) hl)]
    refine congrArg MRepF.symm ?_
    rw [vextras ⟨i.val - 87, hl⟩]
    have hq4_abs : absQM31 q4 = (alpha.map MRepF).getD (10 - 2) 0 := by
      rw [hq4eq, h8v]; exact hpt_abs _ 8 (by decide)
    have hq5_abs : absQM31 q5 = (alpha.map MRepF).getD (10 - 1) 0 := by
      rw [hq5eq, h9v]; exact hpt_abs _ 9 (by decide)
    rw [hq4_abs, hq5_abs]
    rfl

/-! ## 3. `eval_message` on `QM31`, `endpoint_values`, and `endpointRecord` Equivalence -/

private theorem basis_double_qm31_spec (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ y, aspis_core.r0.basis.double
      aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField x = ok y ∧
      CanonQM31 y ∧ absQM31 y = 2 * absQM31 x * absQM31 x - 1 := by
  obtain ⟨sq, hsq, csq, esq⟩ := qm31_mul_refines x x hx hx
  obtain ⟨dbl, hdbl, cdbl, edbl⟩ := qm31_add_refines sq sq csq csq
  obtain ⟨res, hres, cres, eres⟩ := qm31_sub_refines dbl aspis_core.field.QM31.ONE cdbl qm31_one_canon
  refine ⟨res, ?_, cres, ?_⟩
  · unfold aspis_core.r0.basis.double
      aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
      aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.mul
      aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.add
      aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.sub
      aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.ONE
    simp only [hsq, hdbl, hres, bind_ok]
  · rw [eres, edbl, esq, absQM31_one]; ring

private theorem lineBasis_add_pow2_qm31 (b : Nat) :
    ∀ (j : Nat) (_ : j < 2 ^ b) (x : PTOP.Satisfier.F),
      PTOP.ProtocolRecords.lineBasis (j + 2 ^ b) x =
        PTOP.ProtocolRecords.lineBasis j x * PTOP.R2L.C.circleDouble b x := by
  induction b with
  | zero =>
    intro j hj x
    have hj0 : j = 0 := by omega
    subst hj0
    conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
    simp only [Nat.zero_add, pow_zero, one_ne_zero, ↓reduceIte, Nat.one_mod, Nat.div_eq_of_lt (by omega : 1 < 2)]
    conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
    conv_rhs => unfold PTOP.ProtocolRecords.lineBasis
    simp [PTOP.R2L.C.circleDouble]
  | succ b ih =>
    intro j hj x
    have hpos : j + 2 ^ (b + 1) ≠ 0 := by positivity
    have hmod : (j + 2 ^ (b + 1)) % 2 = j % 2 := by rw [pow_succ]; omega
    have hdiv : (j + 2 ^ (b + 1)) / 2 = j / 2 + 2 ^ b := by rw [pow_succ]; omega
    have hjdiv : j / 2 < 2 ^ b := by rw [pow_succ] at hj; omega
    conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
    simp only [hpos, ↓reduceIte, hmod, hdiv]
    rw [ih (j / 2) hjdiv (2 * x * x - 1)]
    have hcd : PTOP.R2L.C.circleDouble (b + 1) x = PTOP.R2L.C.circleDouble b (2 * x * x - 1) := by
      rw [Nat.add_comm, PTOP.R2L.C.circleDouble_add, PTOP.R2L.C.circleDouble_one]
    rw [hcd]
    by_cases hj0 : j = 0
    · subst hj0
      conv_rhs => unfold PTOP.ProtocolRecords.lineBasis
      simp [PTOP.ProtocolRecords.lineBasis]
    · conv_rhs => unfold PTOP.ProtocolRecords.lineBasis
      simp only [hj0, ↓reduceIte]
      rw [← mul_assoc]

private theorem range_next_usize_done_b3 (s e : Usize) (hle : e.val ≤ s.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
      ok (none, { start := s, «end» := e }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.cmp.impls.PartialOrdUsize.lt
  have hcmp : (decide (s.val < e.val)) = false := decide_eq_false (by omega)
  simp only [bind_ok, hcmp, Bool.false_eq_true, ↓reduceIte]

private theorem basis_values_inner_qm31_spec (platform : I1.PlatformWord64)
    (x0 : PTOP.Satisfier.F) (b : Nat) (hb : b < 9)
    (width : Usize) (hw : width.val = 2 ^ b)
    (factor : aspis_core.field.QM31)
    (hf_c : CanonQM31 factor) (hf_e : absQM31 factor = PTOP.R2L.C.circleDouble b x0) :
    ∀ (k : Nat) (s : Usize) (out : Array aspis_core.field.QM31 512#usize),
      s.val + k = 2 ^ b →
      (∀ i : Nat, i < 2 ^ b + s.val →
        CanonQM31 out.val[i]! ∧ absQM31 out.val[i]! = PTOP.ProtocolRecords.lineBasis i x0) →
      ∃ out', aspis_core.r0.basis.values_loop0_loop0
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
        { start := s, «end» := width } out width factor = ok out' ∧
        (∀ i : Nat, i < 2 ^ (b + 1) →
          CanonQM31 out'.val[i]! ∧ absQM31 out'.val[i]! = PTOP.ProtocolRecords.lineBasis i x0) := by
  have h512 : (512#usize).val = 512 := rfl
  have hpow_le : 2 ^ (b + 1) ≤ 512 := by
    have : 2 ^ (b + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  intro k
  induction k with
  | zero =>
    intro s out hsk hinv
    unfold aspis_core.r0.basis.values_loop0_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_done_b3 s width (by omega)
    have hbody : aspis_core.r0.basis.values_loop0_loop0.body
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
        width factor { start := s, «end» := width } out = ok (.done out) := by
      unfold aspis_core.r0.basis.values_loop0_loop0.body
      simp only [hnext, bind_ok]; rfl
    rw [hbody, bind_ok]
    exact ⟨out, rfl, fun i hi => hinv i (by rw [pow_succ, mul_two] at hi; omega)⟩
  | succ k ih =>
    intro s out hsk hinv
    have hs_lt : s.val < 2 ^ b := by omega
    have hnext := PTOP.R2L.X8.range_next_usize_x8 platform s width (by omega)
    obtain ⟨t, ht, hteq⟩ := array_index_ok_b3 out s (by rw [h512]; rw [pow_succ] at hpow_le; omega)
    have hinv_s := hinv s.val (by omega)
    rw [← hteq] at hinv_s
    obtain ⟨t1, ht1, ct1, et1⟩ := qm31_mul_refines t factor hinv_s.1 hf_c
    have hi_val : (Usize.wrapping_add width s).val = 2 ^ b + s.val := by
      simpa [hw] using PlatformWord.usize_wrapping_add_val width s (by rw [hw]; rw [pow_succ] at hpow_le; omega)
    obtain ⟨out1, hout1, hout1_spec⟩ := array_update_ok_b3 out (Usize.wrapping_add width s) t1
      (by rw [h512, hi_val]; rw [pow_succ] at hpow_le; omega)
    have hs1v : (Usize.wrapping_add s 1#usize).val = s.val + 1 :=
      I2.usize_succ30 platform s (by rw [pow_succ] at hpow_le; omega)
    have hbody : aspis_core.r0.basis.values_loop0_loop0.body
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
        width factor { start := s, «end» := width } out =
        ok (.cont ({ start := Usize.wrapping_add s 1#usize, «end» := width }, out1)) := by
      unfold aspis_core.r0.basis.values_loop0_loop0.body
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.mul
      rw [PTOP.R2L.S57.pair_bind_ok_s57 hnext]
      simp only [ht, ht1, hout1, lift, bind_ok]
    unfold aspis_core.r0.basis.values_loop0_loop0
    rw [loop.eq_def]; dsimp only
    rw [hbody, bind_ok]
    refine ih (Usize.wrapping_add s 1#usize) out1 (by omega) (fun i hi => ?_)
    rw [hs1v] at hi
    rw [hout1_spec i (by rw [h512]; rw [pow_succ] at hpow_le; omega), hi_val]
    split_ifs with heq
    · subst heq
      refine ⟨ct1, ?_⟩
      rw [et1, hinv_s.2, hf_e, Nat.add_comm (2 ^ b) s.val]
      exact (lineBasis_add_pow2_qm31 b s.val hs_lt x0).symm
    · exact hinv i (by omega)

private theorem basis_values_qm31_spec (platform : I1.PlatformWord64)
    (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ basis : Array aspis_core.field.QM31 512#usize,
      aspis_core.r0.basis.values 512#usize
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField x = ok basis ∧
      ∀ i : Fin 512,
        CanonQM31 basis.val[i.val]! ∧
        absQM31 basis.val[i.val]! = PTOP.ProtocolRecords.lineBasis i.val (absQM31 x) := by
  have h512 : (512#usize).val = 512 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h0v : (0#usize).val = 0 := rfl
  have houter : ∀ (rem_b b : Nat) (out : Array aspis_core.field.QM31 512#usize)
      (width : Usize) (factor : aspis_core.field.QM31),
      b + rem_b = 9 → width.val = 2 ^ b →
      CanonQM31 factor → absQM31 factor = PTOP.R2L.C.circleDouble b (absQM31 x) →
      (∀ i < 2 ^ b, CanonQM31 out.val[i]! ∧ absQM31 out.val[i]! = PTOP.ProtocolRecords.lineBasis i (absQM31 x)) →
      ∃ out', aspis_core.r0.basis.values_loop0
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField out width factor = ok out' ∧
        ∀ i : Fin 512, CanonQM31 out'.val[i.val]! ∧
          absQM31 out'.val[i.val]! = PTOP.ProtocolRecords.lineBasis i.val (absQM31 x) := by
    intro rem_b
    induction rem_b with
    | zero =>
      intro b out width factor hbr hw _ _ hinv
      have hb9 : b = 9 := by omega
      have hw512 : width.val = 512 := by rw [hw, hb9]; decide
      unfold aspis_core.r0.basis.values_loop0
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (width < 512#usize) := by intro h; change width.val < (512#usize).val at h; omega
      have hbody : aspis_core.r0.basis.values_loop0.body
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField out width factor = ok (.done out) := by
        unfold aspis_core.r0.basis.values_loop0.body; simp only [hnot, ↓reduceIte]
      rw [hbody, bind_ok]
      exact ⟨out, rfl, fun i => hinv i.val (by rw [hb9]; exact i.isLt)⟩
    | succ rem_b ih =>
      intro b out width factor hbr hw hf_c hf_e hinv
      have hb_lt : b < 9 := by omega
      have hpow_le : 2 ^ b ≤ 256 := by
        have : 2 ^ b ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega); omega
      have hlt : width < 512#usize := by change width.val < (512#usize).val; omega
      have hrem_val : (Usize.wrapping_sub 512#usize width).val = 512 - width.val := by
        simpa [h512] using PlatformWord.usize_wrapping_sub_val 512#usize width (by rw [h512]; omega)
      have hmin : core.cmp.impls.OrdUsize.min width (Usize.wrapping_sub 512#usize width) = width := by
        unfold core.cmp.impls.OrdUsize.min
        have hnot_lt : ¬ (Usize.wrapping_sub 512#usize width < width) := by
          intro h; change (Usize.wrapping_sub 512#usize width).val < width.val at h; omega
        simp [hnot_lt]
      obtain ⟨out1, hout1, hinv1⟩ :=
        basis_values_inner_qm31_spec platform (absQM31 x) b hb_lt width hw factor hf_c hf_e
          (2 ^ b) 0#usize out (by omega) (fun i hi => hinv i (by omega))
      obtain ⟨factor1, hfactor1, cf1, ef1⟩ := basis_double_qm31_spec factor hf_c
      have hw2 : (Usize.wrapping_mul width 2#usize).val = 2 ^ (b + 1) := by
        have h := PlatformWord.usize_wrapping_mul_val width 2#usize (by rw [h2v, hw]; omega)
        rw [h, hw, h2v, pow_succ]
      have hbody : aspis_core.r0.basis.values_loop0.body
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField out width factor =
          ok (.cont (out1, Usize.wrapping_mul width 2#usize, factor1)) := by
        unfold aspis_core.r0.basis.values_loop0.body
        simp only [hlt, ↓reduceIte, hmin, hout1, hfactor1, lift, bind_ok]
      unfold aspis_core.r0.basis.values_loop0
      rw [loop.eq_def]; dsimp only
      rw [hbody, bind_ok]
      apply ih (b + 1) out1 (Usize.wrapping_mul width 2#usize) factor1 (by omega) hw2 cf1
      · rw [ef1, hf_e, ← PTOP.R2L.C.circleDouble_one, ← PTOP.R2L.C.circleDouble_add]
      · exact hinv1
  unfold aspis_core.r0.basis.values
  simp only [aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.ONE, bind_ok]
  exact houter 9 0 (Array.repeat 512#usize aspis_core.field.QM31.ONE) 1#usize x (by omega)
    (by simp [h1v]) hx (by simp [PTOP.R2L.C.circleDouble])
    (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      have hval : (Array.repeat 512#usize aspis_core.field.QM31.ONE).val =
          List.replicate (512#usize).val aspis_core.field.QM31.ONE := by simp [Array.repeat]
      rw [hval, getElem!_pos _ 0 (by rw [List.length_replicate, h512]; omega), List.getElem_replicate]
      exact ⟨qm31_one_canon, by rw [absQM31_one]; unfold PTOP.ProtocolRecords.lineBasis; simp⟩)

private theorem sum_fin512_even_odd_b3 {K : Type*} [CommRing K] (f : Fin (2 * 256) → K) :
    (∑ i : Fin (2 * 256), f i) =
      (∑ j : Fin 256, f ⟨2 * j.val, by omega⟩) + (∑ j : Fin 256, f ⟨2 * j.val + 1, by omega⟩) := by
  have h1 : ∀ n : Nat, ∀ g : Nat → K,
      (∑ i ∈ Finset.range (2 * n), g i) =
      (∑ j ∈ Finset.range n, g (2 * j)) + (∑ j ∈ Finset.range n, g (2 * j + 1)) := by
    intro n; induction n with
    | zero => intro g; simp
    | succ n ih =>
      intro g
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          ih g, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have h2 : (∑ i : Fin (2 * 256), f i) =
      ∑ i ∈ Finset.range (2 * 256), if h : i < 2 * 256 then f ⟨i, h⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < 2 * 256 then f ⟨i, h⟩ else 0)]
    apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
  rw [h2, h1 256]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← Fin.sum_univ_eq_sum_range (fun j => if h : 2 * j < 2 * 256 then f ⟨2 * j, h⟩ else 0)]
    apply Finset.sum_congr rfl; intro j _
    simp [show 2 * j.val < 2 * 256 by omega]
  · rw [← Fin.sum_univ_eq_sum_range (fun j => if h : 2 * j + 1 < 2 * 256 then f ⟨2 * j + 1, h⟩ else 0)]
    apply Finset.sum_congr rfl; intro j _
    simp [show 2 * j.val + 1 < 2 * 256 by omega]

private theorem lineBasis_two_mul_b3 {K : Type*} [Field K] (j : Nat) (x : K) :
    PTOP.ProtocolRecords.lineBasis (2 * j) x = PTOP.ProtocolRecords.lineBasis j (2 * x * x - 1) := by
  by_cases hj : j = 0
  · subst hj; unfold PTOP.ProtocolRecords.lineBasis; simp
  · have h2j : 2 * j ≠ 0 := by omega
    conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
    simp [h2j]

private theorem lineBasis_two_mul_add_one_b3 {K : Type*} [Field K] (j : Nat) (x : K) :
    PTOP.ProtocolRecords.lineBasis (2 * j + 1) x =
      x * PTOP.ProtocolRecords.lineBasis j (2 * x * x - 1) := by
  have h2j : 2 * j + 1 ≠ 0 := by omega
  have hmod : (2 * j + 1) % 2 = 1 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
  simp [hmod, hdiv]

private theorem circleEval_eq_pair_sum_b3
    (qVals : Fin (4 * 256) → PTOP.Satisfier.F) (x y : PTOP.Satisfier.F) :
    (∑ i : Fin (2 * 256), qVals ⟨2 * i.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x) +
    y * (∑ i : Fin (2 * 256), qVals ⟨2 * i.val + 1, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x) =
      PTOP.ProtocolRecords.circleEval (n := 256) qVals x y := by
  have hs0 : (∑ i : Fin (2 * 256), qVals ⟨2 * i.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x) =
      (∑ j : Fin 256, qVals ⟨4 * j.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) +
      x * (∑ j : Fin 256, qVals ⟨4 * j.val + 2, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) := by
    rw [sum_fin512_even_odd_b3 (fun i : Fin (2 * 256) => qVals ⟨2 * i.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x)]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl; intro j _
      rw [lineBasis_two_mul_b3]
      have hidx : (⟨2 * (2 * j.val), by omega⟩ : Fin (4 * 256)) = ⟨4 * j.val, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hidx]
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [lineBasis_two_mul_add_one_b3]
      have hidx : (⟨2 * (2 * j.val + 1), by omega⟩ : Fin (4 * 256)) = ⟨4 * j.val + 2, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hidx]; ring
  have hs1 : (∑ i : Fin (2 * 256), qVals ⟨2 * i.val + 1, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x) =
      (∑ j : Fin 256, qVals ⟨4 * j.val + 1, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) +
      x * (∑ j : Fin 256, qVals ⟨4 * j.val + 3, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) := by
    rw [sum_fin512_even_odd_b3 (fun i : Fin (2 * 256) => qVals ⟨2 * i.val + 1, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x)]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl; intro j _
      rw [lineBasis_two_mul_b3]
      have hidx : (⟨2 * (2 * j.val) + 1, by omega⟩ : Fin (4 * 256)) = ⟨4 * j.val + 1, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hidx]
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [lineBasis_two_mul_add_one_b3]
      have hidx : (⟨2 * (2 * j.val + 1) + 1, by omega⟩ : Fin (4 * 256)) = ⟨4 * j.val + 3, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hidx]; ring
  have hsum_eq : ∀ c : Fin 4,
      (∑ j : Fin 256, qVals ⟨4 * j.val + c.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) =
      PTOP.ProtocolRecords.lineEval (n := 256) (fun j => qVals (PTOP.ProtocolRecords.wire (n := 256) j c)) (2 * x * x - 1) := by
    intro c
    unfold PTOP.ProtocolRecords.lineEval PTOP.ProtocolRecords.wire
    apply Finset.sum_congr rfl; intro j _; rfl
  rw [hs0, hs1]
  have h0' : (∑ j : Fin 256, qVals ⟨4 * j.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) =
      PTOP.ProtocolRecords.lineEval (n := 256) (fun j => qVals (PTOP.ProtocolRecords.wire (n := 256) j 0)) (2 * x * x - 1) := by
    simpa only [Fin.val_zero, Nat.add_zero] using hsum_eq 0
  have h1' : (∑ j : Fin 256, qVals ⟨4 * j.val + 1, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) =
      PTOP.ProtocolRecords.lineEval (n := 256) (fun j => qVals (PTOP.ProtocolRecords.wire (n := 256) j 1)) (2 * x * x - 1) := by
    simpa only [Fin.val_one] using hsum_eq 1
  have h2' : (∑ j : Fin 256, qVals ⟨4 * j.val + 2, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) =
      PTOP.ProtocolRecords.lineEval (n := 256) (fun j => qVals (PTOP.ProtocolRecords.wire (n := 256) j 2)) (2 * x * x - 1) := by
    simpa only [show (2 : Fin 4).val = 2 from rfl] using hsum_eq 2
  have h3' : (∑ j : Fin 256, qVals ⟨4 * j.val + 3, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) =
      PTOP.ProtocolRecords.lineEval (n := 256) (fun j => qVals (PTOP.ProtocolRecords.wire (n := 256) j 3)) (2 * x * x - 1) := by
    simpa only [show (3 : Fin 4).val = 3 from rfl] using hsum_eq 3
  rw [h0', h1', h2', h3']
  unfold PTOP.ProtocolRecords.circleEval PTOP.ProtocolRecords.circleChannels
  ring

private theorem circleEval_eq_pair_sum_range_b3
    (qVals : Fin (4 * 256) → PTOP.Satisfier.F) (x y : PTOP.Satisfier.F) :
    (∑ i ∈ Finset.range 512, (if h : 2 * i < 1024 then qVals ⟨2 * i, h⟩ else 0) * PTOP.ProtocolRecords.lineBasis i x) +
    y * (∑ i ∈ Finset.range 512, (if h : 2 * i + 1 < 1024 then qVals ⟨2 * i + 1, h⟩ else 0) * PTOP.ProtocolRecords.lineBasis i x) =
      PTOP.ProtocolRecords.circleEval (n := 256) qVals x y := by
  have hev : (∑ i ∈ Finset.range 512, (if h : 2 * i < 1024 then qVals ⟨2 * i, h⟩ else 0) * PTOP.ProtocolRecords.lineBasis i x) =
      ∑ i : Fin (2 * 256), qVals ⟨2 * i.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (if h : 2 * i < 1024 then qVals ⟨2 * i, h⟩ else 0) * PTOP.ProtocolRecords.lineBasis i x)]
    apply Finset.sum_congr rfl; intro i _; simp [show 2 * i.val < 1024 by omega]
  have hod : (∑ i ∈ Finset.range 512, (if h : 2 * i + 1 < 1024 then qVals ⟨2 * i + 1, h⟩ else 0) * PTOP.ProtocolRecords.lineBasis i x) =
      ∑ i : Fin (2 * 256), qVals ⟨2 * i.val + 1, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (if h : 2 * i + 1 < 1024 then qVals ⟨2 * i + 1, h⟩ else 0) * PTOP.ProtocolRecords.lineBasis i x)]
    apply Finset.sum_congr rfl; intro i _; simp [show 2 * i.val + 1 < 1024 by omega]
  rw [hev, hod]
  exact circleEval_eq_pair_sum_b3 qVals x y

theorem eval_message_qm31_spec (platform : I1.PlatformWord64)
    (q : Array aspis_core.field.QM31 1024#usize)
    (qVals : Fin (4 * 256) → PTOP.Satisfier.F)
    (hq_c : ∀ j : Fin 1024, CanonQM31 q.val[j.val]!)
    (hq_e : ∀ j : Fin 1024, absQM31 q.val[j.val]! = qVals j)
    (pt : aspis_core.r0.domain.Point aspis_core.field.QM31)
    (hx_c : CanonQM31 pt.x) (hy_c : CanonQM31 pt.y) :
    ∃ v, aspis_core.r0.encoder.eval_message
      aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField q pt = ok v ∧
      CanonQM31 v ∧
      absQM31 v = PTOP.ProtocolRecords.circleEval (n := 256) qVals (absQM31 pt.x) (absQM31 pt.y) := by
  have h0v : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h512 : (512#usize).val = 512 := rfl
  have h1024 : (1024#usize).val = 1024 := rfl
  obtain ⟨basis, hbasis, hb_spec⟩ := basis_values_qm31_spec platform pt.x hx_c
  let term0 (i : Nat) : PTOP.Satisfier.F :=
    (if h : 2 * i < 1024 then qVals ⟨2 * i, h⟩ else 0) * PTOP.ProtocolRecords.lineBasis i (absQM31 pt.x)
  let term1 (i : Nat) : PTOP.Satisfier.F :=
    (if h : 2 * i + 1 < 1024 then qVals ⟨2 * i + 1, h⟩ else 0) * PTOP.ProtocolRecords.lineBasis i (absQM31 pt.x)
  have hpair_loop : ∀ (k : Nat) (p0 p1 : aspis_core.field.QM31) (idx : Usize),
      idx.val + k = 512 → CanonQM31 p0 → CanonQM31 p1 →
      absQM31 p0 = ∑ i ∈ Finset.range idx.val, term0 i →
      absQM31 p1 = ∑ i ∈ Finset.range idx.val, term1 i →
      ∃ r0 r1, aspis_core.r0.encoder.eval_pair_loop
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField q basis p0 p1 idx = ok (r0, r1) ∧
        CanonQM31 r0 ∧ CanonQM31 r1 ∧
        absQM31 r0 = ∑ i ∈ Finset.range 512, term0 i ∧
        absQM31 r1 = ∑ i ∈ Finset.range 512, term1 i := by
    intro k
    induction k with
    | zero =>
      intro p0 p1 idx hik cp0 cp1 ep0 ep1
      have hi512 : idx.val = 512 := by omega
      unfold aspis_core.r0.encoder.eval_pair_loop
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (idx < 512#usize) := by intro h; change idx.val < (512#usize).val at h; omega
      have hbody : aspis_core.r0.encoder.eval_pair_loop.body
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField q basis p0 p1 idx = ok (.done (p0, p1)) := by
        unfold aspis_core.r0.encoder.eval_pair_loop.body; simp only [hnot, ↓reduceIte]
      rw [hbody, bind_ok]
      exact ⟨p0, p1, rfl, cp0, cp1, by rw [ep0, hi512], by rw [ep1, hi512]⟩
    | succ k ih =>
      intro p0 p1 idx hik cp0 cp1 ep0 ep1
      have hi_lt : idx.val < 512 := by omega
      have hlt : idx < 512#usize := by change idx.val < (512#usize).val; omega
      let iFin : Fin 512 := ⟨idx.val, hi_lt⟩
      let j0 : Fin 1024 := ⟨2 * idx.val, by omega⟩
      let j1 : Fin 1024 := ⟨2 * idx.val + 1, by omega⟩
      have hi_mul : (Usize.wrapping_mul 2#usize idx).val = 2 * idx.val := by
        simpa [h2v] using PlatformWord.usize_wrapping_mul_val 2#usize idx (by rw [h2v]; omega)
      have hi_add : (Usize.wrapping_add (Usize.wrapping_mul 2#usize idx) 1#usize).val = 2 * idx.val + 1 := by
        simpa [hi_mul] using PlatformWord.usize_wrapping_add_one (Usize.wrapping_mul 2#usize idx) (by rw [hi_mul]; omega)
      obtain ⟨b_el, hb_el, hb_eq⟩ := array_index_ok_b3 basis idx (by rw [h512]; exact hi_lt)
      obtain ⟨q0, hq0, hq0_eq⟩ := array_index_ok_b3 q (Usize.wrapping_mul 2#usize idx) (by rw [h1024, hi_mul]; omega)
      obtain ⟨q1, hq1, hq1_eq⟩ := array_index_ok_b3 q (Usize.wrapping_add (Usize.wrapping_mul 2#usize idx) 1#usize)
        (by rw [h1024, hi_add]; omega)
      have cb : CanonQM31 b_el := by rw [hb_eq]; exact (hb_spec iFin).1
      have eb : absQM31 b_el = PTOP.ProtocolRecords.lineBasis idx.val (absQM31 pt.x) := by
        rw [hb_eq]; exact (hb_spec iFin).2
      have cq0 : CanonQM31 q0 := by rw [hq0_eq, hi_mul]; exact hq_c j0
      have eq0 : absQM31 q0 = qVals j0 := by rw [hq0_eq, hi_mul]; exact hq_e j0
      have cq1 : CanonQM31 q1 := by rw [hq1_eq, hi_add]; exact hq_c j1
      have eq1 : absQM31 q1 = qVals j1 := by rw [hq1_eq, hi_add]; exact hq_e j1
      obtain ⟨m0, hm0, cm0, em0⟩ := qm31_mul_refines q0 b_el cq0 cb
      obtain ⟨n0, hn0, cn0, en0⟩ := qm31_add_refines p0 m0 cp0 cm0
      obtain ⟨m1, hm1, cm1, em1⟩ := qm31_mul_refines q1 b_el cq1 cb
      obtain ⟨n1, hn1, cn1, en1⟩ := qm31_add_refines p1 m1 cp1 cm1
      have hi1 : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
        PlatformWord.usize_wrapping_add_one idx (by omega)
      have hbody : aspis_core.r0.encoder.eval_pair_loop.body
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField q basis p0 p1 idx =
          ok (.cont (n0, n1, Usize.wrapping_add idx 1#usize)) := by
        unfold aspis_core.r0.encoder.eval_pair_loop.body
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.mul
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.add
        simp only [hlt, ↓reduceIte, hb_el, hq0, hq1, hm0, hn0, hm1, hn1, lift, bind_ok]
      unfold aspis_core.r0.encoder.eval_pair_loop
      rw [loop.eq_def]; dsimp only
      rw [hbody, bind_ok]
      apply ih n0 n1 (Usize.wrapping_add idx 1#usize) (by omega) cn0 cn1
      · rw [en0, ep0, em0, eq0, eb, hi1, Finset.sum_range_succ]
        congr 1; simp only [term0, show 2 * idx.val < 1024 by omega, ↓reduceDIte]; rfl
      · rw [en1, ep1, em1, eq1, eb, hi1, Finset.sum_range_succ]
        congr 1; simp only [term1, show 2 * idx.val + 1 < 1024 by omega, ↓reduceDIte]; rfl
  obtain ⟨r0, r1, hpair, cr0, cr1, er0, er1⟩ :=
    hpair_loop 512 aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO 0#usize (by omega)
      PVQM31.qm31_zero_canon PVQM31.qm31_zero_canon
      (by rw [absQM31_zero, h0v, Finset.sum_range_zero])
      (by rw [absQM31_zero, h0v, Finset.sum_range_zero])
  obtain ⟨yr1, hyr1, cyr1, eyr1⟩ := qm31_mul_refines pt.y r1 hy_c cr1
  obtain ⟨res, hres, cres, eres⟩ := qm31_add_refines r0 yr1 cr0 cyr1
  have hpair_fn : aspis_core.r0.encoder.eval_pair
      aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField q pt.x = ok (r0, r1) := by
    unfold aspis_core.r0.encoder.eval_pair
    rw [hbasis, bind_ok]
    simp only [aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.ZERO, bind_ok, hpair]
  refine ⟨res, ?_, cres, ?_⟩
  · unfold aspis_core.r0.encoder.eval_message
    rw [hpair_fn, bind_ok]
    change (do let t ← pt.y.mul r1; r0.add t) = ok res
    rw [hyr1, bind_ok, hres]
  · have hsum_ce := circleEval_eq_pair_sum_range_b3 qVals (absQM31 pt.x) (absQM31 pt.y)
    have hadd_eq : ∀ a b : PTOP.Satisfier.F,
        @HAdd.hAdd AspisV8R15.ExactTowerBase.QM31Exact AspisV8R15.ExactTowerBase.QM31Exact
          AspisV8R15.ExactTowerBase.QM31Exact _ a b = a + b := fun _ _ => rfl
    have hmul_eq : ∀ a b : PTOP.Satisfier.F,
        @HMul.hMul AspisV8R15.ExactTowerBase.QM31Exact AspisV8R15.ExactTowerBase.QM31Exact
          AspisV8R15.ExactTowerBase.QM31Exact _ a b = a * b := fun _ _ => rfl
    rw [eres, eyr1, hadd_eq, hmul_eq, er0, er1, ← hsum_ce]

private theorem circleEval_eq_circleL_b3 (x y : PTOP.Satisfier.F) (c : Fin (4 * 256) → PTOP.Satisfier.F) :
    PTOP.ProtocolRecords.circleEval (n := 256) c x y = circleL x y c := rfl

attribute [local irreducible] PTOP.ProtocolRecords.circleEval

theorem endpoint_values_spec (platform : I1.PlatformWord64)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (C : Columns PTOP.Satisfier.F 10)
    (hcols_len : ∀ l < 29, (columns.val[l]!).val.length = 1024)
    (hcols_can : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (hcols_val : ∀ (l : Fin 29) (r : Fin 1024),
      absQM31 (columns.val[l.val]!).val[r.val]! = C l (TracePhysP.physEquiv r))
    (z : aspis_core.r0.domain.Point aspis_core.field.QM31)
    (czx : CanonQM31 z.x) (czy : CanonQM31 z.y) :
    ∃ endpoint, host_semantic.endpoint_values columns .S2 z = ok endpoint ∧
      ∀ l : Fin 29, ∃ q, CanonQM31 q ∧
        endpoint.val[l.val]! = { c0 := q, c1 := aspis_core.field.QM31.ZERO } ∧
        absQM31 q = circleL (absQM31 z.x) (absQM31 z.y) (coefficient Native.g.order (C l)) := by
  have h29 : (29#usize).val = 29 := rfl
  have h0v : (0#usize).val = 0 := rfl
  let EpOk (l : Fin 29) (w : aspis_core.field.wide_exact.WideExact) : Prop :=
    ∃ q, CanonQM31 q ∧ w = { c0 := q, c1 := aspis_core.field.QM31.ZERO } ∧
      absQM31 q = circleL (absQM31 z.x) (absQM31 z.y) (coefficient Native.g.order (C l))
  have hloop : ∀ (k : Nat) (out : Array aspis_core.field.wide_exact.WideExact 29#usize) (l : Usize),
      l.val + k = 29 →
      (∀ (j : Fin 29), j.val < l.val → EpOk j out.val[j.val]!) →
      ∃ out', host_semantic.endpoint_values_loop columns .S2 z out l = ok out' ∧
        ∀ j : Fin 29, EpOk j out'.val[j.val]! := by
    intro k
    induction k with
    | zero =>
      intro out l hl hinv
      unfold host_semantic.endpoint_values_loop
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (l < 29#usize) := by intro hc; change l.val < (29#usize).val at hc; omega
      have hbody : host_semantic.endpoint_values_loop.body columns .S2 z out l = ok (.done out) := by
        unfold host_semantic.endpoint_values_loop.body; simp only [hnot, ↓reduceIte]
      rw [hbody, bind_ok]
      exact ⟨out, rfl, fun j => hinv j (by omega)⟩
    | succ k ih =>
      intro out l hl hinv
      unfold host_semantic.endpoint_values_loop
      rw [loop.eq_def]; dsimp only
      have hlt : l < 29#usize := by change l.val < (29#usize).val; omega
      have hl29 : l.val < 29 := by omega
      let lFin : Fin 29 := ⟨l.val, hl29⟩
      obtain ⟨v, hv, hveq⟩ := array_index_ok_b3 columns l (by rw [h29]; exact hl29)
      have hv_len : v.val.length = 1024 := by rw [hveq]; exact hcols_len l.val hl29
      have hv_can : ∀ x ∈ v.val, CanonQM31 x := by rw [hveq]; exact hcols_can l.val hl29
      have hv_val : ∀ r : Fin 1024, absQM31 v.val[r.val]! = C lFin (TracePhysP.physEquiv r) := by
        intro r; rw [hveq]; exact hcols_val lFin r
      obtain ⟨r, rows, coeffs, htry, hunw, hcoeffs, hcoeffs_idx, _, hcoeffs_spec⟩ :=
        column_vec_to_s2_coeffs_spec platform v (C lFin) hv_len hv_can hv_val
      obtain ⟨q, hq, cq, eq_circ⟩ := eval_message_qm31_spec platform coeffs
        (coefficient Native.g.order (C lFin)) (fun j => hcoeffs_idx j.val j.isLt)
        hcoeffs_spec z czx czy
      have hwe := Pin3Con.wide_exact_from_qm31_canon q cq
      obtain ⟨out1, hout1, hout1_spec⟩ := array_update_ok_b3 out l
        { c0 := q, c1 := aspis_core.field.QM31.ZERO } (by rw [h29]; exact hl29)
      have hl1 : (Usize.wrapping_add l 1#usize).val = l.val + 1 := I2.usize_succ30 platform l (by omega)
      have hbody : host_semantic.endpoint_values_loop.body columns .S2 z out l =
          ok (.cont (out1, Usize.wrapping_add l 1#usize)) := by
        unfold host_semantic.endpoint_values_loop.body
        simp only [hlt, ↓reduceIte, hv, htry, hunw, hcoeffs, hq, hwe, hout1, lift, bind_ok]
      rw [hbody, bind_ok]
      refine ih out1 (Usize.wrapping_add l 1#usize) (by omega) (fun j hj => ?_)
      rw [hout1_spec j.val (by rw [h29]; exact j.isLt)]
      split_ifs with heq
      · have hjf : j = lFin := Fin.ext heq
        rw [hjf]
        exact ⟨q, cq, rfl, eq_circ.trans (circleEval_eq_circleL_b3 _ _ _)⟩
      · exact hinv j (by omega)
  unfold host_semantic.endpoint_values
  let we0 : aspis_core.field.wide_exact.WideExact :=
    { c0 := aspis_core.field.QM31.ZERO, c1 := aspis_core.field.QM31.ZERO }
  have hdef : aspis_core.field.wide_exact.WideExact.Insts.CoreDefaultDefault.default = ok we0 := by
    unfold aspis_core.field.wide_exact.WideExact.Insts.CoreDefaultDefault.default
      aspis_core.field.QM31.Insts.CoreDefaultDefault.default
      aspis_core.field.CM31.Insts.CoreDefaultDefault.default
      aspis_core.field.M31.Insts.CoreDefaultDefault.default
    simp only [we0, aspis_core.field.QM31.ZERO, bind_ok]
    rfl
  rw [hdef, bind_ok]
  dsimp only
  exact hloop 29 (Array.repeat 29#usize we0) 0#usize (by omega) (fun j hj => by omega)

theorem s57Arith4_endpointRecord_eq (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (columns : I3.QColumns) (dc : Array aspis_core.field.QM31 1024#usize)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (C : Columns PTOP.Satisfier.F 10)
    (hcols_len : ∀ l < 29, (columns.val[l]!).val.length = 1024)
    (hcols_can : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (hcols_val : ∀ (l : Fin 29) (r : Fin 1024),
      absQM31 (columns.val[l.val]!).val[r.val]! = C l (TracePhysP.physEquiv r))
    (z0 : Circle4) :
    (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).endpointRecord
        (columns, dc, c, eta) z0 =
      fun l : Fin 29 => MRepF.symm (circleL (MRepF z0.1) (MRepF z0.2) (coefficient Native.g.order (C l))) := by
  let z : aspis_core.r0.domain.Point aspis_core.field.QM31 := { x := q4ToQM31 z0.1, y := q4ToQM31 z0.2 }
  obtain ⟨ep, hep_ok, hep_at⟩ := endpoint_values_spec platform columns C hcols_len hcols_can hcols_val
    z (q4ToQM31_canon z0.1) (q4ToQM31_canon z0.2)
  have hs57 : (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).endpointRecord
      (columns, dc, c, eta) z0 = fun l => wideExactToQ4 ep.val[l.val]! := by
    unfold s57Arith4
    dsimp only
    have hex : ∃ e, host_semantic.endpoint_values columns .S2 z = ok e := ⟨ep, hep_ok⟩
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = ep := Result.ok_injective ((Classical.choose_spec hex).symm.trans hep_ok)
    rw [hch]
  rw [hs57]
  funext l
  obtain ⟨q, cq, hq_eq, hq_val⟩ := hep_at l
  rw [hq_eq, wideExactToQ4_of_c0, ← mrepF_symm_absQM31_eq_qm31ToQ4_b3 q cq, hq_val,
    absQM31_q4ToQM31_eq_mrepF_b3 z0.1, absQM31_q4ToQM31_eq_mrepF_b3 z0.2]

/-! ## 4. Complete Stage 7 Suffix Congruence (`s57_suffixCode4_eq_model_allSlots`) -/

private theorem wireEval_exact_eq_54 (w : Wire PTOP.Satisfier.F) (x : PTOP.Satisfier.F) :
    @wireEval PTOP.Satisfier.F
      (@QuadraticAlgebra.instField _
        (@QuadraticAlgebra.instField _
          (@ZMod.instField _ AspisV8R15.ExactTowerBase.m31PrimeFact)
          _ _ AspisV8R15.ExactTowerBase.cm31Rootless)
        _ _ AspisV8R15.ExactTowerBase.qm31Rootless) w x =
    @wireEval PTOP.Satisfier.F
      (@QuadraticAlgebra.instField _
        (@QuadraticAlgebra.instField _
          (@ZMod.instField _ FieldInstance54.m31PrimeFact)
          _ _ FieldInstance54.cm31Rootless)
        _ _ FieldInstance54.qm31Rootless) w x := by
  rw [field_exact_eq_54]

/-- **Complete Stage 7 Callback & Suffix Congruence (`s57_suffixCode4_eq_model_allSlots`)**:
For any canonical 29-column table `columns` aligned with `C := columnsAt23 ... m.semantic.helper`
and `dc` aligned with `extraCoefficients Native.g.order Native.g.first (C 28)`,
`eval H (suffixCode4 (s57Arith4 ...) (columns, dc, c, eta) sem x p)` equals
`eval H (suffixCode4 (liftArith421 (arithmetic423 ... realModelEarlyGuard)) (C, sem) sem x p)`
across EVERY branch: boundary refusal, round-9 `extraMask` refusal, terminal refusal,
`equalCirclePoints` refusal, and honest acceptance. -/
theorem s57_suffixCode4_eq_model_allSlots (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (raw : PTOP.SpecAttempt.Public PTOP.Satisfier.F PTOP.Satisfier.E
      (SemanticChallenges22 PTOP.Satisfier.F) 10 64 22)
    (layout : TraceLayoutObligation23 modelPivot (Compile.publicTemplate raw)
      (TraceModelP.elig modelPivot (Compile.publicTemplate raw)) (TraceModelP.depR modelPivot (Compile.publicTemplate raw)))
    (pre : Columns PTOP.Satisfier.F 10) (index : Nat) (variant : R0P.Variant)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (columns : I3.QColumns) (dc : Array aspis_core.field.QM31 1024#usize)
    (C : Columns PTOP.Satisfier.F 10) (sem : Semantic.Success)
    (hnc_len : ∀ l < 16, (noised_c1.c1[l]!).val.length = 1024)
    (hnc_can : ∀ l < 16, ∀ r < 1024, CanonM31 (noised_c1.c1[l]!).val[r]!)
    (hmo_len : ∀ c < 10, (mask_only[c]!).val.length = 1024)
    (hmo_can : ∀ c < 10, ∀ r < 1024, CanonM31 (mask_only[c]!).val[r]!)
    (hg_can : ∀ r < 1024, CanonQM31 g_arr.val[r]!)
    (hd_can : ∀ r < 1024, CanonQM31 d_arr.val[r]!)
    (hnc_m : ∀ (l : Fin 16) (r : Fin 1024),
      (((noised_c1.c1[l.val]!).val[r.val]!.val : Nat) : PTOP.Satisfier.F) =
        C ⟨l.val, by omega⟩ (TracePhysP.physEquiv r))
    (hmo_m : ∀ (c : Fin 10) (r : Fin 1024),
      (((mask_only[c.val]!).val[r.val]!.val : Nat) : PTOP.Satisfier.F) =
        C ⟨16 + c.val, by omega⟩ (TracePhysP.physEquiv r))
    (hg_m : ∀ r : Fin 1024, absQM31 g_arr.val[r.val]! = C 27 (TracePhysP.physEquiv r))
    (hd_m : ∀ r : Fin 1024, absQM31 d_arr.val[r.val]! = C 28 (TracePhysP.physEquiv r))
    (hcols_shape : Pin3Fold.ColumnShape columns)
    (hcols_can : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (hcols_val : ∀ (l : Fin 29) (r : Fin 1024),
      absQM31 (columns.val[l.val]!).val[r.val]! = C l (TracePhysP.physEquiv r))
    (hdc_val : ∀ k : Fin 56,
      absQM31 dc.val[k.val]! = extraCoefficients Native.g.order Native.g.first (C 28) k)
    (hcomp : Pin3Redo.ComposeSpecAt realComposeInst
      (I3.publicOf32 payment compiled, s57ChallengesOf sem, q4ToQM31 (sem.later.getD 12 Semantic.zero), dc)
      (Pin3Redo.hostEvalCompose (Compile.semanticView (I3.publicOf32 payment compiled))
        (s57ChallengesOf sem) (q4ToQM31 (sem.later.getD 12 Semantic.zero)) dc))
    (hinterp : interpolate23 (Compile.publicTemplate raw) MRepF = interpolate23 Native.g MRepF)
    (x : Public) (H : Hash) (p : JointCall SRun) :
    let sp := Compile.semanticView (I3.publicOf32 payment compiled)
    let term := I3.terminal40 (I3.terminalTransport42 PTOP.Satisfier.base (I3.canonicalEmbedding42 PTOP.Satisfier.base)) sp
    eval H (suffixCode4 (s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr)
      (columns, dc, s57ChallengesOf sem, q4ToQM31 (sem.later.getD 12 Semantic.zero)) sem x p) =
    eval H (suffixCode4
      (liftArith421 (arithmetic423 modelPivot (Compile.publicTemplate raw) PTOP.Satisfier.base layout
        PTOP.Satisfier.words PTOP.Satisfier.tower MRepF pre index variant term realModelEarlyGuard))
      (C, restrictSemantic21 sem) sem x p) := by
  intro sp term
  apply suffixCode4_congr
  · -- initial
    change s57MaskSumOfHs noised_c1 mask_only d_arr g_arr sem.helper =
      MRepF.symm (row14 Native.g.w (extraCoefficients Native.g.order Native.g.first) C)
    exact s57MaskSumOfHs_eq_row14 platform noised_c1 mask_only d_arr g_arr
      hnc_len
      (fun l hl r hr => by
        rw [list_getElem!_irrel_any_b3 (noised_c1.c1[l]!).val r (by rw [hnc_len l hl]; exact hr) _
          I3SumProducts.instInhabitedRustM31_i3SumProductsFullCorrespondence]
        exact hnc_can l hl r hr)
      hmo_len
      (fun c hc r hr => by
        rw [list_getElem!_irrel_any_b3 (mask_only[c]!).val r (by rw [hmo_len c hc]; exact hr) _
          I3SumProducts.instInhabitedRustM31_i3SumProductsFullCorrespondence]
        exact hmo_can c hc r hr)
      hg_can hd_can C
      (fun l r => by
        rw [list_getElem!_irrel_any_b3 (noised_c1.c1[l.val]!).val r.val (by rw [hnc_len l.val l.isLt]; exact r.isLt) _
          I3SumProducts.instInhabitedRustM31_i3SumProductsFullCorrespondence]
        exact hnc_m l r)
      (fun c r => by
        rw [list_getElem!_irrel_any_b3 (mask_only[c.val]!).val r.val (by rw [hmo_len c.val c.isLt]; exact r.isLt) _
          I3SumProducts.instInhabitedRustM31_i3SumProductsFullCorrespondence]
        exact hmo_m c r)
      hg_m hd_m sem.helper
  · -- roundValues
    intro alpha r hr hlen
    exact s57Arith4_roundValues_eq payment compiled noised_c1 mask_only d_arr g_arr
      columns dc C sem hcols_shape hcols_val hdc_val alpha r hr hlen
  · -- interpolate
    intro v
    exact (s57Arith4_interpolate_eq platform payment compiled noised_c1 mask_only d_arr g_arr v).trans
      (congrFun hinterp v).symm
  · -- boundaryOk
    intro v running
    rw [s57Arith4_boundaryOk_eq]
    dsimp only [liftArith421, arithmetic423]
    apply decide_eq_decide.mpr
    rw [wireEval_exact_eq_54, wireEval_exact_eq_54]
  · -- evalPolynomial
    intro v z
    rw [s57Arith4_evalPolynomial_eq platform payment compiled noised_c1 mask_only d_arr g_arr v z,
      wireEval_exact_eq_54]
    rfl
  · -- terminalOk
    intro alpha running hlen
    rw [s57Arith4_terminalOk_eq platform payment compiled noised_c1 mask_only d_arr g_arr
      columns dc C sem hcols_shape hcols_can hcols_val hdc_val hcomp alpha hlen running]
    exact decide_eq_decide.mpr Iff.rfl
  · -- extraMaskOk
    intro r alpha _ _
    rfl
  · -- claimsRecord
    intro alpha hlen
    exact s57Arith4_claimsRecord_eq platform payment compiled noised_c1 mask_only d_arr g_arr
      columns dc (s57ChallengesOf sem) (q4ToQM31 (sem.later.getD 12 Semantic.zero)) C
      hcols_shape hcols_can hcols_val alpha hlen
  · -- endpointRecord
    intro z0
    exact s57Arith4_endpointRecord_eq platform payment compiled noised_c1 mask_only d_arr g_arr
      columns dc (s57ChallengesOf sem) (q4ToQM31 (sem.later.getD 12 Semantic.zero)) C
      hcols_shape hcols_can hcols_val z0
  · -- encodeRound
    intro v
    exact s57Arith4_encodeRound_eq platform payment compiled noised_c1 mask_only d_arr g_arr v
  · -- encodeClaims
    intro v
    exact s57Arith4_encodeClaims_eq platform payment compiled noised_c1 mask_only d_arr g_arr v
  · -- encodeEndpoint
    intro v
    exact s57Arith4_encodeEndpoint_eq platform payment compiled noised_c1 mask_only d_arr g_arr v

#print axioms column_extras_spec
#print axioms before_z0_values_spec
#print axioms s57Arith4_claimsRecord_eq
#print axioms eval_message_qm31_spec
#print axioms endpoint_values_spec
#print axioms s57Arith4_endpointRecord_eq
#print axioms s57_suffixCode4_eq_model_allSlots

end PTOP.R2L.Repair
end
