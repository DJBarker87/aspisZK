import PlatformWord
import R2LS57ModelDef
import R2LX8EvalMain
import R2LX8ProgTranscriptSalts

/-!
# Stage 5–6 Commitment Encoding Totality & C2 Locality (`R2LS57EncodeCore`)

Proves totality and exact invariants for:
1. `transport.Variant.coefficients .S2` (polymorphic, preserving any pointwise predicate `P`).
2. `host_commitment.EncodingDomain.evaluate` and `EncodingDomain.encode` at `M31` and `QM31`
   under `DomainLevelsOk`, `domain.xy.val.length = 2 ^ 18`, `GuardLibraryRows2`, and
   `Stage57AllocationRequirements`.
3. `host_commitment.commitment_lanes` (`.C1` and `.C2`) and `host_commitment.encode_lanes`
   (including C2 lane-locality: on `[26, 27]`, `encode_lanes` depends only on lanes 26 and 27).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis Pin3Con
open PTOP.R2L PTOP.R2L.C PTOP.R2L.X8

abbrev WideLane := Array aspis_core.field.wide_exact.WideExact 1024#usize

local instance : Inhabited aspis_core.field.M31 := ⟨aspis_core.field.M31.ZERO⟩
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited WideLane :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited host_commitment.Word :=
  ⟨host_commitment.Word.Base (alloc.vec.Vec.new aspis_core.field.M31)⟩

/-! ## 1. Allocation helpers from `GuardLibraryRows2` + `Stage57AllocationRequirements` -/

theorem try_reserve_exact_of_s57 {T : Type}
    (R : GuardLibraryRows2)
    (havail : NativeAllocationSuccess Stage57AllocationRequirements)
    (n : Usize)
    (hreq : Stage57AllocationRequirements.tryReserveExact T alloc.alloc.Global (alloc.vec.Vec.new T) n) :
    ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global (alloc.vec.Vec.new T) n =
      ok (.Ok (), out) ∧ out.val = [] := by
  obtain ⟨out, hout⟩ := havail.tryReserveExact T alloc.alloc.Global (alloc.vec.Vec.new T) n hreq
  have hval := R.tryReserveContents T alloc.alloc.Global (alloc.vec.Vec.new T) out n (.Ok ()) hout
  exact ⟨out, hout, by simpa [alloc.vec.Vec.new] using hval⟩

/-! ## 2. Polymorphic `transport.Variant.coefficients .S2` totality & preservation -/

theorem variant_s2_coefficients_total_gen (platform : I1.PlatformWord64)
    {T : Type} [Inhabited T] (copyInst : core.marker.Copy T)
    (rows : Array T 1024#usize) (P : T → Prop)
    (hP : ∀ i, i < 1024 → P rows.val[i]!) :
    ∃ res, transport.Variant.coefficients copyInst .S2 rows = ok res ∧
      ∀ j, j < 1024 → P res.val[j]! := by
  have h1024 : (1024#usize).val = 1024 := rfl
  unfold transport.Variant.coefficients
  have hspec := core.array.from_fn.spec 1024#usize
    (transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT copyInst)
    (rows, transport.Variant.S2)
    (fun _ g => g = (rows, transport.Variant.S2))
    (fun _ x => P x)
    rfl
    (by
      intro i g hi hg
      subst hg
      obtain ⟨r, hr, hr1024⟩ := variant_s2_row_total platform i
      have hrlen : r.val < rows.val.length := by rw [rows.property, h1024]; exact hr1024
      have hv : Array.index_usize rows r = ok (rows.val[r.val]'hrlen) := by
        simp [Array.index_usize, List.getElem?_eq_getElem hrlen]
      show WP.spec (do
        let r' ← transport.Variant.row transport.Variant.S2 i
        let v' ← rows.index_usize r'
        ok (v', (rows, transport.Variant.S2))) _
      simp only [hr, hv, bind_ok]
      have hPr : P (rows.val[r.val]'hrlen) := by
        simpa [getElem!_pos rows.val r.val hrlen] using hP r.val hr1024
      exact (WP.spec_ok _).mpr ⟨hPr, rfl⟩)
  obtain ⟨arr, harr, hpred⟩ := wp_ok_of_spec_x8 hspec
  refine ⟨arr, harr, fun j hj => ?_⟩
  have hjlen : j < arr.val.length := by rw [arr.property, h1024]; exact hj
  rw [getElem!_pos arr.val j hjlen]
  exact hpred j hjlen

theorem variant_s2_coefficients_canon (platform : I1.PlatformWord64)
    (d_arr : Array aspis_core.field.QM31 1024#usize)
    (hd : ∀ r, r < 1024 → PVQM31.CanonQM31 d_arr.val[r]!) :
    ∃ dc, transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy .S2 d_arr = ok dc ∧
      ∀ q ∈ dc.val, PVQM31.CanonQM31 q := by
  have h1024 : (1024#usize).val = 1024 := rfl
  obtain ⟨dc, hdc, hP⟩ := variant_s2_coefficients_total_gen platform
    aspis_core.field.QM31.Insts.CoreMarkerCopy d_arr PVQM31.CanonQM31 hd
  refine ⟨dc, hdc, fun q hq => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  have hj1024 : j < 1024 := by have := dc.property; omega
  rw [← getElem!_pos dc.val j hj]
  exact hP j hj1024

/-! ## 3. Polymorphic `CodeField` totality for `EncodingDomain.evaluate` and `EncodingDomain.encode` -/

structure CodeFieldTotal {T : Type} (inst : aspis_core.r0.scalar.CodeField T) : Prop where
  clone_eq : ∀ x : T, inst.coremarkerCopyInst.cloneInst.clone x = ok x
  zero_total : ∃ z, inst.ZERO = ok z
  from_m31_total : ∀ m : aspis_core.field.M31, ∃ y, inst.from_m31 m = ok y
  add_total : ∀ a b : T, ∃ y, inst.add a b = ok y
  sub_total : ∀ a b : T, ∃ y, inst.sub a b = ok y
  mul_total : ∀ a b : T, ∃ y, inst.mul a b = ok y

theorem codeFieldTotal_m31 :
    CodeFieldTotal aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField where
  clone_eq := fun _ => rfl
  zero_total := ⟨aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.ZERO, rfl⟩
  from_m31_total := fun m => by
    change ∃ y, aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31 m = ok y
    unfold aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    have hrem : ∃ r : U32, m % aspis_core.field.P = ok r := by simp [HMod.hMod, UScalar.rem]
    obtain ⟨r, hr⟩ := hrem
    exact ⟨r, by simp [hr]⟩
  add_total := fun a b => m31_add_total a b
  sub_total := fun a b => m31_sub_total a b
  mul_total := fun a b => m31_mul_total a b

theorem codeFieldTotal_qm31 :
    CodeFieldTotal aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField where
  clone_eq := fun _ => rfl
  zero_total := ⟨aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.ZERO, rfl⟩
  from_m31_total := fun m => by
    change ∃ y, aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31 m = ok y
    unfold aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
      aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
      aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
      aspis_core.field.QM31.from_cm31 aspis_core.field.CM31.from_m31
    have hrem : ∃ r : U32, m % aspis_core.field.P = ok r := by simp [HMod.hMod, UScalar.rem]
    obtain ⟨r, hr⟩ := hrem
    exact ⟨{ c0 := { a := r, b := aspis_core.field.M31.ZERO }, c1 := aspis_core.field.CM31.ZERO },
      by simp [hr]⟩
  add_total := fun a b => qm31_add_total a b
  sub_total := fun a b => qm31_sub_total a b
  mul_total := fun a b => qm31_mul_total a b

private theorem slice_update_ok_s57 {α : Type} (s : Slice α) (i : Usize) (v : α)
    (hi : i.val < s.val.length) :
    ∃ s', Slice.update s i v = ok s' ∧ s'.val.length = s.val.length := by
  simp [Slice.update, hi]

private theorem merge_evaluations_loop_total_gen (platform : I1.PlatformWord64)
    {T : Type} (inst : aspis_core.r0.scalar.CodeField T) (htot : CodeFieldTotal inst)
    (nodes : Slice aspis_core.field.M31)
    (a b : Slice T)
    (hnodes : nodes.val.length ≤ 262144)
    (ha_len : nodes.val.length = 2 * a.val.length)
    (hb_len : nodes.val.length = 2 * b.val.length) :
    ∀ (k : Nat) (out : Slice T) (j : Usize),
      out.val.length = nodes.val.length →
      j.val + k = nodes.val.length →
      ∃ out', host_commitment.merge_evaluations_loop inst nodes a b out j = ok out' ∧
        out'.val.length = nodes.val.length := by
  intro k
  induction k with
  | zero =>
    intro out j hout hj
    unfold host_commitment.merge_evaluations_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (j < Slice.len nodes) := by intro h; change j.val < nodes.val.length at h; omega
    have hbody : host_commitment.merge_evaluations_loop.body inst nodes a b out j = ok (.done out) := by
      unfold host_commitment.merge_evaluations_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨out, rfl, hout⟩
  | succ k ih =>
    intro out j hout hj
    have h2v : (2#usize).val = 2 := rfl
    unfold host_commitment.merge_evaluations_loop
    rw [loop.eq_def]; dsimp only
    have hlt : j < Slice.len nodes := by change j.val < nodes.val.length; omega
    obtain ⟨i1, hi1_div, hi1v⟩ := UScalar.div_spec (x := j) (y := 2#usize) (by omega)
    have hi1_lt_a : i1.val < a.val.length := by rw [hi1v, h2v]; omega
    have hi1_lt_b : i1.val < b.val.length := by rw [hi1v, h2v]; omega
    obtain ⟨t, ht⟩ := slice_index_ok_x8 a i1 hi1_lt_a
    obtain ⟨m, hm⟩ := slice_index_ok_x8 nodes j (by omega)
    obtain ⟨t1, ht1⟩ := htot.from_m31_total m
    obtain ⟨t2, ht2⟩ := slice_index_ok_x8 b i1 hi1_lt_b
    obtain ⟨t3, ht3⟩ := htot.mul_total t1 t2
    obtain ⟨t4, ht4⟩ := htot.add_total t t3
    obtain ⟨s, hs, hslen⟩ := slice_update_ok_s57 out j t4 (by omega)
    have hj1v : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_wrapping_add_one_x8 platform j (by omega)
    have hbody : host_commitment.merge_evaluations_loop.body inst nodes a b out j =
        ok (.cont (s, Usize.wrapping_add j 1#usize)) := by
      unfold host_commitment.merge_evaluations_loop.body
      simp only [hlt, ↓reduceIte, hi1_div, ht, hm, ht1, ht2, ht3, ht4, hs, lift, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih s (Usize.wrapping_add j 1#usize) (by rw [hslen, hout]) (by rw [hj1v]; omega)

theorem deref_mut_bind_s57 {T R : Type} (v : alloc.vec.Vec T)
    (k : Slice T → (Slice T → alloc.vec.Vec T) → Result R) :
    (do let (s, back) ← lift (alloc.vec.Vec.deref_mut v); k s back) =
    k v.slice (fun s => { slice := s }) := by
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_eq, bind_ok]; rfl

theorem lift_bind_s57 {A R : Type} (x : A) (k : A → Result R) :
    (do let y ← lift x; k y) = k x := by
  simp only [lift, bind_tc_eq, bind_ok]

theorem pair_bind_ok_s57 {A B R : Type} {m : Result (A × B)} {a : A} {b : B}
    (hm : m = ok (a, b)) (k : A → B → Result R) :
    (do let (x, y) ← m; k x y) = k a b := by
  rw [hm]; simp only [bind_tc_eq, bind_ok]; rfl

private theorem encoding_domain_evaluate_ind_gen (platform : I1.PlatformWord64)
    {T : Type} (inst : aspis_core.r0.scalar.CodeField T) (htot : CodeFieldTotal inst)
    (domain : host_commitment.EncodingDomain) (hdom : DomainLevelsOk domain)
    (htry : ∀ (n : Usize), n.val ≤ 262144 →
      ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new T) n = ok (.Ok (), out) ∧ out.val = []) :
    ∀ (k : Nat), k ≤ 8 →
      ∀ (coeffs : Slice T) (depth : Usize),
        depth.val + k = 8 →
        coeffs.val.length = 2 ^ k →
        ∃ val, host_commitment.EncodingDomain.evaluate inst domain coeffs depth = ok (.Ok val) ∧
          val.val.length = 2 ^ (18 - depth.val) := by
  intro k
  induction k with
  | zero =>
    intro _ coeffs depth hdepth hclen
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have hd_lt : depth.val < domain.levels.slice.val.length := by
      change depth.val < domain.levels.val.length; have := hdom.1; omega
    have hv_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec aspis_core.field.M31)) domain.levels depth =
        ok (domain.levels.slice.val[depth.val]'hd_lt) := by
      simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
        Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hd_lt]
    let v := domain.levels.slice.val[depth.val]'hd_lt
    have hvlen : v.val.length = 2 ^ (18 - depth.val) := hdom.level_len depth.val (by omega)
    have hcount_val : (alloc.vec.Vec.len v).val = 2 ^ (18 - depth.val) := hvlen
    have hpow_le : 2 ^ (18 - depth.val) ≤ 262144 := by
      have : 18 - depth.val ≤ 18 := by omega
      calc 2 ^ (18 - depth.val) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) this
        _ = 262144 := by decide
    have hlen1 : Slice.len coeffs = 1#usize := by
      apply UScalar.eq_of_val_eq; simpa [Slice.len, h1v] using hclen
    obtain ⟨t, ht⟩ := slice_index_ok_x8 coeffs 0#usize (by rw [h0v, hclen]; decide)
    obtain ⟨res, hfill, hreslen⟩ := heap_filled_total inst.coremarkerCopyInst htot.clone_eq
      (alloc.vec.Vec.len v) t (htry _ (by rw [hcount_val]; exact hpow_le))
    rw [host_commitment.EncodingDomain.evaluate]
    dsimp only [v] at hfill
    simp only [hv_idx, hlen1, ↓reduceIte, ht, hfill, bind_ok]
    exact ⟨res, rfl, by rw [hreslen, hcount_val]⟩
  | succ m ih =>
    intro hkm coeffs depth hdepth hclen
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have h2v : (2#usize).val = 2 := rfl
    have hd_lt : depth.val < domain.levels.slice.val.length := by
      change depth.val < domain.levels.val.length; have := hdom.1; omega
    have hv_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec aspis_core.field.M31)) domain.levels depth =
        ok (domain.levels.slice.val[depth.val]'hd_lt) := by
      simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
        Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hd_lt]
    let v := domain.levels.slice.val[depth.val]'hd_lt
    have hvlen : v.val.length = 2 ^ (18 - depth.val) := hdom.level_len depth.val (by omega)
    have hcount_val : (alloc.vec.Vec.len v).val = 2 ^ (18 - depth.val) := hvlen
    have hpow_le : 2 ^ (18 - depth.val) ≤ 262144 := by
      have : 18 - depth.val ≤ 18 := by omega
      calc 2 ^ (18 - depth.val) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) this
        _ = 262144 := by decide
    have hpow_m_le : 2 ^ m ≤ 256 := by
      calc 2 ^ m ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 256 := by decide
    have hpow_sm_le : 2 ^ (m + 1) ≤ 256 := by
      calc 2 ^ (m + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 256 := by decide
    have hpow_ge2 : 2 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
    have hne1 : Slice.len coeffs ≠ 1#usize := by
      intro h; have := congrArg UScalar.val h
      change coeffs.val.length = (1#usize).val at this; rw [hclen, h1v] at this; omega
    obtain ⟨i2, hi2_div, hi2v⟩ := UScalar.div_spec (x := Slice.len coeffs) (y := 2#usize) (by omega)
    have hi2_val : i2.val = 2 ^ m := by
      have hlen : (Slice.len coeffs).val = 2 ^ (m + 1) := hclen
      rw [hi2v, hlen, h2v, Nat.pow_succ]; omega
    obtain ⟨z0, hz0⟩ := htot.zero_total
    obtain ⟨val, hfill_val, hvallen⟩ := heap_filled_total inst.coremarkerCopyInst htot.clone_eq
      i2 z0 (htry i2 (by omega))
    obtain ⟨val1, hfill_val1, hval1len⟩ := heap_filled_total inst.coremarkerCopyInst htot.clone_eq
      (alloc.vec.Vec.len val) z0 (htry (alloc.vec.Vec.len val) (by
        change val.val.length ≤ 262144; omega))
    have hval_slen : val.slice.val.length = 2 ^ m := by
      change val.val.length = 2 ^ m; rw [hvallen, hi2_val]
    have hval1_slen : val1.slice.val.length = 2 ^ m := by
      change val1.val.length = 2 ^ m; rw [hval1len]; exact hvallen.trans hi2_val
    obtain ⟨e', o', hsplit, he'len, ho'len⟩ :=
      split_coefficients_loop_total platform coeffs (by rw [hclen]; exact hpow_sm_le)
        (2 ^ m) val.slice val1.slice 0#usize
        (by rw [hval_slen, hclen, Nat.pow_succ]; omega)
        (by rw [hval1_slen, hval_slen])
        (by rw [h0v, hval_slen]; omega)
    have hdepth1v : (Usize.wrapping_add depth 1#usize).val = depth.val + 1 :=
      usize_wrapping_add_one_x8 platform depth (by omega)
    have he'_len : e'.val.length = 2 ^ m := by rw [he'len, hval_slen]
    have ho'_len : o'.val.length = 2 ^ m := by rw [ho'len, hval1_slen]
    obtain ⟨ev1, hev1, hev1len⟩ := ih (by omega) e' (Usize.wrapping_add depth 1#usize)
      (by rw [hdepth1v]; omega) he'_len
    obtain ⟨ev2, hev2, hev2len⟩ := ih (by omega) o' (Usize.wrapping_add depth 1#usize)
      (by rw [hdepth1v]; omega) ho'_len
    obtain ⟨val6, hfill_val6, hval6len⟩ := heap_filled_total inst.coremarkerCopyInst htot.clone_eq
      (alloc.vec.Vec.len v) z0 (htry (alloc.vec.Vec.len v) (by rw [hcount_val]; exact hpow_le))
    have h2_ev1 : (alloc.vec.Vec.deref v).val.length = 2 * (alloc.vec.Vec.deref ev1).val.length := by
      simp only [alloc.vec.Vec.deref, Slice.from_val]
      rw [hvlen, hev1len, hdepth1v]
      have : 18 - depth.val = (18 - (depth.val + 1)) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have h2_ev2 : (alloc.vec.Vec.deref v).val.length = 2 * (alloc.vec.Vec.deref ev2).val.length := by
      simp only [alloc.vec.Vec.deref, Slice.from_val]
      rw [hvlen, hev2len, hdepth1v]
      have : 18 - depth.val = (18 - (depth.val + 1)) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    obtain ⟨s10, hmerge, hs10_len⟩ := merge_evaluations_loop_total_gen platform inst htot
      (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref ev1) (alloc.vec.Vec.deref ev2)
      (by simp only [alloc.vec.Vec.deref, Slice.from_val]; rw [hvlen]; exact hpow_le)
      h2_ev1 h2_ev2
      (2 ^ (18 - depth.val)) val6.slice 0#usize
      (by simp only [alloc.vec.Vec.deref, Slice.from_val]; change val6.val.length = v.val.length; rw [hval6len, hcount_val, hvlen])
      (by simp only [alloc.vec.Vec.deref, Slice.from_val]; rw [h0v, hvlen]; omega)
    refine ⟨{ slice := s10 }, ?_, ?_⟩
    · rw [host_commitment.EncodingDomain.evaluate]
      dsimp only [v] at hfill_val6 hmerge
      simp only [hv_idx, hne1, ↓reduceIte, hi2_div, hz0, hfill_val, hfill_val1,
        core.result.Result.Insts.CoreOpsTry.branch,
        host_commitment.split_coefficients, host_commitment.merge_evaluations, bind_ok]
      rw [deref_mut_bind_s57, deref_mut_bind_s57, pair_bind_ok_s57 hsplit]
      rw [lift_bind_s57]
      have hd_e : ({ slice := e' } : alloc.vec.Vec T).deref = e' := by
        apply Slice.ext; simp only [alloc.vec.Vec.deref, Slice.from_val]; rfl
      have hd_o : ({ slice := o' } : alloc.vec.Vec T).deref = o' := by
        apply Slice.ext; simp only [alloc.vec.Vec.deref, Slice.from_val]; rfl
      simp only [hd_e, hev1, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [lift_bind_s57]
      simp only [hd_o, hev2, hfill_val6, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [deref_mut_bind_s57]
      simp only [hmerge, bind_ok]
    · change s10.val.length = 2 ^ (18 - depth.val)
      rw [hs10_len]; simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hvlen

private theorem channel_coefficients_total_gen (platform : I1.PlatformWord64)
    {T : Type} (inst : aspis_core.r0.scalar.CodeField T) (htot : CodeFieldTotal inst)
    (message : Array T 1024#usize) (s : Usize) (hs : s.val < 4) :
    ∃ a, host_commitment.channel_coefficients inst message s = ok a := by
  have h0v : (0#usize).val = 0 := rfl
  have h4v : (4#usize).val = 4 := rfl
  have h256v : (256#usize).val = 256 := rfl
  have h1024v : (1024#usize).val = 1024 := rfl
  obtain ⟨z0, hz0⟩ := htot.zero_total
  have hloop : ∀ (k : Nat) (coeff : Array T 256#usize) (d : Usize),
      d.val + k = 256 →
      ∃ out, host_commitment.channel_coefficients_loop message s coeff d = ok out := by
    intro k
    induction k with
    | zero =>
      intro coeff d hd
      unfold host_commitment.channel_coefficients_loop
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (d < 256#usize) := by intro h; change d.val < (256#usize).val at h; omega
      have hbody : host_commitment.channel_coefficients_loop.body message s coeff d = ok (.done coeff) := by
        unfold host_commitment.channel_coefficients_loop.body; simp only [hnot, ↓reduceIte]
      rw [hbody]; simp only [bind_ok]; exact ⟨coeff, rfl⟩
    | succ k ih =>
      intro coeff d hd
      unfold host_commitment.channel_coefficients_loop
      rw [loop.eq_def]; dsimp only
      have hlt : d < 256#usize := by change d.val < (256#usize).val; omega
      have hi_v : (Usize.wrapping_mul 4#usize d).val = 4 * d.val := by
        simpa [h4v] using PlatformWord.usize_wrapping_mul_val 4#usize d (by rw [h4v]; omega)
      have hi1_v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize d) s).val = 4 * d.val + s.val := by
        simpa [hi_v] using
          PlatformWord.usize_wrapping_add_val (Usize.wrapping_mul 4#usize d) s (by rw [hi_v]; omega)
      obtain ⟨t, ht⟩ := array_index_ok_x8 message (Usize.wrapping_add (Usize.wrapping_mul 4#usize d) s)
        (by rw [hi1_v, h1024v]; omega)
      obtain ⟨a, ha⟩ := array_update_ok_x8 coeff d t (by rw [h256v]; omega)
      have hd1v : (Usize.wrapping_add d 1#usize).val = d.val + 1 :=
        usize_wrapping_add_one_x8 platform d (by omega)
      have hbody : host_commitment.channel_coefficients_loop.body message s coeff d =
          ok (.cont (a, Usize.wrapping_add d 1#usize)) := by
        unfold host_commitment.channel_coefficients_loop.body
        simp only [hlt, ↓reduceIte, ht, ha, lift, bind_ok]
      rw [hbody]; simp only [bind_ok]
      exact ih a (Usize.wrapping_add d 1#usize) (by rw [hd1v]; omega)
  unfold host_commitment.channel_coefficients
  simp only [hz0, bind_ok]
  exact hloop 256 (Array.repeat 256#usize z0) 0#usize (by rw [h0v])

private theorem phi_inverse_total_gen (_platform : I1.PlatformWord64) {T : Type}
    (inst : aspis_core.r0.scalar.CodeField T) (htot : CodeFieldTotal inst)
    (x y : T) (h : Array T 4#usize) :
    ∃ res, aspis_core.r0.fold.phi_inverse inst x y h = ok res := by
  unfold aspis_core.r0.fold.phi_inverse
  obtain ⟨h0, hh0⟩ := array_index_ok_x8 h 0#usize (by decide)
  obtain ⟨h1, hh1⟩ := array_index_ok_x8 h 1#usize (by decide)
  obtain ⟨h2, hh2⟩ := array_index_ok_x8 h 2#usize (by decide)
  obtain ⟨h3, hh3⟩ := array_index_ok_x8 h 3#usize (by decide)
  obtain ⟨a, ha⟩ := htot.mul_total y h1
  obtain ⟨b, hb⟩ := htot.mul_total x h2
  obtain ⟨t, ht⟩ := htot.mul_total x y
  obtain ⟨c, hc⟩ := htot.mul_total t h3
  obtain ⟨t1, ht1⟩ := htot.add_total h0 a
  obtain ⟨t2, ht2⟩ := htot.add_total t1 b
  obtain ⟨t3, ht3⟩ := htot.add_total t2 c
  obtain ⟨t4, ht4⟩ := htot.sub_total h0 a
  obtain ⟨t5, ht5⟩ := htot.add_total t4 b
  obtain ⟨t6, ht6⟩ := htot.sub_total t5 c
  obtain ⟨t7, ht7⟩ := htot.sub_total t4 b
  obtain ⟨t8, ht8⟩ := htot.add_total t7 c
  obtain ⟨t9, ht9⟩ := htot.sub_total t1 b
  obtain ⟨t10, ht10⟩ := htot.sub_total t9 c
  exact ⟨Array.make 4#usize [t3, t6, t8, t10], by
    simp only [hh0, hh1, hh2, hh3, ha, hb, ht, hc, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9,
      ht10, bind_ok]⟩

private theorem encode_fibres_loop_total_gen (platform : I1.PlatformWord64)
    {T : Type} (inst : aspis_core.r0.scalar.CodeField T) (htot : CodeFieldTotal inst)
    (xy : Slice (aspis_core.r0.domain.Point aspis_core.field.M31))
    (channels : Slice (alloc.vec.Vec T))
    (hxy : xy.val.length = 2 ^ 18)
    (hch_len : channels.val.length = 4)
    (hch_item : ∀ i, (hi : i < 4) → (channels.val[i]'(by rw [hch_len]; exact hi)).val.length = 2 ^ 18) :
    ∀ (k : Nat) (word : Slice T) (u : Usize),
      word.val.length = 2 ^ 20 →
      u.val + k = 2 ^ 18 →
      ∃ word', host_commitment.encode_fibres_loop inst xy channels word u = ok word' ∧
        word'.val.length = 2 ^ 20 := by
  intro k
  induction k with
  | zero =>
    intro word u hword hu
    unfold host_commitment.encode_fibres_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (u < Slice.len xy) := by intro h; change u.val < xy.val.length at h; omega
    have hbody : host_commitment.encode_fibres_loop.body inst xy channels word u = ok (.done word) := by
      unfold host_commitment.encode_fibres_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨word, rfl, hword⟩
  | succ k ih =>
    intro word u hword hu
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have h2v : (2#usize).val = 2 := rfl
    have h3v : (3#usize).val = 3 := rfl
    have h4v : (4#usize).val = 4 := rfl
    unfold host_commitment.encode_fibres_loop
    rw [loop.eq_def]; dsimp only
    have hlt : u < Slice.len xy := by change u.val < xy.val.length; omega
    obtain ⟨p, hp⟩ := slice_index_ok_x8 xy u (by omega)
    obtain ⟨t, ht⟩ := htot.from_m31_total p.x
    obtain ⟨t1, ht1⟩ := htot.from_m31_total p.y
    have hc0 : Slice.index_usize channels 0#usize = ok (channels.val[0]'(by omega)) := by
      simp [Slice.index_usize, h0v, List.getElem?_eq_getElem (by omega : 0 < channels.val.length)]
    have hc1 : Slice.index_usize channels 1#usize = ok (channels.val[1]'(by omega)) := by
      simp [Slice.index_usize, h1v, List.getElem?_eq_getElem (by omega : 1 < channels.val.length)]
    have hc2 : Slice.index_usize channels 2#usize = ok (channels.val[2]'(by omega)) := by
      simp [Slice.index_usize, h2v, List.getElem?_eq_getElem (by omega : 2 < channels.val.length)]
    have hc3 : Slice.index_usize channels 3#usize = ok (channels.val[3]'(by omega)) := by
      simp [Slice.index_usize, h3v, List.getElem?_eq_getElem (by omega : 3 < channels.val.length)]
    have hvi : ∀ (idx : Nat) (hidx : idx < 4),
        ∃ elem, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T)
          (channels.val[idx]'(by rw [hch_len]; exact hidx)) u = ok elem := fun idx hidx => by
      let cv := channels.val[idx]'(by rw [hch_len]; exact hidx)
      have hlen : u.val < cv.slice.val.length := by
        change u.val < cv.val.length; rw [hch_item idx hidx]; omega
      exact ⟨cv.slice.val[u.val]'hlen, by
        simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
          Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlen, cv]⟩
    obtain ⟨t2, ht2⟩ := hvi 0 (by omega)
    obtain ⟨t3, ht3⟩ := hvi 1 (by omega)
    obtain ⟨t4, ht4⟩ := hvi 2 (by omega)
    obtain ⟨t5, ht5⟩ := hvi 3 (by omega)
    obtain ⟨values, hphi⟩ := phi_inverse_total_gen platform inst htot t t1 (Array.make 4#usize [t2, t3, t4, t5])
    have hi1v : (Usize.wrapping_mul 4#usize u).val = 4 * u.val := by
      simpa [h4v] using PlatformWord.usize_wrapping_mul_val 4#usize u (by rw [h4v]; omega)
    have hi3v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize u) 4#usize).val = 4 * u.val + 4 := by
      simpa [hi1v, h4v] using
        PlatformWord.usize_wrapping_add_val (Usize.wrapping_mul 4#usize u) 4#usize
          (by rw [hi1v, h4v]; omega)
    let rRange : core.ops.range.Range Usize :=
      { start := Usize.wrapping_mul 4#usize u
        «end» := Usize.wrapping_add (Usize.wrapping_mul 4#usize u) 4#usize }
    have hrange_ok : rRange.start ≤ rRange.end ∧ rRange.end ≤ word.length := by
      have hw : word.length = 2 ^ 20 := hword
      have h1 : (rRange.start : Nat) = 4 * u.val := hi1v
      have h2 : (rRange.end : Nat) = 4 * u.val + 4 := hi3v
      change (rRange.start : Nat) ≤ (rRange.end : Nat) ∧ (rRange.end : Nat) ≤ word.length
      omega
    let subSlice : Slice T := .from (word.val.slice rRange.start.val rRange.end.val) (by scalar_tac)
    have hsub_len : subSlice.val.length = 4 := by
      simp only [subSlice, Slice.from_val, List.slice, List.length_take, List.length_drop]
      have h1 : rRange.start.val = 4 * u.val := hi1v
      have h2 : rRange.end.val = 4 * u.val + 4 := hi3v
      omega
    have hidx_mut : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice T) word rRange =
        ok (subSlice, fun s' => .from (List.setSlice! word.val rRange.start.val s'.val) (by simp)) := by
      simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice,
        core.slice.index.SliceIndexRangeUsizeSlice.index_mut, hrange_ok, and_self, ↓reduceIte]
      rfl
    have hcopy : core.slice.Slice.copy_from_slice inst.coremarkerCopyInst subSlice
        (Array.to_slice values) = ok (Array.to_slice values) := by
      have hlen_eq : subSlice.length = (Array.to_slice values).length := by
        change subSlice.val.length = (Array.to_slice values).val.length
        rw [hsub_len]; simp [Array.to_slice, values.property, h4v]
      simp [core.slice.Slice.copy_from_slice, hlen_eq]
    let word1 : Slice T := .from (List.setSlice! word.val rRange.start.val (Array.to_slice values).val) (by simp)
    have hword1_len : word1.val.length = 2 ^ 20 := by
      simp [word1, Slice.from_val, hword]
    have hu1v : (Usize.wrapping_add u 1#usize).val = u.val + 1 :=
      usize_wrapping_add_one_x8 platform u (by omega)
    have hbody : host_commitment.encode_fibres_loop.body inst xy channels word u =
        ok (.cont (word1, Usize.wrapping_add u 1#usize)) := by
      unfold host_commitment.encode_fibres_loop.body
      simp only [hlt, ↓reduceIte, hp, ht, ht1, hc0, ht2, hc1, ht3, hc2, ht4, hc3, ht5, hphi, lift,
        bind_ok]
      change (do
        let (s, index_mut_back) ← core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice T) word rRange
        let s2 ← core.slice.Slice.copy_from_slice inst.coremarkerCopyInst s (Array.to_slice values)
        ok (ControlFlow.cont (index_mut_back s2, Usize.wrapping_add u 1#usize))) = _
      rw [hidx_mut]; simp only [bind_tc_eq, bind_ok, hcopy]; rfl
    rw [hbody]; simp only [bind_ok]
    exact ih word1 (Usize.wrapping_add u 1#usize) hword1_len (by rw [hu1v]; omega)

theorem encoding_domain_encode_total_gen (platform : I1.PlatformWord64)
    {T : Type} (inst : aspis_core.r0.scalar.CodeField T) (htot : CodeFieldTotal inst)
    (domain : host_commitment.EncodingDomain) (hdom : DomainLevelsOk domain)
    (hxy : domain.xy.val.length = 2 ^ 18)
    (htry_ch : ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (alloc.vec.Vec T)) 4#usize = ok (.Ok (), out) ∧ out.val = [])
    (htry_t : ∀ (n : Usize), n.val ≤ 1048576 →
      ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new T) n = ok (.Ok (), out) ∧ out.val = [])
    (message : Array T 1024#usize) :
    ∃ word, host_commitment.EncodingDomain.encode inst domain message = ok (.Ok word) ∧
      word.val.length = 2 ^ 20 := by
  have h0v : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h3v : (3#usize).val = 3 := rfl
  have h256v : (256#usize).val = 256 := rfl
  obtain ⟨ch0, hch0, hch0_nil⟩ := htry_ch
  obtain ⟨a0, ha0⟩ := channel_coefficients_total_gen platform inst htot message 0#usize (by omega)
  obtain ⟨a1, ha1⟩ := channel_coefficients_total_gen platform inst htot message 1#usize (by omega)
  obtain ⟨a2, ha2⟩ := channel_coefficients_total_gen platform inst htot message 2#usize (by omega)
  obtain ⟨a3, ha3⟩ := channel_coefficients_total_gen platform inst htot message 3#usize (by omega)
  have hev := fun (a : Array T 256#usize) =>
    encoding_domain_evaluate_ind_gen platform inst htot domain hdom
      (fun n hn => htry_t n (by omega)) 8 (le_refl 8) (Array.to_slice a) 0#usize
      (by rw [h0v]) (by simp [Array.to_slice, a.property, h256v])
  obtain ⟨v0, hv0, hv0_len⟩ := hev a0
  obtain ⟨v1, hv1, hv1_len⟩ := hev a1
  obtain ⟨v2, hv2, hv2_len⟩ := hev a2
  obtain ⟨v3, hv3, hv3_len⟩ := hev a3
  obtain ⟨ch1, hch1, _⟩ := vec_push_ok_x8 platform ch0 v0 (by rw [hch0_nil]; norm_num)
  have hch1_val : ch1.val = [v0] := by
    have := vec_push_val_x8 platform ch0 v0 (by rw [hch0_nil]; norm_num) hch1
    rw [hch0_nil] at this; exact this
  obtain ⟨ch2, hch2, _⟩ := vec_push_ok_x8 platform ch1 v1 (by rw [hch1_val]; norm_num)
  have hch2_val : ch2.val = [v0, v1] := by
    have := vec_push_val_x8 platform ch1 v1 (by rw [hch1_val]; norm_num) hch2
    rw [hch1_val] at this; exact this
  obtain ⟨ch3, hch3, _⟩ := vec_push_ok_x8 platform ch2 v2 (by rw [hch2_val]; norm_num)
  have hch3_val : ch3.val = [v0, v1, v2] := by
    have := vec_push_val_x8 platform ch2 v2 (by rw [hch2_val]; norm_num) hch3
    rw [hch2_val] at this; exact this
  obtain ⟨ch4, hch4, _⟩ := vec_push_ok_x8 platform ch3 v3 (by rw [hch3_val]; norm_num)
  have hch4_list : ch4.val = [v0, v1, v2, v3] := by
    have := vec_push_val_x8 platform ch3 v3 (by rw [hch3_val]; norm_num) hch4
    rw [hch3_val] at this; exact this
  have hword_len : aspis_core.r0.WORD_LEN = ok 1048576#usize := by
    unfold aspis_core.r0.WORD_LEN
    exact PlatformWord.usize_shiftLeft_iscalar_eq 1#usize 20#i32
      (by decide) (by decide) (by decide) 1048576#usize (by decide)
  obtain ⟨z0, hz0⟩ := htot.zero_total
  obtain ⟨val4, hfill4, hval4_len⟩ := heap_filled_total inst.coremarkerCopyInst htot.clone_eq
    1048576#usize z0 (htry_t 1048576#usize (by decide))
  have h1048576v : (1048576#usize).val = 2 ^ 20 := by decide
  have hval4_slen : val4.slice.val.length = 2 ^ 20 := by
    change val4.val.length = 2 ^ 20; rw [hval4_len, h1048576v]
  obtain ⟨s7, hfib, hs7_len⟩ := encode_fibres_loop_total_gen platform inst htot
    (alloc.vec.Vec.deref domain.xy) (alloc.vec.Vec.deref ch4)
    (by simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hxy)
    (by simp only [alloc.vec.Vec.deref, Slice.from_val]; rw [hch4_list]; rfl)
    (by
      intro i hi
      rw [h0v] at hv0_len hv1_len hv2_len hv3_len
      have hlist : (alloc.vec.Vec.deref ch4).val = [v0, v1, v2, v3] := by
        simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hch4_list
      have hget : ((alloc.vec.Vec.deref ch4).val[i]'(by rw [hlist]; exact hi)) = ([v0, v1, v2, v3][i]'hi) := by
        have h := congrArg (fun l => l[i]?) hlist
        rw [List.getElem?_eq_getElem (by rw [hlist]; exact hi), List.getElem?_eq_getElem hi] at h
        exact Option.some.inj h
      rw [hget]
      match i, hi with
      | 0, _ => exact hv0_len
      | 1, _ => exact hv1_len
      | 2, _ => exact hv2_len
      | 3, _ => exact hv3_len)
    (2 ^ 18) val4.slice 0#usize hval4_slen (by rw [h0v]; omega)
  refine ⟨{ slice := s7 }, ?_, ?_⟩
  · unfold host_commitment.EncodingDomain.encode
    rw [pair_bind_ok_s57 hch0]
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      ha0, lift, hv0, hch1, ha1, hv1, hch2, ha2, hv2, hch3, ha3, hv3, hch4, hword_len, hz0,
      hfill4, host_commitment.encode_fibres, alloc.vec.Vec.deref_mut, bind_ok]
    change (do
      let s7' ← host_commitment.encode_fibres_loop inst domain.xy.deref ch4.deref val4.slice 0#usize
      ok (core.result.Result.Ok ({ slice := s7' } : alloc.vec.Vec T))) = _
    rw [hfib]; simp only [bind_tc_eq, bind_ok]
  · exact hs7_len

/-! ## 4. `commitment_lanes`, `lane_has_high_limbs`, and `encode_lanes` totality & C2 locality -/

theorem commitment_lanes_c1_ok (R : GuardLibraryRows2)
    (havail : NativeAllocationSuccess Stage57AllocationRequirements) :
    ∃ lanes1, host_commitment.commitment_lanes .C1 = ok (.Ok lanes1) ∧
      lanes1.val = c1Lanes := by
  obtain ⟨val, hfill, hvallen⟩ := heap_filled_total core.marker.CopyUsize (fun _ => rfl)
    27#usize 0#usize (try_reserve_exact_of_s57 R havail 27#usize (by
      exact ⟨rfl, Or.inl ⟨rfl, HEq.rfl, Or.inr rfl⟩⟩))
  let arr27 : Array Usize 27#usize := Array.make 27#usize [
    0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize, 6#usize,
    7#usize, 8#usize, 9#usize, 10#usize, 11#usize, 12#usize, 13#usize,
    14#usize, 15#usize, 16#usize, 17#usize, 18#usize, 19#usize,
    20#usize, 21#usize, 22#usize, 23#usize, 24#usize, 25#usize,
    28#usize]
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyUsize val.slice
      (Array.to_slice arr27) = ok (Array.to_slice arr27) := by
    have hlen : val.slice.length = (Array.to_slice arr27).length := by
      change val.val.length = (Array.to_slice arr27).val.length
      rw [hvallen]; simp [arr27, Array.to_slice, show (27#usize).val = 27 from rfl]
    simp [core.slice.Slice.copy_from_slice, hlen]
  refine ⟨{ slice := Array.to_slice arr27 }, ?_, ?_⟩
  · unfold host_commitment.commitment_lanes
    simp only [hfill, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [deref_mut_bind_s57, lift_bind_s57, hcopy]
    simp only [bind_ok]
  · change (Array.to_slice arr27).val = c1Lanes
    simp [arr27, c1Lanes, Array.to_slice]

theorem commitment_lanes_c2_ok (R : GuardLibraryRows2)
    (havail : NativeAllocationSuccess Stage57AllocationRequirements) :
    ∃ lanes2, host_commitment.commitment_lanes .C2 = ok (.Ok lanes2) ∧
      lanes2.val = c2Lanes := by
  obtain ⟨val, hfill, hvallen⟩ := heap_filled_total core.marker.CopyUsize (fun _ => rfl)
    2#usize 0#usize (try_reserve_exact_of_s57 R havail 2#usize (by
      exact ⟨rfl, Or.inl ⟨rfl, HEq.rfl, Or.inl rfl⟩⟩))
  let arr2 : Array Usize 2#usize := Array.make 2#usize [26#usize, 27#usize]
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyUsize val.slice
      (Array.to_slice arr2) = ok (Array.to_slice arr2) := by
    have hlen : val.slice.length = (Array.to_slice arr2).length := by
      change val.val.length = (Array.to_slice arr2).val.length
      rw [hvallen]; simp [arr2, Array.to_slice, show (2#usize).val = 2 from rfl]
    simp [core.slice.Slice.copy_from_slice, hlen]
  refine ⟨{ slice := Array.to_slice arr2 }, ?_, ?_⟩
  · unfold host_commitment.commitment_lanes
    simp only [hfill, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [deref_mut_bind_s57, lift_bind_s57, hcopy]
    simp only [bind_ok]
  · change (Array.to_slice arr2).val = c2Lanes
    simp [arr2, c2Lanes, Array.to_slice]

private theorem limbs_nonzero_from_false (platform : I1.PlatformWord64)
    (limbs : Array U32 8#usize) (first : Usize) (hfirst : first.val ≤ 8)
    (hzero : ∀ i, first.val ≤ i → i < 8 → limbs.val[i]! = 0#u32) :
    host_commitment.limbs_nonzero_from limbs first = ok false := by
  have h8v : (8#usize).val = 8 := rfl
  have hloop : ∀ (k : Nat) (i : Usize), i.val + k = 8 → first.val ≤ i.val →
      host_commitment.limbs_nonzero_from_loop limbs false i = ok false := by
    intro k
    induction k with
    | zero =>
      intro i hi _
      unfold host_commitment.limbs_nonzero_from_loop
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (i < 8#usize) := by intro h; change i.val < (8#usize).val at h; omega
      have hbody : host_commitment.limbs_nonzero_from_loop.body limbs false i = ok (.done false) := by
        unfold host_commitment.limbs_nonzero_from_loop.body; simp only [hnot, ↓reduceIte]
      rw [hbody]; simp only [bind_ok]
    | succ k ih =>
      intro i hi hfi
      unfold host_commitment.limbs_nonzero_from_loop
      rw [loop.eq_def]; dsimp only
      have hlt : i < 8#usize := by change i.val < (8#usize).val; omega
      have hilen : i.val < limbs.val.length := by rw [limbs.property, h8v]; omega
      have hget : Array.index_usize limbs i = ok 0#u32 := by
        have hz := hzero i.val hfi (by omega)
        rw [getElem!_pos limbs.val i.val hilen] at hz
        simp [Array.index_usize, List.getElem?_eq_getElem hilen, hz]
      have hi1v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        usize_wrapping_add_one_x8 platform i (by omega)
      have hbody : host_commitment.limbs_nonzero_from_loop.body limbs false i =
          ok (.cont (false, Usize.wrapping_add i 1#usize)) := by
        unfold host_commitment.limbs_nonzero_from_loop.body
        simp only [hlt, ↓reduceIte, hget, bne_self_eq_false, Bool.or_false, lift, bind_ok]
      rw [hbody]; simp only [bind_ok]
      exact ih (Usize.wrapping_add i 1#usize) (by rw [hi1v]; omega) (by rw [hi1v]; omega)
  exact hloop (8 - first.val) first (by omega) (le_refl _)

/-- Base-lane (`l < 26`) high-limb cleanliness: only limb 0 may be nonzero. -/
def BaseWideClean (w : aspis_core.field.wide_exact.WideExact) : Prop :=
  w.c0.c0.b = 0#u32 ∧ w.c0.c1.a = 0#u32 ∧ w.c0.c1.b = 0#u32 ∧
  w.c1.c0.a = 0#u32 ∧ w.c1.c0.b = 0#u32 ∧ w.c1.c1.a = 0#u32 ∧ w.c1.c1.b = 0#u32

/-- Extension-lane (`26 ≤ l`) high-limb cleanliness: limbs 4..7 are zero. -/
def ExtWideClean (w : aspis_core.field.wide_exact.WideExact) : Prop :=
  w.c1.c0.a = 0#u32 ∧ w.c1.c0.b = 0#u32 ∧ w.c1.c1.a = 0#u32 ∧ w.c1.c1.b = 0#u32

theorem lane_has_high_limbs_false (platform : I1.PlatformWord64)
    (msg : WideLane)
    (first : Usize) (hfirst : first.val ≤ 8)
    (hzero : ∀ r, r < 1024 → ∀ i, first.val ≤ i → i < 8 →
      let w := msg.val[r]!
      ([w.c0.c0.a, w.c0.c0.b, w.c0.c1.a, w.c0.c1.b,
        w.c1.c0.a, w.c1.c0.b, w.c1.c1.a, w.c1.c1.b] : List U32)[i]! = 0#u32) :
    host_commitment.lane_has_high_limbs msg first = ok false := by
  have h0v : (0#usize).val = 0 := rfl
  have h1024v : (1024#usize).val = 1024 := rfl
  have hloop : ∀ (k : Nat) (row : Usize), row.val + k = 1024 →
      host_commitment.lane_has_high_limbs_loop msg first false row = ok false := by
    intro k
    induction k with
    | zero =>
      intro row hr
      unfold host_commitment.lane_has_high_limbs_loop
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (row < Slice.len (Array.to_slice msg)) := by
        intro h; change row.val < (Array.to_slice msg).val.length at h
        simp [Array.to_slice, msg.property, h1024v] at h; omega
      have hbody : host_commitment.lane_has_high_limbs_loop.body msg first false row = ok (.done false) := by
        unfold host_commitment.lane_has_high_limbs_loop.body; simp only [lift, bind_ok, hnot, ↓reduceIte]
      rw [hbody]; simp only [bind_ok]
    | succ k ih =>
      intro row hr
      unfold host_commitment.lane_has_high_limbs_loop
      rw [loop.eq_def]; dsimp only
      have hlt : row < Slice.len (Array.to_slice msg) := by
        change row.val < (Array.to_slice msg).val.length
        simp [Array.to_slice, msg.property, h1024v]; omega
      have hrlen : row.val < msg.val.length := by rw [msg.property, h1024v]; omega
      let w := msg.val[row.val]'hrlen
      have hw_eq : msg.val[row.val]! = w := getElem!_pos msg.val row.val hrlen
      have hget : Array.index_usize msg row = ok w := by
        simp [Array.index_usize, List.getElem?_eq_getElem hrlen, w]
      have hlimbs : host_commitment.limbs_nonzero_from
          (Array.make 8#usize [w.c0.c0.a, w.c0.c0.b, w.c0.c1.a, w.c0.c1.b,
            w.c1.c0.a, w.c1.c0.b, w.c1.c1.a, w.c1.c1.b]) first = ok false :=
        limbs_nonzero_from_false platform _ first hfirst (fun i hfi hi8 => by
          simpa [hw_eq] using hzero row.val (by omega) i hfi hi8)
      have hr1v : (Usize.wrapping_add row 1#usize).val = row.val + 1 :=
        usize_wrapping_add_one_x8 platform row (by omega)
      have hbody : host_commitment.lane_has_high_limbs_loop.body msg first false row =
          ok (.cont (false, Usize.wrapping_add row 1#usize)) := by
        unfold host_commitment.lane_has_high_limbs_loop.body
        simp only [lift, bind_ok, hlt, ↓reduceIte, hget,
          aspis_core.field.wide_exact.WideExact.to_limbs, hlimbs, Bool.or_false]
      rw [hbody]; simp only [bind_ok]
      exact ih (Usize.wrapping_add row 1#usize) (by rw [hr1v]; omega)
  exact hloop 1024 0#usize (by rw [h0v])

private theorem base_coefficients_total (platform : I1.PlatformWord64)
    (coeffs : WideLane) :
    ∃ a, host_commitment.base_coefficients coeffs = ok a := by
  have h0v : (0#usize).val = 0 := rfl
  have h1024v : (1024#usize).val = 1024 := rfl
  have hloop : ∀ (k : Nat) (out : Array aspis_core.field.M31 1024#usize) (i : Usize),
      i.val + k = 1024 →
      ∃ res, host_commitment.base_coefficients_loop coeffs out i = ok res := by
    intro k
    induction k with
    | zero =>
      intro out i hi
      unfold host_commitment.base_coefficients_loop
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (i < 1024#usize) := by intro h; change i.val < (1024#usize).val at h; omega
      have hbody : host_commitment.base_coefficients_loop.body coeffs out i = ok (.done out) := by
        unfold host_commitment.base_coefficients_loop.body; simp only [hnot, ↓reduceIte]
      rw [hbody]; simp only [bind_ok]; exact ⟨out, rfl⟩
    | succ k ih =>
      intro out i hi
      unfold host_commitment.base_coefficients_loop
      rw [loop.eq_def]; dsimp only
      have hlt : i < 1024#usize := by change i.val < (1024#usize).val; omega
      obtain ⟨we, hwe⟩ := array_index_ok_x8 coeffs i (by rw [h1024v]; omega)
      obtain ⟨a1, ha1⟩ := array_update_ok_x8 out i we.c0.c0.a (by rw [h1024v]; omega)
      have hi1v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        usize_wrapping_add_one_x8 platform i (by omega)
      have hidx0 : Array.index_usize (Array.make 8#usize [we.c0.c0.a, we.c0.c0.b, we.c0.c1.a,
          we.c0.c1.b, we.c1.c0.a, we.c1.c0.b, we.c1.c1.a, we.c1.c1.b]) 0#usize = ok we.c0.c0.a := by
        simp [Array.index_usize, h0v]
      have hbody : host_commitment.base_coefficients_loop.body coeffs out i =
          ok (.cont (a1, Usize.wrapping_add i 1#usize)) := by
        unfold host_commitment.base_coefficients_loop.body
        simp only [hlt, ↓reduceIte, hwe, aspis_core.field.wide_exact.WideExact.to_limbs,
          hidx0, ha1, lift, bind_ok]
      rw [hbody]; simp only [bind_ok]
      exact ih a1 (Usize.wrapping_add i 1#usize) (by rw [hi1v]; omega)
  exact hloop 1024 (Array.repeat 1024#usize aspis_core.field.M31.ZERO) 0#usize (by rw [h0v])

private theorem secure_coefficients_total (platform : I1.PlatformWord64)
    (coeffs : WideLane) :
    ∃ a, host_commitment.secure_coefficients coeffs = ok a := by
  have h0v : (0#usize).val = 0 := rfl
  have h1024v : (1024#usize).val = 1024 := rfl
  have hloop : ∀ (k : Nat) (out : Array aspis_core.field.QM31 1024#usize) (i : Usize),
      i.val + k = 1024 →
      ∃ res, host_commitment.secure_coefficients_loop coeffs out i = ok res := by
    intro k
    induction k with
    | zero =>
      intro out i hi
      unfold host_commitment.secure_coefficients_loop
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (i < 1024#usize) := by intro h; change i.val < (1024#usize).val at h; omega
      have hbody : host_commitment.secure_coefficients_loop.body coeffs out i = ok (.done out) := by
        unfold host_commitment.secure_coefficients_loop.body; simp only [hnot, ↓reduceIte]
      rw [hbody]; simp only [bind_ok]; exact ⟨out, rfl⟩
    | succ k ih =>
      intro out i hi
      unfold host_commitment.secure_coefficients_loop
      rw [loop.eq_def]; dsimp only
      have hlt : i < 1024#usize := by change i.val < (1024#usize).val; omega
      obtain ⟨we, hwe⟩ := array_index_ok_x8 coeffs i (by rw [h1024v]; omega)
      obtain ⟨a1, ha1⟩ := array_update_ok_x8 out i we.c0 (by rw [h1024v]; omega)
      have hi1v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        usize_wrapping_add_one_x8 platform i (by omega)
      have hbody : host_commitment.secure_coefficients_loop.body coeffs out i =
          ok (.cont (a1, Usize.wrapping_add i 1#usize)) := by
        unfold host_commitment.secure_coefficients_loop.body
        simp only [hlt, ↓reduceIte, hwe, aspis_core.field.wide_exact.WideExact.impl.c0, ha1,
          lift, bind_ok]
      rw [hbody]; simp only [bind_ok]
      exact ih a1 (Usize.wrapping_add i 1#usize) (by rw [hi1v]; omega)
  exact hloop 1024 (Array.repeat 1024#usize aspis_core.field.QM31.ZERO) 0#usize (by rw [h0v])

private theorem encode_lane_total (R : GuardLibraryRows2)
    (havail : NativeAllocationSuccess Stage57AllocationRequirements)
    (domain : host_commitment.EncodingDomain) (hdom : DomainLevelsOk domain)
    (hxy : domain.xy.val.length = 2 ^ 18)
    (message : WideLane) (lane : Usize) :
    ∃ w, host_commitment.encode_lane domain message .S2 lane = ok (.Ok w) ∧
      (lane.val < 26 → ∃ v, w = host_commitment.Word.Base v ∧ v.val.length = 2 ^ 20) ∧
      (26 ≤ lane.val → ∃ v, w = host_commitment.Word.Secure v ∧ v.val.length = 2 ^ 20) := by
  have h26v : (26#usize).val = 26 := rfl
  obtain ⟨coeffs, hcoeffs, _⟩ := variant_s2_coefficients_total_gen R.platform
    aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy message (fun _ => True) (fun _ _ => trivial)
  unfold host_commitment.encode_lane
  simp only [hcoeffs, bind_ok]
  by_cases hlt : lane < 26#usize
  · have hlt' : lane.val < 26 := by simpa [h26v] using hlt
    obtain ⟨a, ha⟩ := base_coefficients_total R.platform coeffs
    obtain ⟨v, hv, hvlen⟩ := encoding_domain_encode_total_gen R.platform
      aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField codeFieldTotal_m31
      domain hdom hxy
      (try_reserve_exact_of_s57 R havail 4#usize ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, HEq.rfl, rfl⟩))))⟩)
      (fun n hn => try_reserve_exact_of_s57 R havail n ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, HEq.rfl, hn⟩))))))⟩)
      a
    refine ⟨host_commitment.Word.Base v, ?_, fun _ => ⟨v, rfl, hvlen⟩, fun h => by omega⟩
    simp only [hlt, ↓reduceIte, ha, hv, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  · have hge' : 26 ≤ lane.val := by change ¬ lane.val < (26#usize).val at hlt; omega
    obtain ⟨a, ha⟩ := secure_coefficients_total R.platform coeffs
    obtain ⟨v, hv, hvlen⟩ := encoding_domain_encode_total_gen R.platform
      aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField codeFieldTotal_qm31
      domain hdom hxy
      (try_reserve_exact_of_s57 R havail 4#usize ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, HEq.rfl, rfl⟩)))))⟩)
      (fun n hn => try_reserve_exact_of_s57 R havail n ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, HEq.rfl, hn⟩))))))⟩)
      a
    refine ⟨host_commitment.Word.Secure v, ?_, fun h => by omega, fun _ => ⟨v, rfl, hvlen⟩⟩
    simp only [hlt, ↓reduceIte, ha, hv, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

/-- Totality and word-shape/length invariant for `host_commitment.encode_lanes` at `.S2`. -/
theorem encode_lanes_total (R : GuardLibraryRows2)
    (havail : NativeAllocationSuccess Stage57AllocationRequirements)
    (domain : host_commitment.EncodingDomain) (hdom : DomainLevelsOk domain)
    (hxy : domain.xy.val.length = 2 ^ 18)
    (messages : Slice WideLane)
    (hmsg_len : messages.val.length = 29)
    (lanes : Slice Usize) (hlanes_le : lanes.val.length ≤ 27)
    (hlanes_lt : ∀ j, j < lanes.val.length → (lanes.val[j]!).val < 29)
    (hclean : ∀ j, j < lanes.val.length →
      let l := (lanes.val[j]!).val
      let arr := messages.val[l]!
      (l < 26 → ∀ r, r < 1024 → BaseWideClean arr.val[r]!) ∧
      (26 ≤ l → ∀ r, r < 1024 → ExtWideClean arr.val[r]!))
    (words0 : alloc.vec.Vec host_commitment.Word) (hw0 : words0.val = [])
    (saved0 : alloc.vec.Vec WideLane) (hs0 : saved0.val = []) :
    ∃ words saved,
      host_commitment.encode_lanes domain messages .S2 lanes words0 saved0 = ok (.Ok (), words, saved) ∧
      words.val.length = lanes.val.length ∧
      saved.val.length = lanes.val.length ∧
      (∀ j, j < lanes.val.length →
        ((lanes.val[j]!).val < 26 → ∃ v, words.val[j]! = host_commitment.Word.Base v ∧ v.val.length = 2 ^ 20) ∧
        (26 ≤ (lanes.val[j]!).val → ∃ v, words.val[j]! = host_commitment.Word.Secure v ∧ v.val.length = 2 ^ 20)) := by
  have h0v : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h4v : (4#usize).val = 4 := rfl
  have h26v : (26#usize).val = 26 := rfl
  have hloop : ∀ (k : Nat) (words : alloc.vec.Vec host_commitment.Word)
      (saved : alloc.vec.Vec WideLane) (j : Usize),
      j.val + k = lanes.val.length →
      words.val.length = j.val →
      saved.val.length = j.val →
      (∀ i, i < j.val →
        ((lanes.val[i]!).val < 26 → ∃ v, words.val[i]! = host_commitment.Word.Base v ∧ v.val.length = 2 ^ 20) ∧
        (26 ≤ (lanes.val[i]!).val → ∃ v, words.val[i]! = host_commitment.Word.Secure v ∧ v.val.length = 2 ^ 20)) →
      ∃ words' saved',
        host_commitment.encode_lanes_loop domain messages .S2 lanes words saved j =
          ok (.Ok (), words', saved') ∧
        words'.val.length = lanes.val.length ∧
        saved'.val.length = lanes.val.length ∧
        (∀ i, i < lanes.val.length →
          ((lanes.val[i]!).val < 26 → ∃ v, words'.val[i]! = host_commitment.Word.Base v ∧ v.val.length = 2 ^ 20) ∧
          (26 ≤ (lanes.val[i]!).val → ∃ v, words'.val[i]! = host_commitment.Word.Secure v ∧ v.val.length = 2 ^ 20)) := by
    intro k
    induction k with
    | zero =>
      intro words saved j hj hwl hsl hinv
      unfold host_commitment.encode_lanes_loop
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (j < Slice.len lanes) := by intro h; change j.val < lanes.val.length at h; omega
      have hbody : host_commitment.encode_lanes_loop.body domain messages .S2 lanes words saved j =
          ok (.done (.Ok (), words, saved)) := by
        unfold host_commitment.encode_lanes_loop.body; simp only [hnot, ↓reduceIte]
      rw [hbody]; simp only [bind_ok]
      exact ⟨words, saved, rfl, by omega, by omega, fun i hi => hinv i (by omega)⟩
    | succ k ih =>
      intro words saved j hj hwl hsl hinv
      unfold host_commitment.encode_lanes_loop
      rw [loop.eq_def]; dsimp only
      have hlt : j < Slice.len lanes := by change j.val < lanes.val.length; omega
      have hjlt : j.val < lanes.val.length := by omega
      let l := lanes.val[j.val]'hjlt
      have hl_bang : lanes.val[j.val]! = l := getElem!_pos lanes.val j.val hjlt
      have hl_idx : Slice.index_usize lanes j = ok l := by
        simp [Slice.index_usize, List.getElem?_eq_getElem hjlt, l]
      have hllt : l.val < messages.val.length := by
        rw [hmsg_len]; simpa [hl_bang] using hlanes_lt j.val hjlt
      let arr := messages.val[l.val]'hllt
      have harr_bang : messages.val[l.val]! = arr := getElem!_pos messages.val l.val hllt
      have ha_idx : Slice.index_usize messages l = ok arr := by
        simp [Slice.index_usize, List.getElem?_eq_getElem hllt, arr]
      have hhigh : Aeneas.Std.bind (if l < 26#usize then ok 1#usize else ok 4#usize)
          (fun i1 => host_commitment.lane_has_high_limbs arr i1) = ok false := by
        by_cases hl26 : l < 26#usize
        · have hl26' : l.val < 26 := by simpa [h26v] using hl26
          simp only [hl26, ↓reduceIte, bind_ok]
          apply lane_has_high_limbs_false R.platform arr 1#usize (by rw [h1v]; omega)
          intro r hr i h1i hi8
          have hc := (hclean j.val hjlt).1
          rw [hl_bang, harr_bang] at hc
          rcases hc hl26' r hr with ⟨h1, h2, h3, h4, h5, h6, h7⟩
          rw [h1v] at h1i
          match i, h1i, hi8 with
          | 1, _, _ => exact h1
          | 2, _, _ => exact h2
          | 3, _, _ => exact h3
          | 4, _, _ => exact h4
          | 5, _, _ => exact h5
          | 6, _, _ => exact h6
          | 7, _, _ => exact h7
        · have hl26' : 26 ≤ l.val := by change ¬ l.val < (26#usize).val at hl26; omega
          simp only [hl26, ↓reduceIte, bind_ok]
          apply lane_has_high_limbs_false R.platform arr 4#usize (by rw [h4v]; omega)
          intro r hr i h4i hi8
          have hc := (hclean j.val hjlt).2
          rw [hl_bang, harr_bang] at hc
          rcases hc hl26' r hr with ⟨h4, h5, h6, h7⟩
          rw [h4v] at h4i
          match i, h4i, hi8 with
          | 4, _, _ => exact h4
          | 5, _, _ => exact h5
          | 6, _, _ => exact h6
          | 7, _, _ => exact h7
      obtain ⟨w, hw, hw_base, hw_sec⟩ := encode_lane_total R havail domain hdom hxy arr l
      obtain ⟨words1, hpw, _⟩ := vec_push_ok_x8 R.platform words w (by omega)
      have hpw_val : words1.val = words.val ++ [w] :=
        vec_push_val_x8 R.platform words w (by omega) hpw
      obtain ⟨saved1, hps, _⟩ := vec_push_ok_x8 R.platform saved arr (by omega)
      have hps_val : saved1.val = saved.val ++ [arr] :=
        vec_push_val_x8 R.platform saved arr (by omega) hps
      have hj1v : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
        usize_wrapping_add_one_x8 R.platform j (by omega)
      have hbody : host_commitment.encode_lanes_loop.body domain messages .S2 lanes words saved j =
          ok (.cont (words1, saved1, Usize.wrapping_add j 1#usize)) := by
        unfold host_commitment.encode_lanes_loop.body
        simp only [hlt, ↓reduceIte, hl_idx, ha_idx, bind_ok]
        rw [← Std.bind_assoc, hhigh]
        simp only [Bool.false_eq_true, ↓reduceIte, hw, core.result.Result.Insts.CoreOpsTry.branch,
          hpw, hps, lift, bind_ok]
      rw [hbody]; simp only [bind_ok]
      apply ih words1 saved1 (Usize.wrapping_add j 1#usize)
        (by rw [hj1v]; omega)
        (by rw [hpw_val, List.length_append, hwl, hj1v]; simp)
        (by rw [hps_val, List.length_append, hsl, hj1v]; simp)
      intro i hi
      rw [hj1v] at hi
      by_cases hij : i < j.val
      · have hget : words1.val[i]! = words.val[i]! := by
          rw [getElem!_pos words1.val i (by rw [hpw_val, List.length_append, hwl]; omega),
            getElem!_pos words.val i (by omega)]
          simp [hpw_val, List.getElem_append_left (by omega : i < words.val.length)]
        rw [hget]
        exact hinv i hij
      · have heq : i = j.val := by omega
        subst heq
        have hget : words1.val[j.val]! = w := by
          rw [getElem!_pos words1.val j.val (by rw [hpw_val, List.length_append, hwl]; omega)]
          simp [hpw_val, hwl]
        rw [hget, hl_bang]
        exact ⟨hw_base, hw_sec⟩
  exact hloop lanes.val.length words0 saved0 0#usize (by rw [h0v]; omega) (by rw [hw0, h0v]; rfl)
    (by rw [hs0, h0v]; rfl) (fun i hi => by rw [h0v] at hi; omega)

#print axioms variant_s2_coefficients_canon
#print axioms encoding_domain_encode_total_gen
#print axioms commitment_lanes_c1_ok
#print axioms commitment_lanes_c2_ok
#print axioms encode_lanes_total

end PTOP.R2L.S57
end
