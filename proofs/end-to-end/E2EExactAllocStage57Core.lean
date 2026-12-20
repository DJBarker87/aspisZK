import E2EExactAllocStage8
import R2LS57Stage6Exec

/-!
# E2EExactAllocStage57Core — Exact-Size Stage 5–6 Encoding & Commitment Theorems

Re-proves Stage 5–6 encoding (`encoding_domain_evaluate_ind_gen_exact`,
`encoding_domain_encode_total_gen_exact`, `commitment_lanes_c1_ok_exact`,
`commitment_lanes_c2_ok_exact`, `encode_lanes_total_exact`, `stage5_exec_forward_exact`,
`stage6_c2_commit_step_exact`) under `NativeAllocationSuccess Stage57ExactAllocRequirements`
using ONLY the 18 discrete sizes in `EncodeExactSize` (no interval over-approximation).

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

noncomputable section
namespace AspisE2E.ExactAlloc

open Aeneas Aeneas.Std Result ProverAspis Pin3Con
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Facts
open PTOP.R2L.Glue PTOP.R2L.Model PTOP.R2L.X8 PTOP.R2L.S57

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited WideLane :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited host_semantic.Column :=
  ⟨host_semantic.Column.Extension (Array.repeat 1024#usize aspis_core.field.QM31.ZERO)⟩
local instance : Inhabited host_commitment.Word :=
  ⟨host_commitment.Word.Base (alloc.vec.Vec.new aspis_core.field.M31)⟩
local instance : Inhabited (alloc.vec.Vec aspis_core.field.M31) :=
  ⟨alloc.vec.Vec.new aspis_core.field.M31⟩
local instance : Inhabited (alloc.vec.Vec (Array U8 32#usize)) :=
  ⟨alloc.vec.Vec.new (Array U8 32#usize)⟩
local instance : Inhabited (Array U8 32#usize) :=
  ⟨Array.repeat 32#usize 0#u8⟩

theorem try_reserve_exact_of_s57_exact {T : Type}
    (R : GuardLibraryRows2)
    (havail : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (n : Usize)
    (hreq : Stage57ExactAllocRequirements.tryReserveExact T alloc.alloc.Global (alloc.vec.Vec.new T) n) :
    ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global (alloc.vec.Vec.new T) n =
      ok (.Ok (), out) ∧ out.val = [] := by
  obtain ⟨out, hout⟩ := havail.tryReserveExact T alloc.alloc.Global (alloc.vec.Vec.new T) n hreq
  have hval := R.tryReserveContents T alloc.alloc.Global (alloc.vec.Vec.new T) out n (.Ok ()) hout
  exact ⟨out, hout, by simpa [alloc.vec.Vec.new] using hval⟩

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


private theorem encoding_domain_evaluate_ind_gen_exact (platform : I1.PlatformWord64)
    {T : Type} (inst : aspis_core.r0.scalar.CodeField T) (htot : CodeFieldTotal inst)
    (domain : host_commitment.EncodingDomain) (hdom : DomainLevelsOk domain)
    (htry : ∀ (n : Usize), EvalExactSize n →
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
      (alloc.vec.Vec.len v) t (htry _ (Or.inr ⟨depth.val, by omega, hcount_val⟩))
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
      i2 z0 (htry i2 (Or.inl ⟨m, by omega, hi2_val⟩))
    obtain ⟨val1, hfill_val1, hval1len⟩ := heap_filled_total inst.coremarkerCopyInst htot.clone_eq
      (alloc.vec.Vec.len val) z0 (htry (alloc.vec.Vec.len val) (Or.inl ⟨m, by omega, hvallen.trans hi2_val⟩))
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
      (alloc.vec.Vec.len v) z0 (htry (alloc.vec.Vec.len v) (Or.inr ⟨depth.val, by omega, hcount_val⟩))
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

theorem encoding_domain_encode_total_gen_exact (platform : I1.PlatformWord64)
    {T : Type} (inst : aspis_core.r0.scalar.CodeField T) (htot : CodeFieldTotal inst)
    (domain : host_commitment.EncodingDomain) (hdom : DomainLevelsOk domain)
    (hxy : domain.xy.val.length = 2 ^ 18)
    (htry_ch : ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (alloc.vec.Vec T)) 4#usize = ok (.Ok (), out) ∧ out.val = [])
    (htry_t : ∀ (n : Usize), EncodeExactSize n →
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
    encoding_domain_evaluate_ind_gen_exact platform inst htot domain hdom
      (fun n hn => htry_t n (Or.inl hn)) 8 (le_refl 8) (Array.to_slice a) 0#usize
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
    1048576#usize z0 (htry_t 1048576#usize (Or.inr rfl))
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


theorem commitment_lanes_c1_ok_exact (R : GuardLibraryRows2)
    (havail : NativeAllocationSuccess Stage57ExactAllocRequirements) :
    ∃ lanes1, host_commitment.commitment_lanes .C1 = ok (.Ok lanes1) ∧
      lanes1.val = c1Lanes := by
  obtain ⟨val, hfill, hvallen⟩ := heap_filled_total core.marker.CopyUsize (fun _ => rfl)
    27#usize 0#usize (try_reserve_exact_of_s57_exact R havail 27#usize (by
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

theorem commitment_lanes_c2_ok_exact (R : GuardLibraryRows2)
    (havail : NativeAllocationSuccess Stage57ExactAllocRequirements) :
    ∃ lanes2, host_commitment.commitment_lanes .C2 = ok (.Ok lanes2) ∧
      lanes2.val = c2Lanes := by
  obtain ⟨val, hfill, hvallen⟩ := heap_filled_total core.marker.CopyUsize (fun _ => rfl)
    2#usize 0#usize (try_reserve_exact_of_s57_exact R havail 2#usize (by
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

private theorem encode_lane_total_exact (R : GuardLibraryRows2)
    (havail : NativeAllocationSuccess Stage57ExactAllocRequirements)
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
    obtain ⟨v, hv, hvlen⟩ := encoding_domain_encode_total_gen_exact R.platform
      aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField codeFieldTotal_m31
      domain hdom hxy
      (try_reserve_exact_of_s57_exact R havail 4#usize ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, HEq.rfl, rfl⟩))))⟩)
      (fun n hn => try_reserve_exact_of_s57_exact R havail n ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, HEq.rfl, hn⟩))))))⟩)
      a
    refine ⟨host_commitment.Word.Base v, ?_, fun _ => ⟨v, rfl, hvlen⟩, fun h => by omega⟩
    simp only [hlt, ↓reduceIte, ha, hv, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  · have hge' : 26 ≤ lane.val := by change ¬ lane.val < (26#usize).val at hlt; omega
    obtain ⟨a, ha⟩ := secure_coefficients_total R.platform coeffs
    obtain ⟨v, hv, hvlen⟩ := encoding_domain_encode_total_gen_exact R.platform
      aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField codeFieldTotal_qm31
      domain hdom hxy
      (try_reserve_exact_of_s57_exact R havail 4#usize ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, HEq.rfl, rfl⟩)))))⟩)
      (fun n hn => try_reserve_exact_of_s57_exact R havail n ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, HEq.rfl, hn⟩))))))⟩)
      a
    refine ⟨host_commitment.Word.Secure v, ?_, fun h => by omega, fun _ => ⟨v, rfl, hvlen⟩⟩
    simp only [hlt, ↓reduceIte, ha, hv, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

/-- Totality and word-shape/length invariant for `host_commitment.encode_lanes` at `.S2`. -/
theorem encode_lanes_total_exact (R : GuardLibraryRows2)
    (havail : NativeAllocationSuccess Stage57ExactAllocRequirements)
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
      obtain ⟨w, hw, hw_base, hw_sec⟩ := encode_lane_total_exact R havail domain hdom hxy arr l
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


private theorem bind_ok_right_s57 {α : Type} (m : Result α) :
    Aeneas.Std.bind m ok = m :=
  bind_pure m

private theorem getElem!_eq_getElem_any {α : Type} {i : Inhabited α} (l : List α) {r : Nat}
    (hr : r < l.length) :
    @getElem! (List α) Nat α _ _ i l r = l[r]'hr :=
  @getElem!_pos (List α) Nat α _ _ _ i l r hr


theorem heap_filled_32bytes_ok_exact (_platform : I1.PlatformWord64)
    (hAlloc : NativeAllocationSuccess Stage57ExactAllocRequirements) :
    ∃ initLeaves : alloc.vec.Vec (Array U8 32#usize),
      aspis_core.r0.heap.filled (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8)
        262144#usize (Array.repeat 32#usize 0#u8) = ok (.Ok initLeaves) ∧
      initLeaves.val.length = 2 ^ 18 := by
  have h262 : (262144#usize).val = 2 ^ 18 := by decide
  have hreq : Stage57ExactAllocRequirements.tryReserveExact (Array U8 32#usize) alloc.alloc.Global
      (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize := by
    refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, HEq.rfl, rfl⟩)))⟩
  obtain ⟨out, hout_ok⟩ := hAlloc.tryReserveExact _ _ _ _ hreq
  have hclone :
      (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8).cloneInst.clone
        (Array.repeat 32#usize 0#u8) = ok (Array.repeat 32#usize 0#u8) := by
    have hsp := core.array.CloneArray.clone_spec core.clone.CloneU8 (Array.repeat 32#usize 0#u8)
      (fun _ _ => rfl)
    obtain ⟨y, hy, hyx⟩ := exists_of_wp_spec hsp
    subst hyx
    exact hy
  have hres_sp := alloc.vec.Vec.resize_spec
    (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8).cloneInst out 262144#usize
    (Array.repeat 32#usize 0#u8) hclone
  obtain ⟨initLeaves, hinit_ok, hinit_eq⟩ := exists_of_wp_spec hres_sp
  refine ⟨initLeaves, ?_, ?_⟩
  · unfold aspis_core.r0.heap.filled
    rw [pair_bind_ok_s57 hout_ok]
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hinit_ok, bind_ok]
  · rw [hinit_eq]
    have hlen_res : ((out.val).resize (262144#usize).val (Array.repeat 32#usize 0#u8)).length =
        (262144#usize).val := by
      scalar_tac
    rw [hlen_res, h262]


private theorem try_from_u32_usize_ok (u : Usize) (hu : u.val < 2 ^ 32) :
    ∃ lenU32 : U32,
      core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from u = ok (.Ok lenU32) ∧
      lenU32.val = u.val := by
  have hsp := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec u
  obtain ⟨r, hr, hspec⟩ := exists_of_wp_spec hsp
  have hle : u.val ≤ U32.max := by scalar_tac
  obtain ⟨lenU32, rfl, hv⟩ := hspec.1 hle
  exact ⟨lenU32, hr, hv⟩

private theorem slice_to_vec_root_val (root : Array U8 32#usize) :
    ∃ v : alloc.vec.Vec U8,
      alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice root) = ok v ∧
      v.val = root.val := by
  have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 (Array.to_slice root)
    (fun _ _ => rfl)
  obtain ⟨v, hv, heq⟩ := exists_of_wp_spec hsp
  refine ⟨v, hv, ?_⟩
  have heq' : v.val = (Array.to_slice root).val := congrArg Slice.val heq.symm
  simpa [Array.to_slice] using heq'


theorem stage5_exec_forward_exact
    (platform : I1.PlatformWord64)
    (guard2 : PTOP.R2L.C.GuardLibraryRows2)
    (hAlloc : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (c1_salts c2_salts : host_commitment.PrivateSalts)
    (domain : host_commitment.EncodingDomain)
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (ready : Ready) (pad : Semantic.Padding)
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (H : Hash) (a : Nat) :
    let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let d1 := PVSim.PreludeJoin.input a ready
    let c1Root := PModel.foldRow x H d1 18 0
    let semStart := H (frameAddress x (.start c1Root))
    let fnOnceInst :=
      host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
        oracleDigest realBackendCommitments
    ∃ (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
      (comm1 : host_commitment.Commitment)
      (backend1 : prover.Backend Hash)
      (bytes0 : alloc.vec.Vec U8),
      core.array.from_fn 26#usize
        (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
          oracleDigest realBackendCommitments)
        (noised_c1, mask_only) = ok c1 ∧
      backend1.hash = H ∧
      backend1.domain = domain ∧
      backend1.variant = .S2 ∧
      backend1.c1 = some comm1 ∧
      backend1.c2 = none ∧
      backend1.c2_salts = some c2_salts ∧
      backend1.messages.val.length = 29 ∧
      (∀ i, i < 16 → ∀ r, r < 1024 →
        (backend1.messages.val[i]!).val[r]! = wideExactOfM31 ((noised_c1.c1[i]!).val[r]!)) ∧
      (∀ j, j < 10 → ∀ r, r < 1024 →
        (backend1.messages.val[16 + j]!).val[r]! = wideExactOfM31 ((mask_only[j]!).val[r]!)) ∧
      (∀ r, r < 1024 →
        (backend1.messages.val[28]!).val[r]! = wideExactOfQM31 (d_arr.val[r]!)) ∧
      comm1.lanes.val = c1Lanes ∧
      comm1.words.val.length = 27 ∧
      (∀ w ∈ comm1.words.val,
        match w with
        | host_commitment.Word.Base v => v.val.length = 2 ^ 20
        | host_commitment.Word.Secure v => v.val.length = 2 ^ 20) ∧
      (∀ u, u < 2 ^ 18 →
        fibreModelBytes (alloc.vec.Vec.deref comm1.words) (alloc.vec.Vec.deref comm1.lanes) u =
          ready.payload u) ∧
      comm1.private_salts = some c1_salts ∧
      comm1.tree.levels.val.length = 19 ∧
      (∀ lv, lv < 19 → (comm1.tree.levels.val[lv]!).val.length = 2 ^ (18 - lv)) ∧
      (∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
        (comm1.tree.levels.val[lv]!).val[j]! = sourceState (PModel.foldRow x H d1 lv j)) ∧
      bytes0.val = (sourceState c1Root).val ∧
      host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
      (eval H
        (semanticScalarStepProgram bytes0
          { state := sourceState semStart, hash := H, next_row := 0#u8 } 0#u8
          (Array.to_slice (Std.Array.empty Std.U8)) backend1
          (fun val4 bytes1 val3 =>
            semanticScalarStepProgram bytes1 val3 1#u8
              (Array.to_slice (Std.Array.empty Std.U8)) backend1
              (fun val6 bytes2 val5 =>
                resultProgram (fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (val4, val6))
                  fun r6 =>
                match r6 with
                | .Err e => .done (ok (.Err e, backend1))
                | .Ok val7 =>
                  let dm := alloc.vec.Vec.deref_mut val7
                  resultProgram
                    (aspis_prover.state_only_hiding.apply_pool_v1_pair_forest_h1_padding_mask_v1
                      dm.1 (Array.to_slice h1_pad_arr)) fun p7 =>
                  resultProgram
                    (core.result.Result.map_err
                      (host_semantic.build_with_helper_mode.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
                        oracleDigest fnOnceInst realBackendCommitments) p7.1 ()) fun r8 =>
                  match r8 with
                  | .Err e => .done (ok (.Err e, backend1))
                  | .Ok _ =>
                    let h1_slice := alloc.vec.Vec.deref (dm.2 p7.2)
                    resultProgram
                      (core.array.TryFromSharedArraySlice.try_from 1024#usize h1_slice :
                        Result (core.result.Result (Array aspis_core.field.QM31 1024#usize)
                          core.array.TryFromSliceError)) fun r9 =>
                    resultProgram
                      (core.result.Result.map_err
                        (host_semantic.build_with_helper_mode.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
                          oracleDigest fnOnceInst realBackendCommitments) r9 ())
                      fun (r10 : core.result.Result (Array aspis_core.field.QM31 1024#usize) r1_wire.Error) =>
                    core.result.Result.casesOn r10
                      (fun val9 =>
                      resultProgram
                        (aspis_statement.state_only_semantic.state_only_copy_helper_sum
                          (Array.to_slice val9)) fun o =>
                      resultProgram
                        (match o with
                        | none => ok false
                        | some sum =>
                          aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq sum
                            aspis_core.field.QM31.ZERO) fun h1_zero =>
                      if h1_zero then
                        backendCommitC2Program backend1 (Array.make 2#usize [val9, g_arr]) fun pc2 =>
                        match pc2.1 with
                        | .Err e => .done (ok (.Err e, pc2.2))
                        | .Ok val10 =>
                          buildHelperScalarsProgram fnOnceInst (I3.publicOf32 payment compiled) c1 d_arr
                            g_arr .S2 pc2.2 val4 val6 (sourceState c1Root) val10 val9 bytes2 val5
                            (fun out => .done (ok out))
                      else .done (ok (.Err r1_wire.Error.Public, backend1)))
                      (fun e => .done (ok (.Err e, backend1))))
              (fun out => .done (ok out)))
          (fun out => .done (ok out)))).2 := by
  intro x d1 c1Root semStart fnOnceInst
  have h16v : (16#usize).val = 16 := rfl
  have h26v : (26#usize).val = 26 := rfl
  have h29v : (29#usize).val = 29 := rfl
  -- 1. Emitted source-to-program lowering
  have hsrc : host_semantic.build_with_material oracleDigest realBackendCommitments
      (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
      (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled noised_c1
        mask_only d_arr g_arr h1_pad_arr (stage5Backend0 H domain messages0 c1_salts c2_salts)
        H .S2 (fun out => .done (ok out)))).2 := by
    have hlink := stage5to7_emitted_source_link platform H
      (payment := payment) (compiled := compiled) (noised_c1 := noised_c1)
      (mask_only := mask_only) (d_arr := d_arr) (g_arr := g_arr) (h1_pad_arr := h1_pad_arr)
      (c1_salts := c1_salts) (c2_salts := c2_salts) (domain := domain) (messages0 := messages0)
      (fun out => .done (ok out))
    simpa [eval, bind_ok_right_s57] using hlink
  -- 2. Entry length checks, transition, PartialEq, and from_fn
  have hlen_noised : (Slice.len (Array.to_slice noised_c1.c1) != 16#usize) = false := by
    have : Slice.len (Array.to_slice noised_c1.c1) = 16#usize := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, Array.to_slice, noised_c1.c1.property]
    simp [this]
  have hlen_comp : (Slice.len (Array.to_slice compiled.semantic_c1.c1) != 16#usize) = false := by
    have : Slice.len (Array.to_slice compiled.semantic_c1.c1) = 16#usize := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, Array.to_slice, compiled.semantic_c1.c1.property]
    simp [this]
  have htrans := public_transition_of_payment payment compiled
  have hne := late_public_statement_ne_self_false compiled.public_statement
  obtain ⟨c1, hc1_from⟩ := build_with_material_from_fn_total platform noised_c1 mask_only
  -- 3. noncanonical_inputs & first_columns
  have hnoncanon := stage5_noncanonical_inputs_false platform hEntry c1 hc1_from
  obtain ⟨hc1_len, hc1_canon⟩ := c1_merged_shape_and_canon hEntry c1 hc1_from
  have hc1_len' : ∀ i, i < 26 → (c1.val[i]!).val.length = 1024 := fun i hi => by
    simpa [Array.getElem!_Nat_eq] using hc1_len i hi
  obtain ⟨first, hfirst_ok, hfirst_base, hfirst_ext⟩ := first_columns_eq platform c1 d_arr hc1_len'
  -- 4. write_c1_columns
  let dm0 := alloc.vec.Vec.deref_mut messages0
  have hdm0_len : dm0.1.val.length = 29 := by
    simp only [dm0, alloc.vec.Vec.deref_mut]
    exact hEntry.messages0_len
  obtain ⟨s1, hs1_ok, hs1_len, hs1_base, hs1_26, hs1_27, hs1_28⟩ :=
    write_c1_columns_total platform dm0.1 hdm0_len first d_arr
      (fun i hi => by
        obtain ⟨a, ha_eq, ha_val⟩ := hfirst_base i hi
        refine ⟨a, ha_eq, fun r hr => ?_⟩
        have ha_len : a.val.length = 1024 := by
          have h1024 : (1024#usize).val = 1024 := rfl
          simpa [h1024] using a.property
        have hlt_a : r < a.val.length := by omega
        rw [getElem!_eq_getElem_any a.val hlt_a]
        have hc := hc1_canon i hi r hr
        have hlt_c : r < (c1.val[i]!).val.length := by rw [hc1_len' i hi]; exact hr
        have hpos2 := getElem!_pos (c1.val[i]!).val r hlt_c
        have ha_el : a.val[r]'hlt_a = (c1.val[i]!).val[r]'hlt_c := by
          simp [ha_val]
        rw [ha_el, ← hpos2]
        simpa [Array.getElem!_Nat_eq, PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P] using hc)
      hfirst_ext
      (fun r hr => by
        have hd_len : d_arr.val.length = 1024 := by
          have h1024 : (1024#usize).val = 1024 := rfl
          simpa [h1024] using d_arr.property
        have hlt_d : r < d_arr.val.length := by omega
        rw [getElem!_eq_getElem_any d_arr.val hlt_d]
        have hc := hEntry.d_canon r hr
        rw [getElem!_eq_getElem_any d_arr.val hlt_d] at hc
        exact hc)
  let v1 := dm0.2 s1
  have hv1_val : v1.val = s1.val := rfl
  have hv1_len : (alloc.vec.Vec.deref v1).val.length = 29 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val, hv1_val, hs1_len]
  have hlanes_ne : (Slice.len (alloc.vec.Vec.deref v1) != aspis_core.r0.opening.LANES) = false := by
    have : Slice.len (alloc.vec.Vec.deref v1) = aspis_core.r0.opening.LANES := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, aspis_core.r0.opening.LANES, hv1_len, h29v]
    simp [this]
  -- 5. PrivateSalts.len, FIBRE_COUNT, commitment_lanes .C1, try_reserve_exact, encode_lanes
  have hsalts_len : host_commitment.PrivateSalts.len c1_salts = ok 262144#usize := by
    unfold host_commitment.PrivateSalts.len
    congr 1
    apply UScalar.eq_of_val_eq
    change c1_salts.val.length = (262144#usize).val
    have h262 : (262144#usize).val = 2 ^ 18 := by decide
    rw [hEntry.c1_salts_len, h262]
  have hfibre := S57.fibre_count_eq platform
  obtain ⟨lanes1, hlanes1_ok, hlanes1_val⟩ := commitment_lanes_c1_ok_exact guard2 hAlloc
  have hlanes1_len_u : alloc.vec.Vec.len lanes1 = 27#usize := by
    apply UScalar.eq_of_val_eq
    change lanes1.val.length = (27#usize).val
    have h27 : (27#usize).val = 27 := rfl
    rw [hlanes1_val, h27]; rfl
  have hreq_w : Stage57ExactAllocRequirements.tryReserveExact host_commitment.Word alloc.alloc.Global
      (alloc.vec.Vec.new host_commitment.Word) (alloc.vec.Vec.len lanes1) := by
    rw [hlanes1_len_u]
    exact ⟨rfl, Or.inr (Or.inl ⟨rfl, HEq.rfl, Or.inr rfl⟩)⟩
  obtain ⟨w0, hw0_ok⟩ := hAlloc.tryReserveExact _ _ _ _ hreq_w
  have hw0_eq : w0 = alloc.vec.Vec.new host_commitment.Word := by
    have hval := guard2.tryReserveContents host_commitment.Word alloc.alloc.Global
      (alloc.vec.Vec.new host_commitment.Word) w0 (alloc.vec.Vec.len lanes1) (.Ok ()) hw0_ok
    cases w0
    congr 1
    apply Slice.ext
    exact hval
  subst hw0_eq
  have hreq_s : Stage57ExactAllocRequirements.tryReserveExact WideLane alloc.alloc.Global
      (alloc.vec.Vec.new WideLane) (alloc.vec.Vec.len lanes1) := by
    rw [hlanes1_len_u]
    exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, HEq.rfl, Or.inr rfl⟩))⟩
  obtain ⟨saved0, hsaved0_ok⟩ := hAlloc.tryReserveExact _ _ _ _ hreq_s
  have hsaved0_eq : saved0 = alloc.vec.Vec.new WideLane := by
    have hval := guard2.tryReserveContents WideLane alloc.alloc.Global
      (alloc.vec.Vec.new WideLane) saved0 (alloc.vec.Vec.len lanes1) (.Ok ()) hsaved0_ok
    cases saved0
    congr 1
    apply Slice.ext
    exact hval
  subst hsaved0_eq
  have hlanes1_dlen : (alloc.vec.Vec.deref lanes1).val.length = 27 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes1_val]; rfl
  have hlanes1_lt : ∀ j, j < (alloc.vec.Vec.deref lanes1).val.length →
      (alloc.vec.Vec.deref lanes1).val[j]!.val < 29 := by
    intro j hj
    have hv : (alloc.vec.Vec.deref lanes1).val = c1Lanes := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes1_val]
    rw [hv] at hj ⊢
    simp only [c1Lanes, List.length_cons, List.length_nil] at hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
    | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 =>
      rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits]
    | n + 27 => omega
  have hclean1 : ∀ j, j < (alloc.vec.Vec.deref lanes1).val.length →
      let l := ((alloc.vec.Vec.deref lanes1).val[j]!).val
      let arr := (alloc.vec.Vec.deref v1).val[l]!
      (l < 26 → ∀ r, r < 1024 → BaseWideClean arr.val[r]!) ∧
      (26 ≤ l → ∀ r, r < 1024 → ExtWideClean arr.val[r]!) := by
    intro j hj
    have hv : (alloc.vec.Vec.deref lanes1).val = c1Lanes := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes1_val]
    have hdv1 : (alloc.vec.Vec.deref v1).val = s1.val := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hv1_val]
    dsimp only
    rw [hv, hdv1]
    constructor
    · intro hl26 r hr
      have hlt26 : (c1Lanes[j]!).val < 26 := hl26
      obtain ⟨a, ha_eq, _⟩ := hfirst_base (c1Lanes[j]!).val hlt26
      rw [hs1_base (c1Lanes[j]!).val hlt26 a ha_eq, wideLaneOfM31_getElem! a hr]
      simp [BaseWideClean, wideExactOfM31, aspis_core.field.QM31.ZERO,
        aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
    · intro hge26 r hr
      have hl28 : (c1Lanes[j]!).val = 28 := by
        rw [hlanes1_dlen] at hj
        match j with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
        | 19 | 20 | 21 | 22 | 23 | 24 | 25 =>
          exfalso; rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits] at hge26
        | 26 => rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits]
        | n + 27 => omega
      rw [hl28, hs1_28, wideLaneOfQM31_getElem! d_arr hr]
      simp [ExtWideClean, wideExactOfQM31, aspis_core.field.QM31.ZERO,
        aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
  obtain ⟨words1, saved1, henc1_ok, hwords1_len, _, hwords1_shape⟩ :=
    encode_lanes_total_exact guard2 hAlloc domain hEntry.domain_ok hdom_xy
      (alloc.vec.Vec.deref v1) hv1_len (alloc.vec.Vec.deref lanes1) (by omega) hlanes1_lt hclean1
      (alloc.vec.Vec.new host_commitment.Word) rfl (alloc.vec.Vec.new WideLane) rfl
  -- 6. C1 fibre payload & salts & all-19-levels Merkle tree
  have hpay1 : ∀ u, u < 2 ^ 18 →
      fibreModelBytes (alloc.vec.Vec.deref words1) (alloc.vec.Vec.deref lanes1) u = ready.payload u :=
    c1_fibre_bytes_of_entry hEntry hc1_from hfirst_ok hs1_ok hlanes1_ok henc1_ok
  have hsalts1 := c1_salts_matches_model a hEntry
  obtain ⟨initLeaves, hfilled_ok, hinit_len⟩ := heap_filled_32bytes_ok_exact platform hAlloc
  have hwords1_dlen : 27 ≤ (alloc.vec.Vec.deref words1).val.length := by
    have h1 := hwords1_len
    simp only [alloc.vec.Vec.deref, Slice.from_val] at h1 ⊢
    rw [h1, hlanes1_val]
    decide
  have hbase_lane : ∀ j, j < 26 → (alloc.vec.Vec.deref lanes1).val[j]!.val < 26 := by
    intro j hj
    have hv : (alloc.vec.Vec.deref lanes1).val = c1Lanes := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes1_val]
    rw [hv]
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
    | 19 | 20 | 21 | 22 | 23 | 24 | 25 =>
      rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits]
    | n + 26 => omega
  have hsec_lane : 26 ≤ (alloc.vec.Vec.deref lanes1).val[26]!.val := by
    have hv : (alloc.vec.Vec.deref lanes1).val = c1Lanes := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes1_val]
    rw [hv]; rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits]
  have hbase_word : ∀ j, j < 26 → ∃ v : alloc.vec.Vec aspis_core.field.M31,
      (alloc.vec.Vec.deref words1).val[j]! = .Base v ∧ 2 ^ 20 ≤ v.val.length := by
    intro j hj
    obtain ⟨v, hv_eq, hv_len⟩ := (hwords1_shape j (by rw [hlanes1_dlen]; omega)).1 (hbase_lane j hj)
    exact ⟨v, by simpa [alloc.vec.Vec.deref, Slice.from_val] using hv_eq, by omega⟩
  have hsec_word : ∃ v : alloc.vec.Vec aspis_core.field.QM31,
      (alloc.vec.Vec.deref words1).val[26]! = .Secure v ∧ 2 ^ 20 ≤ v.val.length := by
    obtain ⟨v, hv_eq, hv_len⟩ := (hwords1_shape 26 (by rw [hlanes1_dlen]; omega)).2 hsec_lane
    exact ⟨v, by simpa [alloc.vec.Vec.deref, Slice.from_val] using hv_eq, by omega⟩
  obtain ⟨tree1, htree1_len, htree1_llen, htree1_node, htree1_18, htree1_cps⟩ :=
    stage5_c1_tree_all_levels_cps_eq platform H x
      (alloc.vec.Vec.deref lanes1) (alloc.vec.Vec.deref words1)
      hlanes1_dlen hwords1_dlen hbase_lane hsec_lane hbase_word hsec_word
      c1_salts d1 (fun u hu => hpay1 u hu) hsalts1 initLeaves hinit_len
  let comm1 : host_commitment.Commitment := {
    time := .C1, lanes := lanes1, messages := saved1, words := words1,
    tree := tree1, private_salts := some c1_salts
  }
  have hroot1 : host_commitment.Commitment.root comm1 = ok (sourceState c1Root) :=
    commitment_root_of_level18 platform comm1 (sourceState c1Root) htree1_len htree1_18
  let backend1 : prover.Backend Hash := {
    hash := H, domain := domain, variant := .S2, messages := v1,
    c1 := some comm1, c2 := none, c1_salts := none, c2_salts := some c2_salts
  }
  -- 7. Public bytes, semanticTranscriptNewProgram, Slice.to_vec
  obtain ⟨pubVec, hpub_ok⟩ := Compile.compile_public_bytes_returns platform payment compiled hcomp
  have hpub_bytes : (alloc.vec.Vec.deref pubVec).val.map sourceByte = x.pubBytes := by
    have hsb := Compile.source_public_bytes (I3.publicOf32 payment compiled) pubVec hpub_ok
    have hmb : Compile.modelByte = sourceByte := funext fun b => by
      apply Fin.ext
      simp [Compile.modelByte, sourceByte]
    rw [hmb] at hsb
    simpa [x, alloc.vec.Vec.deref, Slice.from_val] using hsb.symm
  have hpub_len_lt : (Slice.len (alloc.vec.Vec.deref pubVec)).val < 2 ^ 32 := by
    have hlen : (alloc.vec.Vec.deref pubVec).val.length = x.pubBytes.length := by
      have := congrArg List.length hpub_bytes
      simpa using this
    have hxlen : x.pubBytes.length ≤ 131072 := by
      have hprop := x.2
      change 79 + x.pubBytes.length ≤ 131072 at hprop
      omega
    change (alloc.vec.Vec.deref pubVec).val.length < 2 ^ 32
    omega
  obtain ⟨lenU32, htry_u32, hlen_u32⟩ := try_from_u32_usize_ok
    (Slice.len (alloc.vec.Vec.deref pubVec)) hpub_len_lt
  have hlen_u32_x : lenU32.val = x.pubBytes.length := by
    rw [hlen_u32]
    have := congrArg List.length hpub_bytes
    simpa [Slice.len] using this
  obtain ⟨bytes0, hbytes0_ok, hbytes0_val⟩ := slice_to_vec_root_val (sourceState c1Root)
  -- 8. Message lane facts on backend1.messages (= v1, with v1.val = s1.val)
  have h015 := I3.c1_from_fn_lanes23 oracleDigest realBackendCommitments noised_c1 mask_only c1 hc1_from
  have h1625 := c1_from_fn_mask_only oracleDigest realBackendCommitments noised_c1 mask_only c1 hc1_from
  have hcomm1_words_ok : ∀ w ∈ comm1.words.val,
      match w with
      | host_commitment.Word.Base v => v.val.length = 2 ^ 20
      | host_commitment.Word.Secure v => v.val.length = 2 ^ 20 := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have hj27 : j < 27 := by
      have hl : comm1.words.val.length = 27 := by rw [hwords1_len, hlanes1_dlen]
      omega
    have hpos : words1.val[j]! = comm1.words.val[j]'hj := by
      simp [comm1, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    by_cases h26 : j < 26
    · obtain ⟨v, hv_eq, hv_len⟩ := (hwords1_shape j (by rw [hlanes1_dlen]; omega)).1 (hbase_lane j h26)
      rw [← hpos, hv_eq]; exact hv_len
    · have hj26 : j = 26 := by omega
      subst hj26
      obtain ⟨v, hv_eq, hv_len⟩ := (hwords1_shape 26 (by rw [hlanes1_dlen]; omega)).2 hsec_lane
      rw [← hpos, hv_eq]; exact hv_len
  refine ⟨c1, comm1, backend1, bytes0, hc1_from, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, hcomm1_words_ok, hpay1, rfl, htree1_len, htree1_llen, htree1_node, hbytes0_val, ?_⟩
  · simpa [backend1, hv1_val] using hs1_len
  · intro i hi r hr
    obtain ⟨a_i, ha_eq, ha_val⟩ := hfirst_base i (by omega)
    have hlane_i : backend1.messages.val[i]! = wideLaneOfM31 a_i := by
      simpa [backend1, hv1_val] using hs1_base i (by omega) a_i ha_eq
    rw [hlane_i, wideLaneOfM31_getElem! a_i hr]
    congr 1
    have ha_len : a_i.val.length = 1024 := by
      have h1024 : (1024#usize).val = 1024 := rfl
      simpa [h1024] using a_i.property
    have hci : (c1.val[i]!).val = (noised_c1.c1[i]!).val := by
      simpa [Array.getElem!_Nat_eq] using h015 i hi
    have hlt_a : r < a_i.val.length := by omega
    have hlt_n : r < (noised_c1.c1[i]!).val.length := by rw [hEntry.noised_c1_len i hi]; exact hr
    rw [getElem!_eq_getElem_any a_i.val hlt_a, getElem!_eq_getElem_any (noised_c1.c1[i]!).val hlt_n]
    have hval_eq : a_i.val = (noised_c1.c1[i]!).val := ha_val.trans hci
    generalize a_i.val = l1 at hlt_a hval_eq ⊢
    subst hval_eq
    rfl
  · intro j hj r hr
    obtain ⟨a_j, ha_eq, ha_val⟩ := hfirst_base (16 + j) (by omega)
    have hlane_j : backend1.messages.val[16 + j]! = wideLaneOfM31 a_j := by
      simpa [backend1, hv1_val] using hs1_base (16 + j) (by omega) a_j ha_eq
    rw [hlane_j, wideLaneOfM31_getElem! a_j hr]
    congr 1
    have ha_len : a_j.val.length = 1024 := by
      have h1024 : (1024#usize).val = 1024 := rfl
      simpa [h1024] using a_j.property
    have hcj : (c1.val[16 + j]!).val = (mask_only[j]!).val := by
      simpa [Array.getElem!_Nat_eq] using h1625 j hj
    have hlt_a : r < a_j.val.length := by omega
    have hlt_m : r < (mask_only[j]!).val.length := by rw [hEntry.mask_only_len j hj]; exact hr
    rw [getElem!_eq_getElem_any a_j.val hlt_a, getElem!_eq_getElem_any (mask_only[j]!).val hlt_m]
    have hval_eq : a_j.val = (mask_only[j]!).val := ha_val.trans hcj
    generalize a_j.val = l1 at hlt_a hval_eq ⊢
    subst hval_eq
    rfl
  · intro r hr
    have hlane_28 : backend1.messages.val[28]! = wideLaneOfQM31 d_arr := by
      simpa [backend1, hv1_val] using hs1_28
    rw [hlane_28, wideLaneOfQM31_getElem! d_arr hr]
    congr 1
    have hd_len : d_arr.val.length = 1024 := by
      have h1024 : (1024#usize).val = 1024 := rfl
      simpa [h1024] using d_arr.property
    have hlt_d : r < d_arr.val.length := by omega
    rw [getElem!_eq_getElem_any d_arr.val hlt_d, getElem!_eq_getElem_any d_arr.val hlt_d]
  · exact hlanes1_val
  · rw [hwords1_len, hlanes1_dlen]
  · -- 9. Step through buildWithMaterialProgram → buildWithHelperModeProgram → Stage 6
    rw [hsrc]
    unfold buildWithMaterialProgram
    simp only [hlen_noised, hlen_comp, Bool.false_eq_true, ↓reduceIte,
      htrans, hne, hc1_from, result_program_ok]
    unfold buildWithHelperModeProgram
    simp only [hnoncanon, Bool.false_eq_true, ↓reduceIte, hfirst_ok, result_program_ok]
    unfold backendCommitC1Program
    dsimp only [dm0] at hs1_ok
    simp only [stage5Backend0, hs1_ok, result_program_ok, core.option.Option.take, some_or_some_eq]
    unfold commitmentNewSaltedProgram
    dsimp only [v1, dm0] at hlanes_ne henc1_ok
    simp only [hlanes_ne, Bool.false_eq_true, ↓reduceIte, hsalts_len, hfibre,
      hlanes1_ok, hw0_ok, hsaved0_ok, henc1_ok, hfilled_ok,
      core.result.Result.map_err, result_program_ok]
    have htag_c1 : aspis_core.r0.merkle.C1_TAG = 113#u8 := by
      unfold aspis_core.r0.merkle.C1_TAG; rfl
    rw [htag_c1]
    rw [(htree1_cps _).2]
    simp only [some_or_some_eq, core.result.Result.map_err, result_program_ok]
    rw [hroot1]
    simp only [result_program_ok, hpub_ok, core.result.Result.map_err]
    rw [(stage6_semantic_new_cps_eq H x (alloc.vec.Vec.deref pubVec) c1Root lenU32
      htry_u32 hpub_bytes hlen_u32_x _).2]
    simp only [hbytes0_ok, result_program_ok]
    rfl


private theorem m31_getElem!_inst_eq
    {I1 I2 : Inhabited aspis_core.field.M31}
    (l : List aspis_core.field.M31) (r : Nat) (hr : r < l.length) :
    @getElem! (List aspis_core.field.M31) Nat aspis_core.field.M31
      (fun l i => i < l.length) List.instGetElem?NatLtLength I1 l r =
    @getElem! (List aspis_core.field.M31) Nat aspis_core.field.M31
      (fun l i => i < l.length) List.instGetElem?NatLtLength I2 l r := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]

private theorem qm31_getElem!_inst_eq (_platform : I1.PlatformWord64)
    {I1 I2 : Inhabited aspis_core.field.QM31}
    (arr : Array aspis_core.field.QM31 1024#usize) (r : Nat) (hr : r < 1024) :
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31
      (fun l i => i < l.length) List.instGetElem?NatLtLength I1 arr.val r =
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31
      (fun l i => i < l.length) List.instGetElem?NatLtLength I2 arr.val r := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have hlt : r < arr.val.length := by have := arr.property; omega
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

private theorem canon_qm31_arr_transfer (platform : I1.PlatformWord64)
    {I1 I2 : Inhabited aspis_core.field.QM31}
    (arr : Array aspis_core.field.QM31 1024#usize)
    (h : ∀ r, r < 1024 → PVQM31.CanonQM31 (@getElem! (List aspis_core.field.QM31) Nat
      aspis_core.field.QM31 (fun l i => i < l.length) List.instGetElem?NatLtLength I1 arr.val r)) :
    ∀ r, r < 1024 → PVQM31.CanonQM31 (@getElem! (List aspis_core.field.QM31) Nat
      aspis_core.field.QM31 (fun l i => i < l.length) List.instGetElem?NatLtLength I2 arr.val r) := by
  intro r hr
  rw [← qm31_getElem!_inst_eq platform (I1 := I1) (I2 := I2) arr r hr]
  exact h r hr


private theorem vec_index_mut_29_ok (v : alloc.vec.Vec WideLane) (hv : v.val.length = 29)
    (idx : Usize) (hidx : idx.val < 29) :
    ∃ (a : WideLane) (back : WideLane → alloc.vec.Vec WideLane),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice WideLane) v idx = ok (a, back) ∧
      ∀ w : WideLane,
        (back w).val.length = 29 ∧
        ∀ i, i < 29 → (back w).val[i]! = if i = idx.val then w else v.val[i]! := by
  have hlt : idx.val < v.slice.val.length := by change idx.val < v.val.length; omega
  have hmut : Slice.index_mut_usize v.slice idx = ok (v.val[idx.val]!, Slice.set v.slice idx) := by
    have h1 : v.slice.val[idx.val]? = some (v.slice.val[idx.val]'hlt) := List.getElem?_eq_getElem hlt
    have h2 : v.val[idx.val]! = v.slice.val[idx.val]'hlt := getElem!_pos v.val idx.val (by omega)
    simp [Slice.index_mut_usize, Slice.index_usize, h1, h2, bind_tc_eq, bind_ok]
  refine ⟨v.val[idx.val]!, fun w => { slice := Slice.set v.slice idx w }, ?_, ?_⟩
  · unfold alloc.vec.Vec.index_mut
    dsimp only [core.slice.index.SliceIndexUsizeSlice, alloc.vec.Vec.deref_mut]
    unfold core.slice.index.Usize.index_mut
    rw [hmut]
    simp only [bind_tc_eq, bind_ok]
    rfl
  · intro w
    have hset_val : (Slice.set v.slice idx w).val = v.val.set idx.val w := by
      simp only [Slice.set, Slice.setAtNat, Slice.from_val]
      rfl
    have hslen : (Slice.set v.slice idx w).val.length = 29 := by
      rw [hset_val, List.length_set, hv]
    refine ⟨hslen, fun i hi => ?_⟩
    have hi_s : i < (Slice.set v.slice idx w).val.length := by omega
    have hi_v : i < v.val.length := by omega
    change (Slice.set v.slice idx w).val[i]! = _
    rw [getElem!_pos _ i hi_s]
    simp only [hset_val]
    by_cases heq : i = idx.val
    · subst heq
      simp only [List.getElem_set_self, ↓reduceIte]
    · simp only [List.getElem_set_ne (Ne.symm heq), heq, ↓reduceIte]
      exact (getElem!_pos v.val i hi_v).symm

private theorem wideExact_c2_clean (q : aspis_core.field.QM31) :
    ExtWideClean (wideExactOfQM31 q) := by
  simp [ExtWideClean, wideExactOfQM31, aspis_core.field.QM31.ZERO,
    aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]

private theorem s57EncodeC2_eq_fibre_s6_exact (guard2 : GuardLibraryRows2)
    (hAlloc : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (domain : host_commitment.EncodingDomain) (hdom : DomainLevelsOk domain)
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (messages0 : alloc.vec.Vec WideLane) (hmsg0 : messages0.val.length = 29)
    (h1 g_arr : Array aspis_core.field.QM31 1024#usize)
    (hh1_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 h1.val[r]!)
    (hg_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 g_arr.val[r]!)
    (v1_e : alloc.vec.Vec WideLane) (hv1_e_len : v1_e.val.length = 29)
    (hv1_26 : v1_e.val[26]! = wideLaneOfQM31 h1)
    (hv1_27 : v1_e.val[27]! = wideLaneOfQM31 g_arr)
    (lanes2 : alloc.vec.Vec Usize) (hlanes2_ok : host_commitment.commitment_lanes .C2 = ok (.Ok lanes2))
    (hlanes2_val : lanes2.val = c2Lanes)
    (words2 : alloc.vec.Vec host_commitment.Word) (saved2 : alloc.vec.Vec WideLane)
    (henc2_e : host_commitment.encode_lanes domain (alloc.vec.Vec.deref v1_e) .S2
      (alloc.vec.Vec.deref lanes2) (alloc.vec.Vec.new host_commitment.Word)
      (alloc.vec.Vec.new WideLane) = ok (.Ok (), words2, saved2))
    (rr : Ready) (u : Nat) :
    fibreModelBytes (alloc.vec.Vec.deref words2) (alloc.vec.Vec.deref lanes2) u =
      s57EncodeC2 domain messages0 g_arr rr (qm31ListToQ4 h1.val) u := by
  have h26v : (26#usize).val = 26 := rfl
  have h27v : (27#usize).val = 27 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have hq4_rt : q4ListToArray1024 (qm31ListToQ4 h1.val) = h1 :=
    q4ListToArray1024_qm31ListToQ4 (fun r hr => by
      have hc := hh1_canon r hr
      have h1024 : (1024#usize).val = 1024 := rfl
      have hlen : h1.val.length = 1024 := by simpa [h1024] using h1.property
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < h1.val.length),
        Option.getD_some] at hc ⊢
      exact hc)
  obtain ⟨a0, b0, hm0, hb0⟩ := vec_index_mut_29_ok messages0 hmsg0 26#usize (by omega)
  have hw0 : prover.write_extension a0 h1 = ok (wideLaneOfQM31 h1) :=
    write_extension_eq guard2.platform a0 h1 (canon_qm31_arr_transfer guard2.platform h1 hh1_canon)
  let m1 := b0 (wideLaneOfQM31 h1)
  have hm1_len : m1.val.length = 29 := (hb0 (wideLaneOfQM31 h1)).1
  obtain ⟨a1, b1, hm1, hb1⟩ := vec_index_mut_29_ok m1 hm1_len 27#usize (by omega)
  have hw1 : prover.write_extension a1 g_arr = ok (wideLaneOfQM31 g_arr) :=
    write_extension_eq guard2.platform a1 g_arr (canon_qm31_arr_transfer guard2.platform g_arr hg_canon)
  let v1_m := b1 (wideLaneOfQM31 g_arr)
  have hv1_m_len : v1_m.val.length = 29 := (hb1 (wideLaneOfQM31 g_arr)).1
  have hv1_m_26 : v1_m.val[26]! = wideLaneOfQM31 h1 := by
    have h1' := (hb1 (wideLaneOfQM31 g_arr)).2 26 (by omega)
    rw [h27v] at h1'; simp only [show (26 : Nat) ≠ 27 by omega, ↓reduceIte] at h1'
    have h0' := (hb0 (wideLaneOfQM31 h1)).2 26 (by omega)
    rw [h26v] at h0'; simp only [↓reduceIte] at h0'
    exact h1'.trans h0'
  have hv1_m_27 : v1_m.val[27]! = wideLaneOfQM31 g_arr := by
    have h1' := (hb1 (wideLaneOfQM31 g_arr)).2 27 (by omega)
    rw [h27v] at h1'; simp only [↓reduceIte] at h1'
    exact h1'
  have hlanes2_len_u : alloc.vec.Vec.len lanes2 = 2#usize := by
    apply UScalar.eq_of_val_eq
    change lanes2.val.length = (2#usize).val
    rw [hlanes2_val, h2v]; rfl
  have hreq_w : Stage57ExactAllocRequirements.tryReserveExact host_commitment.Word alloc.alloc.Global
      (alloc.vec.Vec.new host_commitment.Word) (alloc.vec.Vec.len lanes2) := by
    rw [hlanes2_len_u]
    exact ⟨rfl, Or.inr (Or.inl ⟨rfl, HEq.rfl, Or.inl rfl⟩)⟩
  obtain ⟨w0, hw0_ok⟩ := hAlloc.tryReserveExact _ _ _ _ hreq_w
  have hw0_eq : w0 = alloc.vec.Vec.new host_commitment.Word := by
    have hval := guard2.tryReserveContents host_commitment.Word alloc.alloc.Global
      (alloc.vec.Vec.new host_commitment.Word) w0 (alloc.vec.Vec.len lanes2) (.Ok ()) hw0_ok
    cases w0; congr 1; apply Slice.ext; exact hval
  subst hw0_eq
  have hreq_s : Stage57ExactAllocRequirements.tryReserveExact WideLane alloc.alloc.Global
      (alloc.vec.Vec.new WideLane) (alloc.vec.Vec.len lanes2) := by
    rw [hlanes2_len_u]
    exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, HEq.rfl, Or.inl rfl⟩))⟩
  obtain ⟨s0, hs0_ok⟩ := hAlloc.tryReserveExact _ _ _ _ hreq_s
  have hs0_eq : s0 = alloc.vec.Vec.new WideLane := by
    have hval := guard2.tryReserveContents WideLane alloc.alloc.Global
      (alloc.vec.Vec.new WideLane) s0 (alloc.vec.Vec.len lanes2) (.Ok ()) hs0_ok
    cases s0; congr 1; apply Slice.ext; exact hval
  subst hs0_eq
  have hdv_m : (alloc.vec.Vec.deref v1_m).val = v1_m.val := by simp [alloc.vec.Vec.deref]
  have hdv_e : (alloc.vec.Vec.deref v1_e).val = v1_e.val := by simp [alloc.vec.Vec.deref]
  have h26_eq : Slice.index_usize (alloc.vec.Vec.deref v1_m) 26#usize =
      Slice.index_usize (alloc.vec.Vec.deref v1_e) 26#usize := by
    have hlt_m : 26 < v1_m.val.length := by omega
    have hlt_e : 26 < v1_e.val.length := by omega
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hdv_m, hdv_e, h26v,
      List.getElem?_eq_getElem hlt_m, List.getElem?_eq_getElem hlt_e]
    congr 1
    rw [← getElem!_pos v1_m.val 26 hlt_m, ← getElem!_pos v1_e.val 26 hlt_e, hv1_m_26, hv1_26]
  have h27_eq : Slice.index_usize (alloc.vec.Vec.deref v1_m) 27#usize =
      Slice.index_usize (alloc.vec.Vec.deref v1_e) 27#usize := by
    have hlt_m : 27 < v1_m.val.length := by omega
    have hlt_e : 27 < v1_e.val.length := by omega
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hdv_m, hdv_e, h27v,
      List.getElem?_eq_getElem hlt_m, List.getElem?_eq_getElem hlt_e]
    congr 1
    rw [← getElem!_pos v1_m.val 27 hlt_m, ← getElem!_pos v1_e.val 27 hlt_e, hv1_m_27, hv1_27]
  have henc_agree := encode_lanes_c2_eq_of_lane_agree guard2.platform domain .S2
    (alloc.vec.Vec.deref v1_m) (alloc.vec.Vec.deref v1_e) (alloc.vec.Vec.deref lanes2)
    (by simp [alloc.vec.Vec.deref, hlanes2_val, c2Lanes]) h26_eq h27_eq
    (alloc.vec.Vec.new host_commitment.Word) (alloc.vec.Vec.new WideLane)
  have henc2_m : host_commitment.encode_lanes domain (alloc.vec.Vec.deref v1_m) .S2
      (alloc.vec.Vec.deref lanes2) (alloc.vec.Vec.new host_commitment.Word)
      (alloc.vec.Vec.new WideLane) = ok (.Ok (), words2, saved2) :=
    henc_agree.trans henc2_e
  unfold s57EncodeC2
  rw [hq4_rt]
  let r : Result Bytes := do
    let p0 ← alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
      messages0 26#usize
    let a2 ← prover.write_extension p0.1 h1
    let p1 ← alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
      (p0.2 a2) 27#usize
    let a5 ← prover.write_extension p1.1 g_arr
    let v1 := p1.2 a5
    let rlanes ← host_commitment.commitment_lanes .C2
    match rlanes with
    | .Err _ => fail .panic
    | .Ok lanes =>
      let r1 ← alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new host_commitment.Word) (alloc.vec.Vec.len lanes)
      let r2 ← alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize))
        (alloc.vec.Vec.len lanes)
      let p3 ← host_commitment.encode_lanes domain (alloc.vec.Vec.deref v1) .S2
        (alloc.vec.Vec.deref lanes) r1.2 r2.2
      match p3.1 with
      | .Err _ => fail .panic
      | .Ok () => ok (fibreModelBytes (alloc.vec.Vec.deref p3.2.1) (alloc.vec.Vec.deref lanes) u)
  have hcomp : r = ok (fibreModelBytes (alloc.vec.Vec.deref words2) (alloc.vec.Vec.deref lanes2) u) := by
    dsimp only [r]
    rw [hm0]; simp only [bind_tc_eq, bind_ok]
    rw [hw0]; simp only [bind_tc_eq, bind_ok]
    have hm1_def : b0 (wideLaneOfQM31 h1) = m1 := rfl
    rw [hm1_def, hm1]; simp only [bind_tc_eq, bind_ok]
    rw [hw1]; simp only [bind_tc_eq, bind_ok]
    have hv1m_def : b1 (wideLaneOfQM31 g_arr) = v1_m := rfl
    rw [hv1m_def, hlanes2_ok]; simp only [bind_tc_eq, bind_ok]
    rw [hw0_ok]; simp only [bind_tc_eq, bind_ok]
    rw [hs0_ok]; simp only [bind_tc_eq, bind_ok]
    rw [henc2_m]; simp only [bind_tc_eq, bind_ok]
  have hex : ∃ bs, r = ok bs := ⟨_, hcomp⟩
  classical
  change fibreModelBytes (alloc.vec.Vec.deref words2) (alloc.vec.Vec.deref lanes2) u =
    if h : ∃ bs, r = ok bs then Classical.choose h else []
  rw [dite_eq_left hex]
  exact Result.ok_injective (hcomp.symm.trans (Classical.choose_spec hex))

theorem stage6_c2_commit_step_exact
    (guard2 : GuardLibraryRows2)
    (hAlloc : NativeAllocationSuccess Stage57ExactAllocRequirements)
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec WideLane}
    {ready : Ready} {pad : Semantic.Padding}
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (H : Hash) (a : Nat)
    (backend1 : prover.Backend Hash)
    (hb1_hash : backend1.hash = H)
    (hb1_dom : backend1.domain = domain)
    (hb1_var : backend1.variant = .S2)
    (hb1_c2salts : backend1.c2_salts = some c2_salts)
    (hb1_mlen : backend1.messages.val.length = 29)
    (hb1_015 : ∀ i, i < 16 → ∀ r, r < 1024 →
      (backend1.messages.val[i]!).val[r]! = wideExactOfM31 ((noised_c1.c1[i]!).val[r]!))
    (hb1_1625 : ∀ j, j < 10 → ∀ r, r < 1024 →
      (backend1.messages.val[16 + j]!).val[r]! = wideExactOfM31 ((mask_only[j]!).val[r]!))
    (hb1_28 : ∀ r, r < 1024 →
      (backend1.messages.val[28]!).val[r]! = wideExactOfQM31 (d_arr.val[r]!))
    (h1 : Array aspis_core.field.QM31 1024#usize)
    (hh1_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 h1.val[r]!) :
    let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let hs := qm31ListToQ4 h1.val
    let d2 := Semantic.c2Input a ready hs (fun _ => s57EncodeC2 domain messages0 g_arr (restrictReady ready))
    let c2Root := Semantic.root x H d2 18
    ∃ (comm2 : host_commitment.Commitment) (backend2 : prover.Backend Hash),
      backend2.hash = H ∧
      backend2.domain = domain ∧
      backend2.variant = .S2 ∧
      backend2.c1 = backend1.c1 ∧
      backend2.c2 = some comm2 ∧
      backend2.messages.val.length = 29 ∧
      (∀ (l : Fin 29) (j : Fin 1024),
        wideExactEqE5 ((backend2.messages.val[l.val]!).val[j.val]!)
          (s57ColumnsModel noised_c1 mask_only d_arr g_arr hs l j)) ∧
      comm2.lanes.val = c2Lanes ∧
      comm2.words.val.length = 2 ∧
      (∀ w ∈ comm2.words.val,
        match w with
        | host_commitment.Word.Base v => v.val.length = 2 ^ 20
        | host_commitment.Word.Secure v => v.val.length = 2 ^ 20) ∧
      (∀ u, u < 2 ^ 18 →
        fibreModelBytes (alloc.vec.Vec.deref comm2.words) (alloc.vec.Vec.deref comm2.lanes) u =
          d2.payload u) ∧
      comm2.private_salts = some c2_salts ∧
      comm2.tree.levels.val.length = 19 ∧
      (∀ lv, lv < 19 → (comm2.tree.levels.val[lv]!).val.length = 2 ^ (18 - lv)) ∧
      (∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
        (comm2.tree.levels.val[lv]!).val[j]! =
          sourceState (iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2) lv j)) ∧
      ∀ {A : Type}
        (cont : (core.result.Result (Array U8 32#usize) r1_wire.Error) × prover.Backend Hash →
          Program Bytes State (Result A)),
        (eval H (backendCommitC2Program backend1 (Array.make 2#usize [h1, g_arr]) cont)).2 =
          (eval H (cont (.Ok (sourceState c2Root), backend2))).2 := by
  intro x hs d2 c2Root
  have h0v : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h26v : (26#usize).val = 26 := rfl
  have h27v : (27#usize).val = 27 := rfl
  have h29v : (29#usize).val = 29 := rfl
  have h1024v : (1024#usize).val = 1024 := rfl
  have hcols0 : Array.index_usize (Array.make 2#usize [h1, g_arr]) 0#usize = ok h1 := by
    simp [Array.index_usize, h0v]
  have hcols1 : Array.index_usize (Array.make 2#usize [h1, g_arr]) 1#usize = ok g_arr := by
    simp [Array.index_usize, h1v]
  obtain ⟨a0, b0, hmut0, hb0⟩ := vec_index_mut_29_ok backend1.messages hb1_mlen 26#usize (by omega)
  have hw0 : prover.write_extension a0 h1 = ok (wideLaneOfQM31 h1) :=
    write_extension_eq guard2.platform a0 h1 (canon_qm31_arr_transfer guard2.platform h1 hh1_canon)
  let m1 := b0 (wideLaneOfQM31 h1)
  have hm1_len : m1.val.length = 29 := (hb0 (wideLaneOfQM31 h1)).1
  obtain ⟨a1, b1, hmut1, hb1⟩ := vec_index_mut_29_ok m1 hm1_len 27#usize (by omega)
  have hw1 : prover.write_extension a1 g_arr = ok (wideLaneOfQM31 g_arr) :=
    write_extension_eq guard2.platform a1 g_arr (canon_qm31_arr_transfer guard2.platform g_arr hEntry.g_canon)
  let v1 := b1 (wideLaneOfQM31 g_arr)
  have hv1_len : v1.val.length = 29 := (hb1 (wideLaneOfQM31 g_arr)).1
  have hv1_dval : (alloc.vec.Vec.deref v1).val = v1.val := by simp [alloc.vec.Vec.deref]
  have hv1_dlen : (alloc.vec.Vec.deref v1).val.length = 29 := by rw [hv1_dval]; exact hv1_len
  have hv1_get : ∀ i, i < 29 →
      v1.val[i]! = if i = 27 then wideLaneOfQM31 g_arr
                   else if i = 26 then wideLaneOfQM31 h1
                   else backend1.messages.val[i]! := by
    intro i hi
    have h1' := (hb1 (wideLaneOfQM31 g_arr)).2 i hi
    rw [h27v] at h1'
    by_cases h27 : i = 27
    · subst h27; simpa using h1'
    · rw [ite_eq_right h27] at h1' ⊢
      have h0' := (hb0 (wideLaneOfQM31 h1)).2 i hi
      rw [h26v] at h0'
      exact h1'.trans h0'
  have hv1_26 : v1.val[26]! = wideLaneOfQM31 h1 := by simpa using hv1_get 26 (by omega)
  have hv1_27 : v1.val[27]! = wideLaneOfQM31 g_arr := by simpa using hv1_get 27 (by omega)
  have hlanes_ne : (Slice.len (alloc.vec.Vec.deref v1) != aspis_core.r0.opening.LANES) = false := by
    have : Slice.len (alloc.vec.Vec.deref v1) = aspis_core.r0.opening.LANES := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, aspis_core.r0.opening.LANES, hv1_dlen, h29v]
    simp [this]
  have hsalts_len : host_commitment.PrivateSalts.len c2_salts = ok 262144#usize := by
    unfold host_commitment.PrivateSalts.len
    congr 1; apply UScalar.eq_of_val_eq
    change c2_salts.val.length = (262144#usize).val
    have h262 : (262144#usize).val = 2 ^ 18 := by decide
    rw [hEntry.c2_salts_len, h262]
  have hfibre := S57.fibre_count_eq guard2.platform
  obtain ⟨lanes2, hlanes2_ok, hlanes2_val⟩ := commitment_lanes_c2_ok_exact guard2 hAlloc
  have hlanes2_len_u : alloc.vec.Vec.len lanes2 = 2#usize := by
    apply UScalar.eq_of_val_eq
    change lanes2.val.length = (2#usize).val
    rw [hlanes2_val, h2v]; rfl
  have hreq_w : Stage57ExactAllocRequirements.tryReserveExact host_commitment.Word alloc.alloc.Global
      (alloc.vec.Vec.new host_commitment.Word) (alloc.vec.Vec.len lanes2) := by
    rw [hlanes2_len_u]; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, HEq.rfl, Or.inl rfl⟩)⟩
  obtain ⟨w0, hw0_ok⟩ := hAlloc.tryReserveExact _ _ _ _ hreq_w
  have hw0_eq : w0 = alloc.vec.Vec.new host_commitment.Word := by
    have hval := guard2.tryReserveContents host_commitment.Word alloc.alloc.Global
      (alloc.vec.Vec.new host_commitment.Word) w0 (alloc.vec.Vec.len lanes2) (.Ok ()) hw0_ok
    cases w0; congr 1; apply Slice.ext; exact hval
  subst hw0_eq
  have hreq_s : Stage57ExactAllocRequirements.tryReserveExact WideLane alloc.alloc.Global
      (alloc.vec.Vec.new WideLane) (alloc.vec.Vec.len lanes2) := by
    rw [hlanes2_len_u]; exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, HEq.rfl, Or.inl rfl⟩))⟩
  obtain ⟨saved0, hsaved0_ok⟩ := hAlloc.tryReserveExact _ _ _ _ hreq_s
  have hsaved0_eq : saved0 = alloc.vec.Vec.new WideLane := by
    have hval := guard2.tryReserveContents WideLane alloc.alloc.Global
      (alloc.vec.Vec.new WideLane) saved0 (alloc.vec.Vec.len lanes2) (.Ok ()) hsaved0_ok
    cases saved0; congr 1; apply Slice.ext; exact hval
  subst hsaved0_eq
  have hlanes2_dlen : (alloc.vec.Vec.deref lanes2).val.length = 2 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes2_val]; rfl
  have hlanes2_lt : ∀ j, j < (alloc.vec.Vec.deref lanes2).val.length →
      (alloc.vec.Vec.deref lanes2).val[j]!.val < 29 := by
    intro j hj
    have hv : (alloc.vec.Vec.deref lanes2).val = c2Lanes := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes2_val]
    rw [hv] at hj ⊢
    match j with
    | 0 => simp [c2Lanes, h26v]
    | 1 => simp [c2Lanes, h27v]
    | n + 2 => simp [c2Lanes] at hj
  have hclean2 : ∀ j, j < (alloc.vec.Vec.deref lanes2).val.length →
      let l := ((alloc.vec.Vec.deref lanes2).val[j]!).val
      let arr := (alloc.vec.Vec.deref v1).val[l]!
      (l < 26 → ∀ r, r < 1024 → BaseWideClean arr.val[r]!) ∧
      (26 ≤ l → ∀ r, r < 1024 → ExtWideClean arr.val[r]!) := by
    intro j hj
    have hv : (alloc.vec.Vec.deref lanes2).val = c2Lanes := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes2_val]
    have hdv1 : (alloc.vec.Vec.deref v1).val = v1.val := hv1_dval
    dsimp only; rw [hv, hdv1]
    rw [hlanes2_dlen] at hj
    match j with
    | 0 =>
      constructor
      · intro hlt; exfalso; simp [c2Lanes, h26v] at hlt
      · intro _ r hr
        have hl : (c2Lanes[0]!).val = 26 := by simp [c2Lanes, h26v]
        rw [hl, hv1_26, wideLaneOfQM31_getElem! h1 hr]
        exact wideExact_c2_clean _
    | 1 =>
      constructor
      · intro hlt; exfalso; simp [c2Lanes, h27v] at hlt
      · intro _ r hr
        have hl : (c2Lanes[1]!).val = 27 := by simp [c2Lanes, h27v]
        rw [hl, hv1_27, wideLaneOfQM31_getElem! g_arr hr]
        exact wideExact_c2_clean _
    | n + 2 => omega
  obtain ⟨words2, saved2, henc2_ok, hwords2_len, _, hwords2_shape⟩ :=
    encode_lanes_total_exact guard2 hAlloc domain hEntry.domain_ok hdom_xy
      (alloc.vec.Vec.deref v1) hv1_dlen (alloc.vec.Vec.deref lanes2) (by omega) hlanes2_lt hclean2
      (alloc.vec.Vec.new host_commitment.Word) rfl (alloc.vec.Vec.new WideLane) rfl
  have hpay2 : ∀ u, u < 2 ^ 18 →
      fibreModelBytes (alloc.vec.Vec.deref words2) (alloc.vec.Vec.deref lanes2) u = d2.payload u :=
    fun u _ => s57EncodeC2_eq_fibre_s6_exact guard2 hAlloc domain hEntry.domain_ok hdom_xy messages0
      hEntry.messages0_len h1 g_arr hh1_canon hEntry.g_canon v1 hv1_len hv1_26 hv1_27
      lanes2 hlanes2_ok hlanes2_val words2 saved2 henc2_ok (restrictReady ready) u
  have hsalts2 := c2_salts_matches_model a hs (fun _ => s57EncodeC2 domain messages0 g_arr (restrictReady ready)) hEntry
  obtain ⟨initLeaves, hfilled_ok, hinit_len⟩ := heap_filled_32bytes_ok_exact guard2.platform hAlloc
  have hwords2_dlen : 2 ≤ (alloc.vec.Vec.deref words2).val.length := by
    have h1' := hwords2_len
    simp only [alloc.vec.Vec.deref, Slice.from_val] at h1' ⊢
    rw [h1', hlanes2_val]; decide
  have hsec_lane : ∀ j, j < 2 → 26 ≤ (alloc.vec.Vec.deref lanes2).val[j]!.val := by
    intro j hj
    have hv : (alloc.vec.Vec.deref lanes2).val = c2Lanes := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes2_val]
    rw [hv]
    match j with
    | 0 => simp [c2Lanes, h26v]
    | 1 => simp [c2Lanes, h27v]
    | n + 2 => omega
  have hsec_word : ∀ j, j < 2 → ∃ v : alloc.vec.Vec aspis_core.field.QM31,
      (alloc.vec.Vec.deref words2).val[j]! = .Secure v ∧ 2 ^ 20 ≤ v.val.length := by
    intro j hj
    obtain ⟨v, hv_eq, hv_len⟩ := (hwords2_shape j (by rw [hlanes2_dlen]; omega)).2 (hsec_lane j hj)
    exact ⟨v, by simpa [alloc.vec.Vec.deref, Slice.from_val] using hv_eq, by omega⟩
  obtain ⟨tree2, htree2_len, htree2_llen, htree2_node, htree2_18, htree2_cps⟩ :=
    stage6_c2_tree_all_levels_cps_eq guard2.platform H x
      (alloc.vec.Vec.deref lanes2) (alloc.vec.Vec.deref words2)
      hlanes2_dlen hwords2_dlen hsec_lane hsec_word
      c2_salts d2 hpay2 hsalts2 initLeaves hinit_len
  let comm2 : host_commitment.Commitment := {
    time := .C2, lanes := lanes2, messages := saved2, words := words2,
    tree := tree2, private_salts := some c2_salts
  }
  have hroot2 : host_commitment.Commitment.root comm2 = ok (sourceState c2Root) :=
    commitment_root_of_level18 guard2.platform comm2 (sourceState c2Root) htree2_len htree2_18
  let backend2 : prover.Backend Hash := {
    backend1 with messages := v1, c2 := some comm2, c2_salts := none
  }
  have hmsg_e5 : ∀ (l : Fin 29) (j : Fin 1024),
      wideExactEqE5 ((backend2.messages.val[l.val]!).val[j.val]!)
        (s57ColumnsModel noised_c1 mask_only d_arr g_arr hs l j) := by
    intro l j
    change wideExactEqE5 ((v1.val[l.val]!).val[j.val]!) _
    rw [hv1_get l.val l.isLt]
    unfold s57ColumnsModel
    by_cases hl16 : l.val < 16
    · simp only [show l.val ≠ 27 by omega, show l.val ≠ 26 by omega, ↓reduceIte, hl16, ↓reduceDIte]
      rw [hb1_015 l.val hl16 j.val j.isLt]
      have hlen_l : (noised_c1.c1[l.val]!).val.length = 1024 := hEntry.noised_c1_len l.val hl16
      have hcn : (noised_c1.c1[l.val]!).val[j.val]!.val < 2147483647 := hEntry.noised_c1_canon l.val hl16 j.val j.isLt
      have heq := wideExactEqE5_of_m31 hcn
      rw [m31_getElem!_inst_eq (noised_c1.c1[l.val]!).val j.val (by omega)] at heq ⊢
      exact heq
    · by_cases hl26 : l.val < 26
      · simp only [show l.val ≠ 27 by omega, show l.val ≠ 26 by omega, ↓reduceIte, hl16, hl26, ↓reduceDIte]
        have h16eq : 16 + (l.val - 16) = l.val := by omega
        have hb' := hb1_1625 (l.val - 16) (by omega) j.val j.isLt
        rw [h16eq] at hb'
        rw [hb']
        have hlen_m : (mask_only[l.val - 16]!).val.length = 1024 := hEntry.mask_only_len (l.val - 16) (by omega)
        have hcm : (mask_only[l.val - 16]!).val[j.val]!.val < 2147483647 :=
          hEntry.mask_only_canon (l.val - 16) (by omega) j.val j.isLt
        have heq := wideExactEqE5_of_m31 hcm
        rw [m31_getElem!_inst_eq (mask_only[l.val - 16]!).val j.val (by omega)] at heq ⊢
        exact heq
      · by_cases h26 : l.val = 26
        · simp only [h26, show (26 : Nat) ≠ 27 by decide, show ¬ (26 : Nat) < 16 by decide,
            show ¬ (26 : Nat) < 26 by decide, ↓reduceIte, ↓reduceDIte]
          rw [wideLaneOfQM31_getElem! h1 j.isLt]
          have hget : hs.getD j.val Semantic.zero = qm31ToQ4 (h1.val[j.val]!) := by
            have hh1_len : h1.val.length = 1024 := by simpa [h1024v] using h1.property
            have hlt : j.val < (qm31ListToQ4 h1.val).length := by simp [qm31ListToQ4, hh1_len, j.isLt]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            simp only [Option.getD_some, qm31ListToQ4, List.getElem_map]
            congr 1
            exact (getElem!_pos h1.val j.val (by omega)).symm
          rw [hget, q4ToE5_qm31ToQ4]
          rw [qm31_getElem!_inst_eq guard2.platform h1 j.val j.isLt]
          exact wideExactEqE5_of_qm31 (hh1_canon j.val j.isLt)
        · by_cases h27 : l.val = 27
          · simp only [h27, ↓reduceIte, show ¬ (27 : Nat) < 16 by decide,
              show ¬ (27 : Nat) < 26 by decide, show (27 : Nat) ≠ 26 by decide, ↓reduceDIte]
            rw [wideLaneOfQM31_getElem! g_arr j.isLt]
            rw [qm31_getElem!_inst_eq guard2.platform g_arr j.val j.isLt]
            exact wideExactEqE5_of_qm31 (hEntry.g_canon j.val j.isLt)
          · have h28 : l.val = 28 := by omega
            simp only [h28, ↓reduceIte, show (28 : Nat) ≠ 27 by decide, show (28 : Nat) ≠ 26 by decide,
              show ¬ (28 : Nat) < 16 by decide, show ¬ (28 : Nat) < 26 by decide, ↓reduceDIte]
            rw [hb1_28 j.val j.isLt]
            have heq := wideExactEqE5_of_qm31 (hEntry.d_canon j.val j.isLt)
            rw [qm31_getElem!_inst_eq guard2.platform d_arr j.val j.isLt] at heq ⊢
            exact heq
  have hcomm2_words_ok : ∀ w ∈ comm2.words.val,
      match w with
      | host_commitment.Word.Base v => v.val.length = 2 ^ 20
      | host_commitment.Word.Secure v => v.val.length = 2 ^ 20 := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have hj2 : j < 2 := by
      have hl : comm2.words.val.length = 2 := by rw [hwords2_len, hlanes2_dlen]
      omega
    have hpos : words2.val[j]! = comm2.words.val[j]'hj := by
      simp [comm2, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    obtain ⟨v, hv_eq, hv_len⟩ := (hwords2_shape j (by rw [hlanes2_dlen]; omega)).2 (hsec_lane j hj2)
    rw [← hpos, hv_eq]; exact hv_len
  refine ⟨comm2, backend2, hb1_hash, hb1_dom, hb1_var, rfl, rfl, hv1_len, hmsg_e5,
    hlanes2_val, by rw [hwords2_len, hlanes2_dlen], hcomm2_words_ok, hpay2, rfl, htree2_len, htree2_llen, htree2_node, ?_⟩
  intro A cont
  unfold backendCommitC2Program
  rw [hmut0, result_program_ok]; dsimp only
  rw [hcols0, result_program_ok, hw0, result_program_ok]
  have hm1_def : b0 (wideLaneOfQM31 h1) = m1 := rfl
  rw [hm1_def, hmut1, result_program_ok]; dsimp only
  rw [hcols1, result_program_ok, hw1, result_program_ok]
  have hv1_def : b1 (wideLaneOfQM31 g_arr) = v1 := rfl
  rw [hv1_def, hb1_c2salts, hb1_dom, hb1_var]
  simp only [core.option.Option.take, some_or_some_eq, result_program_ok]
  unfold commitmentNewSaltedProgram
  rw [hlanes_ne]
  simp only [Bool.false_eq_true, ↓reduceIte, hsalts_len, hfibre, hlanes2_ok, hw0_ok, hsaved0_ok,
    henc2_ok, hfilled_ok, core.result.Result.map_err, result_program_ok]
  have htag_c2 : aspis_core.r0.merkle.C2_TAG = 241#u8 := by
    unfold aspis_core.r0.merkle.C2_TAG; rfl
  rw [htag_c2]
  rw [(htree2_cps _).2]
  simp only [some_or_some_eq, core.result.Result.map_err, result_program_ok]
  rw [hroot2, result_program_ok]
  simp only [backend2, comm2, hb1_dom, hb1_var]


#print axioms encoding_domain_encode_total_gen_exact
#print axioms encode_lanes_total_exact
#print axioms stage5_exec_forward_exact
#print axioms stage6_c2_commit_step_exact

end AspisE2E.ExactAlloc
end
