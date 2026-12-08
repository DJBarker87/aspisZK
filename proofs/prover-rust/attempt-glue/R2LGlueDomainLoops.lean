import R2LGlueDomainPt
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open PTOP.R2L PTOP.Satisfier PTOP.Satisfier.Native

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

local instance : Inhabited (aspis_core.r0.domain.Point aspis_core.field.M31) :=
  ⟨{ x := aspis_core.field.M31.ZERO, y := aspis_core.field.M31.ZERO }⟩

theorem fibre_count_eq (_platform : I1.PlatformWord64) :
    aspis_core.r0.FIBRE_COUNT = ok 262144#usize := by
  unfold aspis_core.r0.FIBRE_COUNT
  exact PlatformWord.usize_shiftLeft_iscalar_eq 1#usize 18#i32
    (by decide) (by decide) (by decide) 262144#usize (by decide)

/-! ## 4. `DomainValuesOk` and `domain_new_values_ok` -/

/-- Exact value invariant for `host_commitment.EncodingDomain.new` aligned with `Native.queryPoint`. -/
structure DomainValuesOk (dom : host_commitment.EncodingDomain) : Prop where
  xy_len : dom.xy.val.length = 2 ^ 18
  xy_val : ∀ u, u < 2 ^ 18 →
    CanonM31 dom.xy.val[u]!.x ∧ CanonM31 dom.xy.val[u]!.y ∧
    (FieldInstanceVb.embed (PVQM31.absM31 dom.xy.val[u]!.x),
     FieldInstanceVb.embed (PVQM31.absM31 dom.xy.val[u]!.y)) = Native.queryPoint u
  levels_len : dom.levels.val.length = 9
  level_len : ∀ d, d < 9 → (dom.levels.val[d]!).val.length = 2 ^ (18 - d)
  level_canon : ∀ d, d < 9 → ∀ u, u < 2 ^ (18 - d) → CanonM31 (dom.levels.val[d]!).val[u]!
  level0_val : ∀ u, u < 2 ^ 18 →
    let qx : MF := (Native.queryPoint u).1
    FieldInstanceVb.embed (PVQM31.absM31 (dom.levels.val[0]!).val[u]!) =
      2 * qx * qx - 1
  level_step : ∀ d, d < 8 → ∀ u, u < 2 ^ (18 - d) →
    FieldInstanceVb.embed (PVQM31.absM31 (dom.levels.val[d + 1]!).val[u / 2]!) =
      2 * FieldInstanceVb.embed (PVQM31.absM31 (dom.levels.val[d]!).val[u]!) *
          FieldInstanceVb.embed (PVQM31.absM31 (dom.levels.val[d]!).val[u]!) - 1

theorem heap_filled_ok_len {T : Type} (inst : core.marker.Copy T) (n : Usize) (v : T)
    (hclone : inst.cloneInst.clone v = ok v)
    (out : alloc.vec.Vec T) (h : aspis_core.r0.heap.filled inst n v = ok (.Ok out)) :
    out.val.length = n.val := by
  unfold aspis_core.r0.heap.filled at h
  obtain ⟨⟨r, vec⟩, hres, h⟩ := I1.bind_returns _ _ _ h
  cases r with
  | Err e =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
      core.convert.FromSame.from] at h
  | Ok u =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨out1, hrz, h⟩ := I1.bind_returns _ _ _ h
    have hout : out1 = out := by
      have h1 : core.result.Result.Ok out1 = core.result.Result.Ok out := Result.ok_injective h
      cases h1; rfl
    subst hout
    obtain ⟨out2, hrz2, hval2⟩ := I2.spec_to_ok29 (alloc.vec.Vec.resize_spec inst.cloneInst vec n v hclone)
    have h12 : out1 = out2 := Result.ok_injective (hrz.symm.trans hrz2)
    rw [h12, hval2]; simp [List.resize]; omega

theorem fill_domain_points_loop_ok (platform : I1.PlatformWord64)
    (hrev : StdU32ReverseBitsRow) :
    ∀ (k : Nat) (xy : Slice (aspis_core.r0.domain.Point aspis_core.field.M31)) (u : Usize),
      xy.val.length = 2 ^ 18 → u.val + k = 2 ^ 18 →
      (∀ i, i < u.val → CanonM31 xy.val[i]!.x ∧ CanonM31 xy.val[i]!.y ∧
        (FieldInstanceVb.embed (PVQM31.absM31 xy.val[i]!.x),
         FieldInstanceVb.embed (PVQM31.absM31 xy.val[i]!.y)) = Native.queryPoint i) →
      ∃ out, host_commitment.fill_domain_points_loop xy u = ok (.Ok (), out) ∧
        out.val.length = 2 ^ 18 ∧
        ∀ i, i < 2 ^ 18 → CanonM31 out.val[i]!.x ∧ CanonM31 out.val[i]!.y ∧
          (FieldInstanceVb.embed (PVQM31.absM31 out.val[i]!.x),
           FieldInstanceVb.embed (PVQM31.absM31 out.val[i]!.y)) = Native.queryPoint i := by
  intro k
  induction k with
  | zero =>
    intro xy u hlen hu hpre
    have hnot : ¬ (u < Slice.len xy) := by change ¬ (u.val < xy.val.length); omega
    refine ⟨xy, ?_, hlen, fun i hi => hpre i (by omega)⟩
    unfold host_commitment.fill_domain_points_loop
    rw [loop]
    unfold host_commitment.fill_domain_points_loop.body
    simp [hnot, bind_ok]
  | succ m ih =>
    intro xy u hlen hu hpre
    have hlt : u < Slice.len xy := by change u.val < xy.val.length; omega
    have hfi : aspis_core.r0.domain.FibreIndex.new u = ok (.Ok u) := by
      unfold aspis_core.r0.domain.FibreIndex.new
      have hfc : aspis_core.r0.FIBRE_COUNT = ok 262144#usize := fibre_count_eq platform
      have h262 : (262144#usize).val = 262144 := rfl
      have hu' : u < 262144#usize := by
        change u.val < (262144#usize).val; omega
      rw [hfc]; simp only [bind_ok, ite_eq_left hu']
    obtain ⟨p, hp_eq, hpx, hpy, hpv⟩ := fibre_point_m31_eq_queryPoint platform hrev u (by omega)
    obtain ⟨s, hs_eq, hs_len, hs_get⟩ : ∃ s, Slice.update xy u p = ok s ∧
        s.val.length = 2 ^ 18 ∧ ∀ i, i < 2 ^ 18 → s.val[i]! = if i = u.val then p else xy.val[i]! := by
      obtain ⟨s, hs, hs_val⟩ := I2.spec_to_ok29 (Slice.update_spec xy u p
        (by simpa [Slice.length] using (show u.val < xy.val.length by omega)))
      have hs_list : s.val = xy.val.set u.val p := by
        rw [hs_val, Slice.set_val_eq]
      refine ⟨s, hs, by rw [hs_list, List.length_set, hlen], fun i hi => ?_⟩
      rw [hs_list]
      · by_cases hiu : i = u.val
        · subst hiu
          rw [getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]; simp
        · rw [getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (Ne.symm hiu),
              ← getElem!_pos xy.val i (by omega)]; simp [hiu]
    have hu1 : (Usize.wrapping_add u 1#usize).val = u.val + 1 := usize_add1_val platform u (by omega)
    obtain ⟨out, hloop, hout_len, hout_val⟩ := ih s (Usize.wrapping_add u 1#usize) hs_len
      (by rw [hu1]; omega) (fun i hi => by
        rw [hs_get i (by omega)]
        by_cases hiu : i = u.val
        · subst hiu; simp [hpx, hpy, hpv]
        · simp only [hiu, ↓reduceIte]; exact hpre i (by rw [hu1] at hi; omega))
    refine ⟨out, ?_, hout_len, hout_val⟩
    unfold host_commitment.fill_domain_points_loop
    rw [loop]
    have hbody : host_commitment.fill_domain_points_loop.body xy u =
        ok (ControlFlow.cont (s, Usize.wrapping_add u 1#usize)) := by
      unfold host_commitment.fill_domain_points_loop.body
      simp only [ite_eq_left hlt, hfi, core.result.Result.Insts.CoreOpsTry.branch,
        hp_eq, hs_eq, lift, bind_ok]
    simp only [hbody, bind_ok]; exact hloop

private theorem m31_double_sq_sub_one (x : aspis_core.field.M31) (hx : CanonM31 x) :
    ∃ r, (do
      let m ← aspis_core.field.M31.mul x x
      let m1 ← aspis_core.field.M31.double m
      aspis_core.field.M31.sub m1 aspis_core.field.M31.ONE) = ok r ∧
      CanonM31 r ∧
      PVQM31.absM31 r = 2 * PVQM31.absM31 x * PVQM31.absM31 x - 1 := by
  obtain ⟨m, hm, hmc, hmv⟩ := PVQM31.m31_mul_refines x x hx hx
  obtain ⟨m1, hm1, hm1c, hm1v⟩ := m31_double_refines_dn m hmc
  obtain ⟨r, hr, hrc, hrv⟩ := PVQM31.m31_sub_refines m1 aspis_core.field.M31.ONE hm1c
    (show aspis_core.field.M31.ONE.val < 2147483647 by unfold aspis_core.field.M31.ONE; decide)
  refine ⟨r, by simp [hm, hm1, hr, bind_ok], hrc, ?_⟩
  rw [hrv, hm1v, hmv]
  have h1 : PVQM31.absM31 aspis_core.field.M31.ONE = 1 := by
    unfold PVQM31.absM31 aspis_core.field.M31.ONE; rfl
  rw [h1]; ring

theorem domain_first_level_loop_ok (platform : I1.PlatformWord64)
    (xy : Slice (aspis_core.r0.domain.Point aspis_core.field.M31)) (hxy_len : xy.val.length = 2 ^ 18)
    (hxy_val : ∀ u, u < 2 ^ 18 → CanonM31 xy.val[u]!.x ∧
      PVQM31.absM31 xy.val[u]!.x = (circleGen ^ (1024 + 4096 * Native.rev18 u)).re) :
    ∀ (k : Nat) (first : alloc.vec.Vec aspis_core.field.M31) (u : Usize),
      first.val.length = 2 ^ 18 → u.val + k = 2 ^ 18 →
      (∀ i, i < u.val → CanonM31 first.val[i]! ∧
        PVQM31.absM31 first.val[i]! = (circleGen ^ (2 * (1024 + 4096 * Native.rev18 i))).re) →
      ∃ out, host_commitment.domain_first_level_loop (Slice.len xy) xy first u = ok out ∧
        out.val.length = 2 ^ 18 ∧
        ∀ i, i < 2 ^ 18 → CanonM31 out.val[i]! ∧
          PVQM31.absM31 out.val[i]! = (circleGen ^ (2 * (1024 + 4096 * Native.rev18 i))).re := by
  intro k
  induction k with
  | zero =>
    intro first u hlen hu hpre
    have hnot : ¬ (u < Slice.len xy) := by change ¬ (u.val < xy.val.length); omega
    refine ⟨first, ?_, hlen, fun i hi => hpre i (by omega)⟩
    unfold host_commitment.domain_first_level_loop
    rw [loop]
    unfold host_commitment.domain_first_level_loop.body
    simp [hnot, bind_ok]
  | succ m ih =>
    intro first u hlen hu hpre
    have hlt : u < Slice.len xy := by change u.val < xy.val.length; omega
    have hidx : Slice.index_usize xy u = ok xy.val[u.val]! := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega), getElem!_pos xy.val u.val (by omega)]
    obtain ⟨m2, hm2_eq, hm2_c, hm2_v⟩ := m31_double_sq_sub_one xy.val[u.val]!.x (hxy_val u.val (by omega)).1
    obtain ⟨⟨v0, backS⟩, hmut, _, hback⟩ := I2.spec_to_ok29
      (Slice.index_mut_usize_spec first.slice u (by change u.val < first.val.length; omega))
    set back : aspis_core.field.M31 → alloc.vec.Vec aspis_core.field.M31 :=
      fun x => (alloc.vec.Vec.deref_mut first).2 (backS x)
    have hmut_eq : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) first u =
        ok (v0, back) := by
      simp only [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index_mut, alloc.vec.Vec.deref_mut, hmut, back, bind_tc_eq, bind_ok]
      rfl
    have hu1 : (Usize.wrapping_add u 1#usize).val = u.val + 1 := usize_add1_val platform u (by omega)
    set first1 := back m2
    have hf1_val : first1.val = first.val.set u.val m2 := by
      change (backS m2).val = first.val.set u.val m2
      rw [hback, Slice.set_val_eq]; rfl
    have hf1_len : first1.val.length = 2 ^ 18 := by rw [hf1_val, List.length_set, hlen]
    have hm2_pow : PVQM31.absM31 m2 = (circleGen ^ (2 * (1024 + 4096 * Native.rev18 u.val))).re := by
      rw [hm2_v, (hxy_val u.val (by omega)).2, ← circleGen_pow_double_re]
    obtain ⟨out, hloop, hout_len, hout_val⟩ := ih first1 (Usize.wrapping_add u 1#usize) hf1_len
      (by rw [hu1]; omega) (fun i hi => by
        rw [hf1_val]
        by_cases hiu : i = u.val
        · subst hiu
          rw [getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
          exact ⟨hm2_c, hm2_pow⟩
        · rw [getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (Ne.symm hiu),
              ← getElem!_pos first.val i (by omega)]
          exact hpre i (by rw [hu1] at hi; omega))
    refine ⟨out, ?_, hout_len, hout_val⟩
    unfold host_commitment.domain_first_level_loop
    rw [loop]
    have hbody : host_commitment.domain_first_level_loop.body (Slice.len xy) xy first u =
        ok (ControlFlow.cont (first1, Usize.wrapping_add u 1#usize)) := by
      unfold host_commitment.domain_first_level_loop.body
      simp only [ite_eq_left hlt, hidx, bind_ok]
      obtain ⟨x1, h1, hm2_eq⟩ := I1.bind_returns _ _ _ hm2_eq
      obtain ⟨x2, h2, hm2_eq⟩ := I1.bind_returns _ _ _ hm2_eq
      rw [h1]; simp only [bind_ok]
      rw [h2]; simp only [bind_ok]
      rw [hm2_eq]; simp only [bind_ok]
      rw [hmut_eq]; simp only [lift, bind_ok]; rfl
    simp only [hbody, bind_ok]; exact hloop

theorem domain_next_level_loop_ok (platform : I1.PlatformWord64)
    (d : Nat) (hd : d < 8)
    (prev : Slice aspis_core.field.M31) (hprev_len : prev.val.length = 2 ^ (18 - d))
    (hprev_val : ∀ u, u < 2 ^ (18 - d) → CanonM31 prev.val[u]! ∧
      PVQM31.absM31 prev.val[u]! = (circleGen ^ (2 ^ (d + 1) * (1024 + 4096 * Native.rev18 (2 ^ d * u)))).re) :
    ∀ (k : Nat) (next : alloc.vec.Vec aspis_core.field.M31) (j : Usize),
      next.val.length = 2 ^ (18 - (d + 1)) → j.val + k = 2 ^ (18 - (d + 1)) →
      (∀ i, i < j.val → CanonM31 next.val[i]! ∧
        PVQM31.absM31 next.val[i]! = (circleGen ^ (2 ^ (d + 2) * (1024 + 4096 * Native.rev18 (2 ^ (d + 1) * i)))).re) →
      ∃ out, host_commitment.domain_next_level_loop prev next j = ok out ∧
        out.val.length = 2 ^ (18 - (d + 1)) ∧
        ∀ i, i < 2 ^ (18 - (d + 1)) → CanonM31 out.val[i]! ∧
          PVQM31.absM31 out.val[i]! = (circleGen ^ (2 ^ (d + 2) * (1024 + 4096 * Native.rev18 (2 ^ (d + 1) * i)))).re := by
  intro k
  induction k with
  | zero =>
    intro next j hlen hj hpre
    have hnot : ¬ (j < alloc.vec.Vec.len next) := by change ¬ (j.val < next.val.length); omega
    refine ⟨next, ?_, hlen, fun i hi => hpre i (by omega)⟩
    unfold host_commitment.domain_next_level_loop
    rw [loop]
    unfold host_commitment.domain_next_level_loop.body
    simp [hnot, bind_ok]
  | succ m ih =>
    intro next j hlen hj hpre
    have hlt : j < alloc.vec.Vec.len next := by change j.val < next.val.length; omega
    have h2j_lt : 2 * j.val < 2 ^ (18 - d) := by
      have : 2 ^ (18 - d) = 2 * 2 ^ (18 - (d + 1)) := by
        rw [show 18 - d = (18 - (d + 1)) + 1 by omega, Nat.pow_succ]; ring
      omega
    have h2j_val : (Usize.wrapping_mul 2#usize j).val = 2 * j.val :=
      usize_mul2_val platform j (by have : 2 ^ (18 - (d + 1)) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) (by omega); omega)
    have hidx : Slice.index_usize prev (Usize.wrapping_mul 2#usize j) = ok prev.val[2 * j.val]! := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, h2j_val, List.getElem?_eq_getElem (by omega), getElem!_pos prev.val (2 * j.val) (by omega)]
    obtain ⟨m4, hm4_eq, hm4_c, hm4_v⟩ := m31_double_sq_sub_one prev.val[2 * j.val]! (hprev_val (2 * j.val) h2j_lt).1
    obtain ⟨⟨v0, backS⟩, hmut, _, hback⟩ := I2.spec_to_ok29
      (Slice.index_mut_usize_spec next.slice j (by change j.val < next.val.length; omega))
    set back : aspis_core.field.M31 → alloc.vec.Vec aspis_core.field.M31 :=
      fun x => (alloc.vec.Vec.deref_mut next).2 (backS x)
    have hmut_eq : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) next j =
        ok (v0, back) := by
      simp only [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index_mut, alloc.vec.Vec.deref_mut, hmut, back, bind_tc_eq, bind_ok]
      rfl
    have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_add1_val platform j (by have : 2 ^ (18 - (d + 1)) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) (by omega); omega)
    set next1 := back m4
    have hn1_val : next1.val = next.val.set j.val m4 := by
      change (backS m4).val = next.val.set j.val m4
      rw [hback, Slice.set_val_eq]; rfl
    have hn1_len : next1.val.length = 2 ^ (18 - (d + 1)) := by rw [hn1_val, List.length_set, hlen]
    have hm4_pow : PVQM31.absM31 m4 =
        (circleGen ^ (2 ^ (d + 2) * (1024 + 4096 * Native.rev18 (2 ^ (d + 1) * j.val)))).re := by
      rw [hm4_v, (hprev_val (2 * j.val) h2j_lt).2, ← circleGen_pow_double_re]
      have hpow : 2 * 2 ^ (d + 1) = 2 ^ (d + 2) := by rw [Nat.pow_succ]; ring
      have harg : 2 ^ d * (2 * j.val) = 2 ^ (d + 1) * j.val := by rw [Nat.pow_succ]; ring
      have hexp : 2 * (2 ^ (d + 1) * (1024 + 4096 * Native.rev18 (2 ^ d * (2 * j.val)))) =
          2 ^ (d + 2) * (1024 + 4096 * Native.rev18 (2 ^ (d + 1) * j.val)) := by
        rw [← Nat.mul_assoc, hpow, harg]
      rw [hexp]
    obtain ⟨out, hloop, hout_len, hout_val⟩ := ih next1 (Usize.wrapping_add j 1#usize) hn1_len
      (by rw [hj1]; omega) (fun i hi => by
        rw [hn1_val]
        by_cases hij : i = j.val
        · subst hij
          rw [getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
          exact ⟨hm4_c, hm4_pow⟩
        · rw [getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (Ne.symm hij),
              ← getElem!_pos next.val i (by omega)]
          exact hpre i (by rw [hj1] at hi; omega))
    refine ⟨out, ?_, hout_len, hout_val⟩
    unfold host_commitment.domain_next_level_loop
    rw [loop]
    have hbody : host_commitment.domain_next_level_loop.body prev next j =
        ok (ControlFlow.cont (next1, Usize.wrapping_add j 1#usize)) := by
      unfold host_commitment.domain_next_level_loop.body
      simp only [ite_eq_left hlt, lift, bind_ok, hidx]
      obtain ⟨x1, h1, hm4_eq⟩ := I1.bind_returns _ _ _ hm4_eq
      obtain ⟨x2, h2, hm4_eq⟩ := I1.bind_returns _ _ _ hm4_eq
      rw [h1]; simp only [bind_ok]
      rw [h2]; simp only [bind_ok]
      rw [hm4_eq]; simp only [bind_ok]
      rw [hmut_eq]; simp only [lift, bind_ok]; rfl
    simp only [hbody, bind_ok]; exact hloop

theorem domain_append_levels_ok (platform : I1.PlatformWord64) :
    ∀ (k : Nat) (levels : alloc.vec.Vec (alloc.vec.Vec aspis_core.field.M31)) (depth : Usize)
      (out : alloc.vec.Vec (alloc.vec.Vec aspis_core.field.M31)),
      depth.val + k = 8 →
      levels.val.length = depth.val + 1 →
      (∀ d, d ≤ depth.val → (levels.val[d]!).val.length = 2 ^ (18 - d) ∧
        ∀ u, u < 2 ^ (18 - d) → CanonM31 (levels.val[d]!).val[u]! ∧
          PVQM31.absM31 (levels.val[d]!).val[u]! =
            (circleGen ^ (2 ^ (d + 1) * (1024 + 4096 * Native.rev18 (2 ^ d * u)))).re) →
      host_commitment.domain_append_levels levels depth = ok (.Ok out) →
      out.val.length = 9 ∧
      ∀ d, d < 9 → (out.val[d]!).val.length = 2 ^ (18 - d) ∧
        ∀ u, u < 2 ^ (18 - d) → CanonM31 (out.val[d]!).val[u]! ∧
          PVQM31.absM31 (out.val[d]!).val[u]! =
            (circleGen ^ (2 ^ (d + 1) * (1024 + 4096 * Native.rev18 (2 ^ d * u)))).re := by
  intro k
  induction k with
  | zero =>
    intro levels depth out hdk hlen hpre happ
    have hd8 : depth = 8#usize := by
      apply UScalar.eq_of_val_eq
      have h8 : (8#usize).val = 8 := rfl
      rw [h8]; omega
    unfold host_commitment.domain_append_levels at happ
    rw [hd8] at happ; simp only [↓reduceIte, Result.ok.injEq, core.result.Result.Ok.injEq] at happ
    subst happ
    refine ⟨by omega, fun d hd => hpre d (by omega)⟩
  | succ m ih =>
    intro levels depth out hdk hlen hpre happ
    have hdne8 : depth ≠ 8#usize := by
      intro h
      have h8 : (8#usize).val = 8 := rfl
      have := congrArg UScalar.val h; rw [h8] at this; omega
    unfold host_commitment.domain_append_levels at happ
    rw [ite_eq_right hdne8] at happ
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec aspis_core.field.M31))
        levels depth = ok levels.val[depth.val]! := by
      simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index, alloc.vec.Vec.deref]
      obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Slice.index_usize_spec levels.slice depth
        (by change depth.val < levels.val.length; omega))
      rw [hx, hxv, getElem!_pos levels.val depth.val (by omega)]
      rfl
    rw [hidx] at happ; simp only [bind_ok] at happ
    obtain ⟨rn, hnext, happ⟩ := I1.bind_returns _ _ _ happ
    cases rn with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at happ
    | Ok vnext =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at happ
      -- Extract vnext properties from hnext
      have hvnext_props : vnext.val.length = 2 ^ (18 - (depth.val + 1)) ∧
          ∀ u, u < 2 ^ (18 - (depth.val + 1)) → CanonM31 vnext.val[u]! ∧
            PVQM31.absM31 vnext.val[u]! =
              (circleGen ^ (2 ^ (depth.val + 2) * (1024 + 4096 * Native.rev18 (2 ^ (depth.val + 1) * u)))).re := by
        unfold host_commitment.domain_next_level at hnext
        dsimp only at hnext
        have hprev := hpre depth.val (le_refl _)
        obtain ⟨q, hq, hnext⟩ := I1.bind_returns _ _ _ hnext
        have h2v : (2#usize).val = 2 := rfl
        have hqv' : q.val = 2 ^ (18 - (depth.val + 1)) := by
          obtain ⟨q', hq', hq'v⟩ := I2.spec_to_ok29 (Usize.div_spec (by omega : (2#usize).val ≠ 0)
            (x := Slice.len (alloc.vec.Vec.deref levels.val[depth.val]!)))
          have hqq : q = q' := Result.ok_injective (hq.symm.trans hq')
          subst hqq
          rw [hq'v, h2v]
          have hlen_s : (Slice.len (alloc.vec.Vec.deref levels.val[depth.val]!)).val =
              (levels.val[depth.val]!).val.length := by
            simp [Slice.len, alloc.vec.Vec.deref]
          rw [hlen_s, hprev.1, show 18 - depth.val = (18 - (depth.val + 1)) + 1 by omega, Nat.pow_succ]
          omega
        obtain ⟨rf, hfill, hnext⟩ := I1.bind_returns _ _ _ hnext
        cases rf with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hnext
        | Ok initv =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hnext
          have hinit_len : initv.val.length = 2 ^ (18 - (depth.val + 1)) := by
            rw [heap_filled_ok_len _ _ _ rfl _ hfill, hqv']
          obtain ⟨outv, hloop, hout_len, hout_val⟩ := domain_next_level_loop_ok platform depth.val (by omega)
            (alloc.vec.Vec.deref levels.val[depth.val]!)
            (by simpa [alloc.vec.Vec.deref] using hprev.1)
            (by simpa [alloc.vec.Vec.deref] using hprev.2)
            (2 ^ (18 - (depth.val + 1))) initv 0#usize hinit_len (by simp) (fun i hi => by simp at hi)
          rw [hloop] at hnext; simp only [bind_ok] at hnext
          have hout_eq : outv = vnext := by
            have h1 : core.result.Result.Ok outv = core.result.Result.Ok vnext := Result.ok_injective hnext
            cases h1; rfl
          subst hout_eq
          exact ⟨hout_len, hout_val⟩
      obtain ⟨levels1, hpush, hpush_val⟩ := I2.spec_to_ok29
        (alloc.vec.Vec.push_spec levels vnext (by
          have hm := PlatformWord.usize_max_ge
          omega))
      rw [hpush] at happ; simp only [lift, bind_ok] at happ
      have hd1 : (Usize.wrapping_add depth 1#usize).val = depth.val + 1 :=
        usize_add1_val platform depth (by omega)
      exact ih levels1 (Usize.wrapping_add depth 1#usize) out (by rw [hd1]; omega)
        (by rw [hpush_val, List.length_append, hlen, hd1]; simp)
        (fun d hd => by
          rw [hd1] at hd
          by_cases hdeq : d = depth.val + 1
          · subst hdeq
            have hget : levels1.val[depth.val + 1]! = vnext := by
              rw [hpush_val, getElem!_pos _ _ (by rw [List.length_append, hlen]; simp),
                  List.getElem_append_right (by omega)]
              simp [hlen]
            rw [hget]; exact hvnext_props
          · have hget : levels1.val[d]! = levels.val[d]! := by
              rw [hpush_val, getElem!_pos _ _ (by rw [List.length_append, hlen]; simp; omega),
                  List.getElem_append_left (by omega),
                  ← getElem!_pos levels.val d (by omega)]
            rw [hget]; exact hpre d (by omega))
        happ


end PTOP.R2L.Glue
