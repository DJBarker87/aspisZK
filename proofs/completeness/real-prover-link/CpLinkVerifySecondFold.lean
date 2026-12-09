import PlatformWord
import CpLinkVerifyBaseLanes
import AspisEDotRefine
import AspisSecondFoldArithmetic
import AspisSecondFoldRead
import AspisFirstContextScans
import AspisCodecParserFacts

/-! # Cross-Emission Verifier Bridge: Stage 5 (`fold_sums`) Part 3 — `second_fold` & Full `fold_sums`

Closes Stage 5 (`hFoldSums`, Cluster 4) completely:
1. `pa_second_fold_read_eq_x1`: lifts the 4-element `WideExact` read inside `second_fold_loop`
   via `pa_weights_field_eq_x1` and proves `CanonE` unconditionally via `pa_weights_field_canon`.
2. `pa_second_fold_finish_eq_x1`: proves `ProverAspis...second_fold` + `finish_e4` matches
   `AspisX1...second_fold` + `finish_e4` (identical `[0,2]`/`right` via `trEbyKDot`, and equal
   canonical outputs on `[1,3]` via `AspisEDotRefine.pairing_edot_run_refines` +
   `pairing_edot_finish_refines` + `ring` + `canonE_eq_of_absE_eq`).
3. `firstBaseScan_of_canonical_scan`: extracts `FirstBaseScan` on all 22 queries from
   `canonical_scan proof = ok (.Ok ())` and `proof.val.length = 55815` (unconditional!).
4. `pa_fold_sums_ok_implies_x1`: composes all of Stage 5 (`fold_sums`) and yields
   `CanonWide val2.rhs2`, completely discharging `hFoldSums` in `CpLinkSafetyX1V2`.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpLink.VerifyBridge

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8
open AspisRefine AspisV8R15.ExactTowerBase
open scoped BigOperators

private theorem loop_step_s {α β : Type} (f : α → Result (ControlFlow α β)) (a : α) :
    loop f a =
      Aeneas.Std.bind (f a) (fun cf => match cf with
        | .cont a' => loop f a'
        | .done r => ok r) := by
  rw [loop]
  cases f a with
  | ret cf => simp only [bind_ok]; cases cf <;> rfl
  | vis _ _ => rfl
  | div => rfl

private theorem array_ext_s {α : Type} {N : Usize} {a b : Array α N} (h : a.val = b.val) : a = b :=
  array_eq_of_val_eq_l h

private theorem slice_ext_s {α : Type} {a b : Slice α} (h : a.val = b.val) : a = b :=
  Slice.ext a b h

private theorem array_index_mut_ok_s {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_mut_usize a i = ok (a.val[i.val]'(by have := a.property; omega), a.set i) := by
  unfold Array.index_mut_usize
  simp [Array.index_usize, hi]

private theorem fail_ne_ok_s {α : Type} (e : Error) (a : α) : (fail e : Result α) ≠ ok a := by
  intro h
  have hwp : (fail e : Result α) ⦃ fun _ => True ⦄ := h ▸ (WP.spec_ok a).mpr trivial
  exact (WP.spec_fail e).mp hwp

private theorem vec_index_usize_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[i.val]'hi) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
  dsimp only
  obtain ⟨x, hx, hxv⟩ := wp_to_ok_l (@Slice.index_usize_spec T v.slice i hi)
  rw [hx]; exact congrArg ok hxv

/-! ## Section 1: `CanonE` Injectivity, `QM31.neg` Semantics & `second_fold` Read Lift -/

theorem canonE_eq_of_absE_eq {x y : AspisX1.aspis_core.field.wide_exact.WideExact}
    (hx : AspisRefine.CanonE x) (hy : AspisRefine.CanonE y)
    (heq : AspisRefine.absE x = AspisRefine.absE y) : x = y := by
  have h0 : AspisRefine.absQM31 x.c0 = AspisRefine.absQM31 y.c0 := by
    have := congrArg (fun q : AspisWideTower.WideExact => q.re) heq; exact this
  have h1 : AspisRefine.absQM31 x.c1 = AspisRefine.absQM31 y.c1 := by
    have := congrArg (fun q : AspisWideTower.WideExact => q.im) heq; exact this
  have e0 := canonQM31_eq_of_absQM31_eq hx.1 hy.1 h0
  have e1 := canonQM31_eq_of_absQM31_eq hx.2 hy.2 h1
  rcases x with ⟨x0, x1⟩; rcases y with ⟨y0, y1⟩
  dsimp only at e0 e1; subst e0; subst e1; rfl

theorem canonWide_iff_canonE_tr (x : ProverAspis.aspis_core.field.wide_exact.WideExact) :
    CanonWide x ↔ AspisRefine.CanonE (trWideExact x) := Iff.rfl

private theorem pa_m31_neg_abs (a m : U32) (ha : PVQM31.CanonM31 a)
    (h : ProverAspis.aspis_core.field.M31.neg a = ok m) :
    AspisRefine.absM31 m = -AspisRefine.absM31 a := by
  unfold ProverAspis.aspis_core.field.M31.neg at h
  split at h
  · rename_i h0
    have ha0 : a = 0#u32 := h0
    have hm0 : m = 0#u32 := (ok_inj_l h).symm
    subst ha0; subst hm0; simp [AspisRefine.absM31]
  · rename_i hne
    simp only [Aeneas.Std.lift, bind_ok] at h
    have hm_eq : U32.wrapping_sub ProverAspis.aspis_core.field.P a = m := ok_inj_l h
    subst hm_eq
    have hP : ProverAspis.aspis_core.field.P.val = AspisV8R15.ExactTowerBase.P := by
      unfold ProverAspis.aspis_core.field.P AspisV8R15.ExactTowerBase.P; decide
    have hle : a.val ≤ ProverAspis.aspis_core.field.P.val := by
      have : a.val < AspisV8R15.ExactTowerBase.P := ha; omega
    have hsub : (U32.wrapping_sub ProverAspis.aspis_core.field.P a).val = AspisV8R15.ExactTowerBase.P - a.val := by
      change (ProverAspis.aspis_core.field.P.bv - a.bv).toNat = _
      rw [BitVec.toNat_sub_of_le (by exact hle)]
      change ProverAspis.aspis_core.field.P.val - a.val = _
      rw [hP]
    have hadd : (U32.wrapping_sub ProverAspis.aspis_core.field.P a).val + a.val = AspisV8R15.ExactTowerBase.P := by
      rw [hsub]; have : a.val < AspisV8R15.ExactTowerBase.P := ha; omega
    have hcast : ((U32.wrapping_sub ProverAspis.aspis_core.field.P a).val : M31Exact) + (a.val : M31Exact) = 0 := by
      rw [← Nat.cast_add, hadd]; exact ZMod.natCast_self AspisV8R15.ExactTowerBase.P
    exact eq_neg_of_add_eq_zero_left hcast

theorem pa_qm31_neg_abs (x y : ProverAspis.aspis_core.field.QM31)
    (hx : PVQM31.CanonQM31 x)
    (h : ProverAspis.aspis_core.field.QM31.neg x = ok y) :
    AspisRefine.absQM31 (trQM31 y) = -AspisRefine.absQM31 (trQM31 x) := by
  unfold ProverAspis.aspis_core.field.QM31.neg at h
  obtain ⟨c0, hc0, h⟩ := res_bind_eq_ok h
  obtain ⟨c1, hc1, h⟩ := res_bind_eq_ok h
  cases ok_inj_l h
  unfold ProverAspis.aspis_core.field.CM31.neg at hc0 hc1
  obtain ⟨a0, ha0, hc0⟩ := res_bind_eq_ok hc0
  obtain ⟨b0, hb0, hc0⟩ := res_bind_eq_ok hc0
  cases ok_inj_l hc0
  obtain ⟨a1, ha1, hc1⟩ := res_bind_eq_ok hc1
  obtain ⟨b1, hb1, hc1⟩ := res_bind_eq_ok hc1
  cases ok_inj_l hc1
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext
  · exact pa_m31_neg_abs x.c0.a a0 hx.1.1 ha0
  · exact pa_m31_neg_abs x.c0.b b0 hx.1.2 hb0
  · exact pa_m31_neg_abs x.c1.a a1 hx.2.1 ha1
  · exact pa_m31_neg_abs x.c1.b b1 hx.2.2 hb1

private theorem pa_qm31_mul_m31_abs (x y : ProverAspis.aspis_core.field.QM31) (s : U32)
    (hx : PVQM31.CanonQM31 x) (hs : PVQM31.CanonM31 s)
    (h : ProverAspis.aspis_core.field.QM31.mul_m31 x s = ok y) :
    AspisRefine.absQM31 (trQM31 y) =
      AspisRefine.absQM31 (trQM31 x) * algebraMap M31Exact QM31Exact (AspisRefine.absM31 s) := by
  have hx1 : AspisX1.aspis_core.field.QM31.mul_m31 (trQM31 x) s = ok (trQM31 y) := by
    rw [pa_qm31_mul_m31_eq_x1, h, mapRes_ok]
  obtain ⟨z, hz, _, ez⟩ := qm31_mul_m31_refines (trQM31 x) s (canonQM31_tr x hx) hs
  have heq : z = trQM31 y := ok_inj_l (hz.symm.trans hx1)
  rw [← heq]; exact ez

private def untrWideExact (w : AspisX1.aspis_core.field.wide_exact.WideExact) :
    ProverAspis.aspis_core.field.wide_exact.WideExact :=
  ⟨⟨⟨w.c0.c0.a, w.c0.c0.b⟩, ⟨w.c0.c1.a, w.c0.c1.b⟩⟩,
   ⟨⟨w.c1.c0.a, w.c1.c0.b⟩, ⟨w.c1.c1.a, w.c1.c1.b⟩⟩⟩

private theorem trWideExact_untrWideExact (w : AspisX1.aspis_core.field.wide_exact.WideExact) :
    trWideExact (untrWideExact w) = w := by
  rcases w with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl

private theorem ok_of_mapRes_ok_s {α β : Type} {f : α → β} {m : Result α} {b : β}
    (h : mapRes f m = ok b) : ∃ a, m = ok a ∧ f a = b := by
  unfold mapRes at h
  obtain ⟨a, ha, hfa⟩ := res_bind_eq_ok h
  exact ⟨a, ha, ok_inj_l hfa⟩

private theorem x1_weights_field_ok_implies_pa (bytes : Slice U8) (i : Usize)
    (z : AspisX1.aspis_core.field.wide_exact.WideExact)
    (h : AspisX1.aspis_r1_cost_probe.weights.field bytes i = ok z) :
    ProverAspis.weights.field bytes i = ok (untrWideExact z) := by
  unfold AspisX1.aspis_r1_cost_probe.weights.field at h
  unfold ProverAspis.weights.field
  simp only [Aeneas.Std.lift, bind_ok] at h ⊢
  obtain ⟨s, hs, h⟩ := res_bind_eq_ok h
  rw [hs, bind_ok]
  obtain ⟨o, ho, h⟩ := res_bind_eq_ok h
  rw [eq_WideExact_from_le_bytes] at ho
  obtain ⟨o_pa, ho_pa, ho_eq⟩ := ok_of_mapRes_ok_s ho
  rw [ho_pa, bind_ok]
  cases o_pa with
  | none =>
      simp only [Option.map] at ho_eq
      subst ho_eq
      simp [core.option.Option.unwrap] at h
  | some w =>
      simp only [Option.map] at ho_eq
      subst ho_eq
      simp only [core.option.Option.unwrap] at h ⊢
      have hzw : trWideExact w = z := ok_inj_l h
      subst hzw
      congr 1

private theorem x1_second_fold_closure_ok_implies_pa (q : Slice U8) (j : Usize)
    (z : AspisX1.aspis_core.field.wide_exact.WideExact) (q' : Slice U8)
    (h : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut q j = ok (z, q')) :
    ProverAspis.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut q j =
      ok (untrWideExact z, q') := by
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut at h
  unfold ProverAspis.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut
  obtain ⟨s, hs, h⟩ := res_bind_eq_ok h
  rw [hs, bind_ok]
  obtain ⟨w, hw, h⟩ := res_bind_eq_ok h
  have hp : (w, q) = (z, q') := ok_inj_l h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  rw [x1_weights_field_ok_implies_pa s j w hw, bind_ok]

private theorem pa_second_fold_read_eq_x1 (q : Slice U8) (hqlen : 800 ≤ q.val.length)
    (f : Fin 4 → AspisWideTower.WideExact)
    (hf : ∀ k : Fin 4, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell (finalSecondLeaf q) k.val)) = some (f k))
    (v_pa : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize)
    (hpa : core.array.from_fn 4#usize
      ProverAspis.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact q = ok v_pa) :
    core.array.from_fn 4#usize
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact q =
        ok (mapArray trWideExact v_pa) ∧
    ∀ k : Fin 4, AspisRefine.CanonE ((mapArray trWideExact v_pa).val[k.val]'(by simp)) := by
  obtain ⟨v_x1, hv_x1, hcanon_x1⟩ := final_second_values_read q hqlen f hf
  have hcl_x1 : ∀ (j : Usize) (hj : j.val < 4),
      ∃ z, AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut q j =
          ok (z, q) ∧ AspisRefine.CanonE z ∧ absE z = f ⟨j.val, hj⟩ := by
    intro j hj
    have hlen' : (finalSecondLeaf q).val.length = 128 := by
      simp only [finalSecondLeaf, Slice.from_val, List.slice_length]; rw [Nat.min_eq_right (by omega)]
    have hs := final_second_leaf_slice q hqlen
    simp only [core.slice.index.Slice.index] at hs
    obtain ⟨z, hz, cz, ez⟩ := final_message_field_canonical (finalSecondLeaf q) j (by omega)
      (by rw [hlen']; omega) (f ⟨j.val, hj⟩) (hf ⟨j.val, hj⟩)
    exact ⟨z, by simp [AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut,
      core.slice.index.Slice.index, hs, hz], cz, ez⟩
  have hcl_pa : ∀ (j : Usize) (hj : j.val < 4),
      ProverAspis.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut q j =
        ok (untrWideExact (v_x1.val[j.val]'(by simp; omega)), q) := by
    intro j hj
    obtain ⟨z, hz_x1, cz, ez⟩ := hcl_x1 j hj
    have hz_eq : z = v_x1.val[j.val]'(by simp; omega) := by
      have ⟨cv, ev⟩ := hcanon_x1 ⟨j.val, hj⟩
      exact canonE_eq_of_absE_eq cz cv (ez.trans ev.symm)
    subst hz_eq
    exact x1_second_fold_closure_ok_implies_pa q j _ q hz_x1
  have hpa_spec := core.array.from_fn.spec_stateless 4#usize
    ProverAspis.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact q
    (post := fun j v => (∀ hj : j < 4, v.1 = untrWideExact (v_x1.val[j]'(by simp; omega))) ∧ v.2 = q)
    (by
      intro i hi
      change WP.spec (ProverAspis.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut q i) _
      rw [hcl_pa i hi]
      apply (WP.spec_ok _).mpr
      exact ⟨fun _ => rfl, rfl⟩)
    (by intro i v hv; exact hv.2)
  obtain ⟨v_pa', hv_pa', hget_pa⟩ := wp_to_ok_l hpa_spec
  have hveq : v_pa = v_pa' := ok_inj_l (hpa.symm.trans hv_pa')
  subst hveq
  have htr_eq : mapArray trWideExact v_pa = v_x1 := by
    apply array_ext_s
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      have hk4 : k < 4 := by simpa using hk2
      have hget : (mapArray trWideExact v_pa).val[k]'hk1 = trWideExact (v_pa.val[k]'(by simp; omega)) := by
        simp [mapArray_val]
      have hkv : v_pa.val[k]'(by simp; omega) = untrWideExact (v_x1.val[k]'(by simp; omega)) :=
        (hget_pa k (by simpa using hk4)).1 hk4
      rw [hget, hkv, trWideExact_untrWideExact]
  rw [htr_eq]
  exact ⟨hv_x1, fun k => (hcanon_x1 k).1⟩

/-! ## Section 2: `EbyKDot` Channel Invariant & Push Steps -/

/-- Exact channel-level invariant on an X1 `EbyKDot` state: it is built from
`n` bounded canonical pushes with accumulated wide-tower value `sum`. -/
private def EDotInv (s : AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot)
    (n : ℕ) (sum : AspisWideTower.WideExact) : Prop :=
  ∃ a b c d e f g h : U64, ∃ m : Usize,
    s = ⟨dotState a b c d, dotState e f g h, m⟩ ∧
    m.val = n ∧
    rawChannelBound a b c d n ∧
    rawChannelBound e f g h n ∧
    (⟨absRaw a b c d, absRaw e f g h⟩ : AspisWideTower.WideExact) = sum

private theorem edotInv_zero :
    ∃ ek0 : ProverAspis.fast_pairing.EbyKDot,
      ProverAspis.fast_pairing.EbyKDot.new = ok ek0 ∧
      AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.new = ok (trEbyKDot ek0) ∧
      EDotInv (trEbyKDot ek0) 0 0 := by
  obtain ⟨ek0, hek0⟩ : ∃ ek0, ProverAspis.fast_pairing.EbyKDot.new = ok ek0 := by
    refine ⟨⟨⟨Array.repeat 4#usize 0#u64⟩, ⟨Array.repeat 4#usize 0#u64⟩, 0#usize⟩, ?_⟩
    unfold ProverAspis.fast_pairing.EbyKDot.new ProverAspis.fast_pairing.canonical.Dot.new
    simp only [bind_ok]
  have ⟨hx1, _⟩ := pa_eby_new_lift ek0 hek0
  refine ⟨ek0, hek0, hx1, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#usize, ?_, rfl,
    by simp [rawChannelBound], by simp [rawChannelBound], rfl⟩
  have hzero : AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.new =
      ok (⟨dotState 0#u64 0#u64 0#u64 0#u64, dotState 0#u64 0#u64 0#u64 0#u64, 0#usize⟩ :
        AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot) := by
    simp only [AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.new,
      AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot.new, bind_ok]
    rfl
  exact ok_inj_l (hx1.symm.trans hzero)

private theorem edotInv_push_x1
    {s : AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot} {n : ℕ} {sum : AspisWideTower.WideExact}
    (hinv : EDotInv s n sum) (hn : n + 1 ≤ 4096)
    (x : AspisX1.aspis_core.field.wide_exact.WideExact) (y : AspisX1.aspis_core.field.QM31)
    (hx : AspisRefine.CanonE x) (hy : AspisRefine.CanonQM31 y) :
    ∃ s', AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e s x y = ok (.Ok (), s') ∧
      EDotInv s' (n + 1) (sum + absE x * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 y)) := by
  obtain ⟨a, b, c, d, e, f, g, h, m, rfl, hm, hab, hef, hsum⟩ := hinv
  subst hm
  obtain ⟨a', b', c', d', e', f', g', h', m', hrun, hm', hab', hef', hsum'⟩ :=
    pairing_edot_run_refines [(x, y)] (by intro p hp; simp at hp; subst hp; exact ⟨hx, hy⟩)
      a b c d e f g h m (by simpa using hn) hab hef
  simp only [eDotRun] at hrun
  obtain ⟨⟨r, s1⟩, hpush, hrun⟩ := res_bind_eq_ok hrun
  cases r with
  | Err _ => exact absurd hrun (fail_ne_ok_s _ _)
  | Ok u =>
      cases u
      have hs1 : s1 = ⟨dotState a' b' c' d', dotState e' f' g' h', m'⟩ := ok_inj_l hrun
      subst hs1
      refine ⟨_, ?_, a', b', c', d', e', f', g', h', m', rfl, by simpa using hm',
        by rw [← (by simpa using hm' : m'.val = m.val + 1)]; exact hab',
        by rw [← (by simpa using hm' : m'.val = m.val + 1)]; exact hef', ?_⟩
      · unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e
        rw [hpush, bind_ok]; rfl
      · rw [hsum', hsum]; simp [ePairingModelSum]

private theorem edotInv_push_pa
    {s : ProverAspis.fast_pairing.EbyKDot} {n : ℕ} {sum : AspisWideTower.WideExact}
    (hinv : EDotInv (trEbyKDot s) n sum) (hn : n + 1 ≤ 4096)
    (x : ProverAspis.aspis_core.field.wide_exact.WideExact) (y : ProverAspis.aspis_core.field.QM31)
    (hx : CanonWide x) (hy : PVQM31.CanonQM31 y)
    {r : core.result.Result Unit ProverAspis.verifier.Error} {s' : ProverAspis.fast_pairing.EbyKDot}
    (hpa : ProverAspis.verifier.candidate.one_tx.push_e s x y = ok (r, s')) :
    r = .Ok () ∧
    EDotInv (trEbyKDot s') (n + 1)
      (sum + absE (trWideExact x) * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (trQM31 y))) := by
  obtain ⟨hx1, _⟩ := pa_push_e_lift s x y (r, s') hpa
  obtain ⟨s1_x1, hpush_x1, hinv'⟩ :=
    edotInv_push_x1 hinv hn (trWideExact x) (trQM31 y) hx (canonQM31_tr y hy)
  have hpair := ok_inj_l (hx1.symm.trans hpush_x1)
  have hr : HasTr.tr r = core.result.Result.Ok () := congrArg Prod.fst hpair
  have hs : trEbyKDot s' = s1_x1 := congrArg Prod.snd hpair
  have hr_ok : r = .Ok () := by
    cases r with
    | Ok u => cases u; rfl
    | Err _ => simp [HasTr.tr, mapCoreResult] at hr
  exact ⟨hr_ok, hs ▸ hinv'⟩

private theorem edotInv_value_eq
    {s_pa : ProverAspis.fast_pairing.EbyKDot}
    {s_x1 : AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot}
    {n1 n2 : ℕ} {sum : AspisWideTower.WideExact}
    (h1 : EDotInv (trEbyKDot s_pa) n1 sum) (h2 : EDotInv s_x1 n2 sum)
    {w_pa : ProverAspis.aspis_core.field.wide_exact.WideExact}
    (hval_pa : ProverAspis.fast_pairing.EbyKDot.value s_pa = ok w_pa) :
    AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.value s_x1 = ok (trWideExact w_pa) ∧
    CanonWide w_pa := by
  obtain ⟨hval_pa_x1, _⟩ := pa_eby_value_lift s_pa w_pa hval_pa
  obtain ⟨a1, b1, c1, d1, e1, f1, g1, h1', m1, hs1, _, _, _, hsum1⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2, f2, g2, h2', m2, hs2, _, _, _, hsum2⟩ := h2
  obtain ⟨z1, hz1, cz1, ez1⟩ := pairing_edot_finish_refines a1 b1 c1 d1 e1 f1 g1 h1' m1
  obtain ⟨z2, hz2, cz2, ez2⟩ := pairing_edot_finish_refines a2 b2 c2 d2 e2 f2 g2 h2' m2
  have hv1 : AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.value (trEbyKDot s_pa) = ok z1 := by
    rw [hs1, pairing_edot_value_eq_finish, hz1]
  have hv2 : AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.value s_x1 = ok z2 := by
    rw [hs2, pairing_edot_value_eq_finish, hz2]
  have hw_eq_z1 : trWideExact w_pa = z1 := ok_inj_l (hval_pa_x1.symm.trans hv1)
  have hz1_eq_z2 : z1 = z2 := canonE_eq_of_absE_eq cz1 cz2 (by rw [ez1, ez2, hsum1, hsum2])
  rw [← hz1_eq_z2, ← hw_eq_z1] at hv2
  refine ⟨hv2, ?_⟩
  rw [canonWide_iff_canonE_tr, hw_eq_z1]; exact cz1

/-! ## Section 3: `second_fold_loop` & `second_fold` + `finish_e4` Bridge -/

private theorem pa_second_fold_loop_eq_x1
    (openings : Slice U8) (queries : Array U32 22#usize)
    (hlen : 18304 ≤ openings.val.length)
    (hsec : ∀ j : Fin 22, ∀ k : Fin 4, ∃ f : AspisWideTower.WideExact,
      AspisR1.FoldedLeafCodec.decodeWide
        (codecModelBytes (finalMessageCell (finalSecondLeaf (AspisRefine.Parser.byteSlice openings (j.val * 832) 832)) k.val)) = some f)
    (geometry : ProverAspis.verifier.QueryGeometry)
    (hgeom : CanonQueryGeometryFull geometry)
    (c_pa : ProverAspis.verifier.candidate.one_tx.Coefficients)
    (c_x1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Coefficients)
    (hrel : CoeffsRel geometry c_pa c_x1) :
    ∀ (rem : ℕ) (start : Usize)
      (sec_pa : Array ProverAspis.fast_pairing.EbyKDot 4#usize)
      (sec_x1 : Array AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot 4#usize)
      (right_pa : ProverAspis.fast_pairing.EbyKDot)
      (sum1 sum3 : AspisWideTower.WideExact),
      22 - start.val = rem → start.val ≤ 22 →
      sec_x1.val[0]'(by simp) = trEbyKDot (sec_pa.val[0]'(by simp)) →
      sec_x1.val[2]'(by simp) = trEbyKDot (sec_pa.val[2]'(by simp)) →
      EDotInv (trEbyKDot (sec_pa.val[1]'(by simp))) (2 * start.val) sum1 →
      EDotInv (sec_x1.val[1]'(by simp)) start.val sum1 →
      EDotInv (trEbyKDot (sec_pa.val[3]'(by simp))) (2 * start.val) sum3 →
      EDotInv (sec_x1.val[3]'(by simp)) start.val sum3 →
      ∀ (sec_pa_out : Array ProverAspis.fast_pairing.EbyKDot 4#usize)
        (right_pa_out : ProverAspis.fast_pairing.EbyKDot),
      ProverAspis.verifier.candidate.one_tx.second_fold_loop
        { start := start, «end» := ProverAspis.compact.QUERIES } openings queries c_pa sec_pa right_pa =
        ok (.Ok (), sec_pa_out, right_pa_out) →
      ∃ sec_x1_out sum1_out sum3_out,
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold_loop
          { start := start, «end» := AspisX1.aspis_r1_cost_probe.compact.QUERIES }
          openings queries c_x1 (trQueryGeometry geometry) sec_x1 (trEbyKDot right_pa) =
          ok (.Ok (), sec_x1_out, trEbyKDot right_pa_out) ∧
        sec_x1_out.val[0]'(by simp) = trEbyKDot (sec_pa_out.val[0]'(by simp)) ∧
        sec_x1_out.val[2]'(by simp) = trEbyKDot (sec_pa_out.val[2]'(by simp)) ∧
        EDotInv (trEbyKDot (sec_pa_out.val[1]'(by simp))) 44 sum1_out ∧
        EDotInv (sec_x1_out.val[1]'(by simp)) 22 sum1_out ∧
        EDotInv (trEbyKDot (sec_pa_out.val[3]'(by simp))) 44 sum3_out ∧
        EDotInv (sec_x1_out.val[3]'(by simp)) 22 sum3_out := by
  intro rem
  induction rem with
  | zero =>
      intro start sec_pa sec_x1 right_pa sum1 sum3 hrem hle h0 h2 h1p h1x h3p h3x sec_pa_out right_pa_out hpa
      have hs22 : start.val = 22 := by omega
      have hQ_pa : ProverAspis.compact.QUERIES = 22#usize := by unfold ProverAspis.compact.QUERIES; rfl
      have hQ_x1 : AspisX1.aspis_r1_cost_probe.compact.QUERIES = 22#usize := by
        unfold AspisX1.aspis_r1_cost_probe.compact.QUERIES; rfl
      have hnone := AspisRefine.Parser.range_next_none { start := start, «end» := 22#usize } (by simp [hs22])
      unfold ProverAspis.verifier.candidate.one_tx.second_fold_loop at hpa
      rw [hQ_pa, loop_step_s] at hpa
      simp! only [ProverAspis.verifier.candidate.one_tx.second_fold_loop.body, hnone, bind_ok] at hpa
      have hpair := ok_inj_l hpa
      have hs_eq : sec_pa = sec_pa_out := congrArg (fun t => t.2.1) hpair
      have hr_eq : right_pa = right_pa_out := congrArg (fun t => t.2.2) hpair
      subst hs_eq; subst hr_eq
      refine ⟨sec_x1, sum1, sum3, ?_, h0, h2, by simpa [hs22] using h1p, by simpa [hs22] using h1x,
        by simpa [hs22] using h3p, by simpa [hs22] using h3x⟩
      unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold_loop
      rw [hQ_x1, loop_step_s]
      simp! only [AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold_loop.body, hnone, bind_ok]
  | succ rem ih =>
      intro start sec_pa sec_x1 right_pa sum1 sum3 hrem hle h0 h2 h1p h1x h3p h3x sec_pa_out right_pa_out hpa
      have hlt : start.val < 22 := by omega
      let i0 : Fin 22 := ⟨start.val, hlt⟩
      have hQ_pa : ProverAspis.compact.QUERIES = 22#usize := by unfold ProverAspis.compact.QUERIES; rfl
      have hQ_x1 : AspisX1.aspis_r1_cost_probe.compact.QUERIES = 22#usize := by
        unfold AspisX1.aspis_r1_cost_probe.compact.QUERIES; rfl
      obtain ⟨iter1, hnext, hit1_s, hit1_e⟩ :=
        AspisRefine.Parser.range_next_some { start := start, «end» := 22#usize } (by simpa using hlt)
      have hit1_pa : iter1 = { start := iter1.start, «end» := ProverAspis.compact.QUERIES } := by
        rcases iter1 with ⟨s1, e1⟩; dsimp only at hit1_e; subst hit1_e; rw [hQ_pa]
      have hit1_x1 : iter1 = { start := iter1.start, «end» := AspisX1.aspis_r1_cost_probe.compact.QUERIES } := by
        rcases iter1 with ⟨s1, e1⟩; dsimp only at hit1_e; subst hit1_e; rw [hQ_x1]
      -- Step PA `second_fold_loop` once
      unfold ProverAspis.verifier.candidate.one_tx.second_fold_loop at hpa
      rw [hQ_pa, loop_step_s] at hpa
      dsimp only at hpa
      obtain ⟨cf_body, hbody_pa, hloop_rest⟩ := res_bind_eq_ok hpa
      unfold ProverAspis.verifier.candidate.one_tx.second_fold_loop.body at hbody_pa
      simp! only [hnext, bind_ok] at hbody_pa
      obtain ⟨i1, hi1, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      simp only [Aeneas.Std.lift, bind_ok] at hbody_pa
      obtain ⟨q, hq, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      obtain ⟨v_pa, hv_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      have hi1_val : i1 = 832#usize := by
        have hOP : ProverAspis.compact.OPENING = ok 832#usize := by
          rw [eq_compact_OPENING]; exact AspisRefine.Parser.opening_bytes
        exact ok_inj_l (hi1.symm.trans hOP)
      have hq_eq : q = AspisRefine.Parser.byteSlice openings (i0.val * 832) 832 := by
        subst hi1_val
        have h832 : (832#usize : Usize).val = 832 := rfl
        have h1 : (1#usize : Usize).val = 1 := rfl
        have hm1 : (Usize.wrapping_mul start 832#usize).val = start.val * 832 := by
          apply geometry_small_mul; rw [h832]; omega
        have ha1 : (Usize.wrapping_add start 1#usize).val = start.val + 1 := by
          rw [geometry_small_add, h1]; rw [h1]; omega
        have hm2 : (Usize.wrapping_mul (Usize.wrapping_add start 1#usize) 832#usize).val = (start.val + 1) * 832 := by
          rw [geometry_small_mul, ha1, h832]; rw [ha1, h832]; omega
        unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
          core.slice.index.SliceIndexRangeUsizeSlice.index at hq
        dsimp only at hq
        have hcond : Usize.wrapping_mul start 832#usize ≤ Usize.wrapping_mul (Usize.wrapping_add start 1#usize) 832#usize ∧
            (Usize.wrapping_mul (Usize.wrapping_add start 1#usize) 832#usize).val ≤ openings.length := by
          refine ⟨?_, ?_⟩
          · change (Usize.wrapping_mul _ _).val ≤ (Usize.wrapping_mul _ _).val; rw [hm1, hm2]; omega
          · rw [hm2, Slice.length]; omega
        simp only [hcond, and_self, ↓reduceIte] at hq
        have hq_ok := (ok_inj_l hq).symm
        rw [hq_ok]
        apply slice_ext_s
        simp only [Slice.from_val, AspisRefine.Parser.byteSlice, hm1, hm2, List.slice, i0]
        have hsub832 : (start.val + 1) * 832 - start.val * 832 = 832 := by omega
        rw [hsub832]
      have hqlen : 800 ≤ q.val.length := by
        rw [hq_eq, AspisRefine.Parser.byteSlice_length _ _ _ (by have := i0.isLt; omega)]; decide
      let f_i : Fin 4 → AspisWideTower.WideExact := fun k => Classical.choose (hsec i0 k)
      have hf_i : ∀ k : Fin 4, AspisR1.FoldedLeafCodec.decodeWide
          (codecModelBytes (finalMessageCell (finalSecondLeaf q) k.val)) = some (f_i k) := by
        intro k; rw [hq_eq]; exact Classical.choose_spec (hsec i0 k)
      have ⟨hv_x1, hv_canon⟩ := pa_second_fold_read_eq_x1 q hqlen f_i hf_i v_pa hv_pa
      have hwe0 : Array.index_usize v_pa 0#usize = ok (v_pa.val[0]'(by simp)) := by simp [Array.index_usize]
      have hwe1 : Array.index_usize v_pa 1#usize = ok (v_pa.val[1]'(by simp)) := by simp [Array.index_usize]
      have hwe2 : Array.index_usize v_pa 2#usize = ok (v_pa.val[2]'(by simp)) := by simp [Array.index_usize]
      have hwe3 : Array.index_usize v_pa 3#usize = ok (v_pa.val[3]'(by simp)) := by simp [Array.index_usize]
      simp only [hwe0, hwe1, hwe2, hwe3, bind_ok] at hbody_pa
      obtain ⟨u_pa, hu_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      obtain ⟨w_pa, hw_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      obtain ⟨d1_pa, hd1_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      obtain ⟨d2_pa, hd2_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      obtain ⟨l_pa, hl_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      -- Obtain line/rho/geometry facts from `CoeffsRel` + `CanonQueryGeometryFull`
      have hline_pa_len : start.val < c_pa.line.val.length := by have := hrel.2.1; omega
      have hrho_pa_len : start.val < c_pa.rho.val.length := by have := hrel.2.2.1; omega
      have hline_x1_len : start.val < c_x1.line.val.length := by have := hrel.2.2.2.2.2.1; omega
      have hcirc_pa_len : start.val < c_pa.circle.val.length := by have := hrel.1; omega
      have hl_pa_eq : l_pa = c_pa.line.val[start.val]'hline_pa_len :=
        ok_inj_l (hl_pa.symm.trans (vec_index_usize_ok c_pa.line start hline_pa_len))
      have hline_x1_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array AspisX1.aspis_core.field.QM31 6#usize))
          c_x1.line start = ok (c_x1.line.val[start.val]'hline_x1_len) :=
        vec_index_usize_ok c_x1.line start hline_x1_len
      have hrel_i := hrel.2.2.2.2.2.2 i0 hcirc_pa_len hline_pa_len hrho_pa_len hline_x1_len
      obtain ⟨_, hrho_pa_canon, hl_pa_canon, hl0_eq, hl3_eq, ha_geom, hgeom_pa, hmul_l1, hmul_l2, hmul_l4, hmul_l5⟩ := hrel_i
      have hstart_ofNat : UScalar.ofNatCore i0.val (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega) = start :=
        UScalar.eq_of_val_eq rfl
      rw [hstart_ofNat] at hgeom_pa
      obtain ⟨ha_geom', hgeom_pa', hgeom_x1', hgeom_canon'⟩ := hgeom.2.2.2.2 start hlt
      have hageq : ha_geom = ha_geom' := ok_inj_l (hgeom_pa.symm.trans hgeom_pa')
      subst hageq
      have hgeom_x1 : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_query (trQueryGeometry geometry) start = ok ha_geom := hgeom_x1'
      have hgeom_canon := hgeom_canon'
      let lx := ha_geom.val[2]'(by simp)
      let ly := ha_geom.val[3]'(by simp)
      have hlx_c : PVQM31.CanonM31 lx := hgeom_canon ⟨2, by decide⟩
      have hly_c : PVQM31.CanonM31 ly := hgeom_canon ⟨3, by decide⟩
      -- X1 arithmetic on `v_x1 = mapArray trWideExact v_pa` via `final_second_arithmetic`
      obtain ⟨u_x1, w_x1, d1_x1, d2_x1, p1_x1, p2_x1, a_x1, b_x1, c_x1_w, d_x1_w,
        hu_x1, hw_x1, hd1_x1, hd2_x1, hp1_x1, hp2_x1, ha_x1, hb_x1, hc_x1_w, hd_x1_w,
        habcd_canon, habcd_abs⟩ := final_second_arithmetic (mapArray trWideExact v_pa) lx ly hv_canon
      have hv_idx : ∀ (k : ℕ) (hk : k < 4), (mapArray trWideExact v_pa).val[k]'(by simp; omega) = trWideExact (v_pa.val[k]'(by simp; omega)) := by
        intro k hk; simp [mapArray_val]
      have hu_eq : trWideExact u_pa = u_x1 := by
        have h1 : AspisX1.aspis_core.field.wide_exact.WideExact.add (trWideExact (v_pa.val[0]'(by simp))) (trWideExact (v_pa.val[1]'(by simp))) = ok (trWideExact u_pa) := by
          rw [pa_wide_add_eq_x1, hu_pa, mapRes_ok]
        rw [hv_idx 0 (by decide), hv_idx 1 (by decide)] at hu_x1
        exact ok_inj_l (h1.symm.trans hu_x1)
      have hw_eq : trWideExact w_pa = w_x1 := by
        have h1 : AspisX1.aspis_core.field.wide_exact.WideExact.add (trWideExact (v_pa.val[2]'(by simp))) (trWideExact (v_pa.val[3]'(by simp))) = ok (trWideExact w_pa) := by
          rw [pa_wide_add_eq_x1, hw_pa, mapRes_ok]
        rw [hv_idx 2 (by decide), hv_idx 3 (by decide)] at hw_x1
        exact ok_inj_l (h1.symm.trans hw_x1)
      have hd1_eq : trWideExact d1_pa = d1_x1 := by
        have h1 : AspisX1.aspis_core.field.wide_exact.WideExact.sub (trWideExact (v_pa.val[0]'(by simp))) (trWideExact (v_pa.val[1]'(by simp))) = ok (trWideExact d1_pa) := by
          rw [pa_wide_sub_eq_x1, hd1_pa, mapRes_ok]
        rw [hv_idx 0 (by decide), hv_idx 1 (by decide)] at hd1_x1
        exact ok_inj_l (h1.symm.trans hd1_x1)
      have hd2_eq : trWideExact d2_pa = d2_x1 := by
        have h1 : AspisX1.aspis_core.field.wide_exact.WideExact.sub (trWideExact (v_pa.val[3]'(by simp))) (trWideExact (v_pa.val[2]'(by simp))) = ok (trWideExact d2_pa) := by
          rw [pa_wide_sub_eq_x1, hd2_pa, mapRes_ok]
        rw [hv_idx 3 (by decide), hv_idx 2 (by decide)] at hd2_x1
        exact ok_inj_l (h1.symm.trans hd2_x1)
      have cd1 : CanonWide d1_pa := by
        rw [canonWide_iff_canonE_tr, hd1_eq]
        obtain ⟨z, hz, cz, _⟩ := wide_sub_refines _ _ (hv_canon 0) (hv_canon 1)
        exact (ok_inj_l (hd1_x1.symm.trans hz)) ▸ cz
      have cd2 : CanonWide d2_pa := by
        rw [canonWide_iff_canonE_tr, hd2_eq]
        obtain ⟨z, hz, cz, _⟩ := wide_sub_refines _ _ (hv_canon 3) (hv_canon 2)
        exact (ok_inj_l (hd2_x1.symm.trans hz)) ▸ cz
      have ed1_abs : absE d1_x1 = absE ((mapArray trWideExact v_pa).val[0]'(by simp)) - absE ((mapArray trWideExact v_pa).val[1]'(by simp)) := by
        obtain ⟨z, hz, _, ez⟩ := wide_sub_refines _ _ (hv_canon 0) (hv_canon 1)
        exact (ok_inj_l (hd1_x1.symm.trans hz)) ▸ ez
      have ed2_abs : absE d2_x1 = absE ((mapArray trWideExact v_pa).val[3]'(by simp)) - absE ((mapArray trWideExact v_pa).val[2]'(by simp)) := by
        obtain ⟨z, hz, _, ez⟩ := wide_sub_refines _ _ (hv_canon 3) (hv_canon 2)
        exact (ok_inj_l (hd2_x1.symm.trans hz)) ▸ ez
      -- Unpack PA's 7 pushes: sec[0], sec[1] x2, sec[2], sec[3] x2, right
      have hmut_s0 := array_index_mut_ok_s sec_pa 0#usize (by decide)
      simp! only [hmut_s0, bind_ok] at hbody_pa
      obtain ⟨we4_pa, hwe4_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      have hwe4_eq : trWideExact we4_pa = a_x1 := by
        have h1 : AspisX1.aspis_core.field.wide_exact.WideExact.add (trWideExact u_pa) (trWideExact w_pa) = ok (trWideExact we4_pa) := by
          rw [pa_wide_add_eq_x1, hwe4_pa, mapRes_ok]
        rw [hu_eq, hw_eq] at h1; exact ok_inj_l (h1.symm.trans ha_x1)
      have hwe4_c : CanonWide we4_pa := by rw [canonWide_iff_canonE_tr, hwe4_eq]; exact habcd_canon 0
      have hl_idx0 : Array.index_usize l_pa 0#usize = ok (l_pa.val[0]'(by simp)) := by simp [Array.index_usize]
      rw [hl_idx0, bind_ok] at hbody_pa
      obtain ⟨⟨r0, ek1_pa⟩, hpe0_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      have hcf0_ok : r0 = .Ok () := by
        cases r0 with
        | Ok u => cases u; rfl
        | Err _ =>
            simp! [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hbody_pa
            subst hbody_pa; simp at hloop_rest
      subst hcf0_ok
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hbody_pa
      have hpe0_x1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e (sec_x1.val[0]'(by simp)) a_x1
          ((c_x1.line.val[start.val]'hline_x1_len).val[0]'(by simp)) = ok (.Ok (), trEbyKDot ek1_pa) := by
        have h1 := (pa_push_e_lift (sec_pa.val[0]'(by simp)) we4_pa (l_pa.val[0]'(by simp))
          (.Ok (), ek1_pa) hpe0_pa).1
        rw [hl_pa_eq] at h1
        rw [h0, ← hwe4_eq, hl0_eq]; simpa [HasTr.tr, mapCoreResult] using h1
      -- Push 1a & 1b on PA sec[1]
      let sec1_pa := sec_pa.set 0#usize ek1_pa
      have hmut_s1a := array_index_mut_ok_s sec1_pa 1#usize (by decide)
      have hs1a_get : sec1_pa.val[(1#usize).val]'(by simp) = sec_pa.val[1]'(by simp) := by simp [sec1_pa]
      dsimp only [sec1_pa] at hmut_s1a hs1a_get
      simp! only [hmut_s1a, bind_ok] at hbody_pa
      have hl_idx1 : Array.index_usize l_pa 1#usize = ok (l_pa.val[1]'(by simp)) := by simp [Array.index_usize]
      rw [hl_idx1, bind_ok] at hbody_pa
      obtain ⟨⟨r1a, ek3_pa⟩, hpe1a_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      rw [hs1a_get] at hpe1a_pa
      obtain ⟨hr1a_ok, h1p_mid⟩ := edotInv_push_pa h1p (by omega) d1_pa (l_pa.val[1]'(by simp)) cd1 (by rw [hl_pa_eq]; exact hl_pa_canon ⟨1, by decide⟩) hpe1a_pa
      subst hr1a_ok
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hbody_pa
      let sec2_pa := sec1_pa.set 1#usize ek3_pa
      have hmut_s1b := array_index_mut_ok_s sec2_pa 1#usize (by decide)
      have hs1b_get : sec2_pa.val[(1#usize).val]'(by simp) = ek3_pa := by simp [sec2_pa]
      dsimp only [sec2_pa, sec1_pa] at hmut_s1b hs1b_get
      simp! only [hmut_s1b, bind_ok] at hbody_pa
      have hl_idx2 : Array.index_usize l_pa 2#usize = ok (l_pa.val[2]'(by simp)) := by simp [Array.index_usize]
      rw [hl_idx2, bind_ok] at hbody_pa
      obtain ⟨⟨r1b, ek5_pa⟩, hpe1b_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      rw [hs1b_get] at hpe1b_pa
      obtain ⟨hr1b_ok, h1p_next⟩ := edotInv_push_pa h1p_mid (by omega) d2_pa (l_pa.val[2]'(by simp)) cd2 (by rw [hl_pa_eq]; exact hl_pa_canon ⟨2, by decide⟩) hpe1b_pa
      subst hr1b_ok
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hbody_pa
      -- Push 2 on PA sec[2]
      let sec3_pa := sec2_pa.set 1#usize ek5_pa
      have hmut_s2 := array_index_mut_ok_s sec3_pa 2#usize (by decide)
      have hs2_get : sec3_pa.val[(2#usize).val]'(by simp) = sec_pa.val[2]'(by simp) := by simp [sec3_pa, sec2_pa, sec1_pa]
      dsimp only [sec3_pa, sec2_pa, sec1_pa] at hmut_s2 hs2_get
      simp! only [hmut_s2, bind_ok] at hbody_pa
      obtain ⟨we5_pa, hwe5_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      have hwe5_eq : trWideExact we5_pa = c_x1_w := by
        have h1 : AspisX1.aspis_core.field.wide_exact.WideExact.sub (trWideExact u_pa) (trWideExact w_pa) = ok (trWideExact we5_pa) := by
          rw [pa_wide_sub_eq_x1, hwe5_pa, mapRes_ok]
        rw [hu_eq, hw_eq] at h1; exact ok_inj_l (h1.symm.trans hc_x1_w)
      have hwe5_c : CanonWide we5_pa := by rw [canonWide_iff_canonE_tr, hwe5_eq]; exact habcd_canon 2
      have hl_idx3 : Array.index_usize l_pa 3#usize = ok (l_pa.val[3]'(by simp)) := by simp [Array.index_usize]
      rw [hl_idx3, bind_ok] at hbody_pa
      obtain ⟨⟨r2, ek7_pa⟩, hpe2_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      rw [hs2_get] at hpe2_pa
      have hcf2_ok : r2 = .Ok () := by
        cases r2 with
        | Ok u => cases u; rfl
        | Err _ =>
            simp! [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hbody_pa
            subst hbody_pa; simp at hloop_rest
      subst hcf2_ok
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hbody_pa
      have hpe2_x1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e (sec_x1.val[2]'(by simp)) c_x1_w
          ((c_x1.line.val[start.val]'hline_x1_len).val[3]'(by simp)) = ok (.Ok (), trEbyKDot ek7_pa) := by
        have h1 := (pa_push_e_lift (sec_pa.val[2]'(by simp)) we5_pa (l_pa.val[3]'(by simp))
          (.Ok (), ek7_pa) hpe2_pa).1
        rw [hl_pa_eq] at h1
        rw [h2, ← hwe5_eq, hl3_eq]; simpa [HasTr.tr, mapCoreResult] using h1
      -- Push 3a & 3b on PA sec[3]
      let sec4_pa := sec3_pa.set 2#usize ek7_pa
      have hmut_s3a := array_index_mut_ok_s sec4_pa 3#usize (by decide)
      have hs3a_get : sec4_pa.val[(3#usize).val]'(by simp) = sec_pa.val[3]'(by simp) := by simp [sec4_pa, sec3_pa, sec2_pa, sec1_pa]
      dsimp only [sec4_pa, sec3_pa, sec2_pa, sec1_pa] at hmut_s3a hs3a_get
      simp! only [hmut_s3a, bind_ok] at hbody_pa
      have hl_idx4 : Array.index_usize l_pa 4#usize = ok (l_pa.val[4]'(by simp)) := by simp [Array.index_usize]
      rw [hl_idx4, bind_ok] at hbody_pa
      obtain ⟨⟨r3a, ek9_pa⟩, hpe3a_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      rw [hs3a_get] at hpe3a_pa
      obtain ⟨hr3a_ok, h3p_mid⟩ := edotInv_push_pa h3p (by omega) d1_pa (l_pa.val[4]'(by simp)) cd1 (by rw [hl_pa_eq]; exact hl_pa_canon ⟨4, by decide⟩) hpe3a_pa
      subst hr3a_ok
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hbody_pa
      let sec5_pa := sec4_pa.set 3#usize ek9_pa
      have hmut_s3b := array_index_mut_ok_s sec5_pa 3#usize (by decide)
      have hs3b_get : sec5_pa.val[(3#usize).val]'(by simp) = ek9_pa := by simp [sec5_pa]
      dsimp only [sec5_pa, sec4_pa, sec3_pa, sec2_pa, sec1_pa] at hmut_s3b hs3b_get
      simp! only [hmut_s3b, bind_ok] at hbody_pa
      have hl_idx5 : Array.index_usize l_pa 5#usize = ok (l_pa.val[5]'(by simp)) := by simp [Array.index_usize]
      rw [hl_idx5, bind_ok] at hbody_pa
      obtain ⟨⟨r3b, ek11_pa⟩, hpe3b_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      rw [hs3b_get] at hpe3b_pa
      obtain ⟨hr3b_ok, h3p_next⟩ := edotInv_push_pa h3p_mid (by omega) d2_pa (l_pa.val[5]'(by simp)) cd2 (by rw [hl_pa_eq]; exact hl_pa_canon ⟨5, by decide⟩) hpe3b_pa
      subst hr3b_ok
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hbody_pa
      -- Push right
      obtain ⟨i5, hi5, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      obtain ⟨i7, hi7, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      obtain ⟨we6_pa, hwe6_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      obtain ⟨q7_pa, hq7_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      obtain ⟨⟨r6, right1_pa⟩, hpe_r_pa, hbody_pa⟩ := res_bind_eq_ok hbody_pa
      have hcf6_ok : r6 = .Ok () := by
        cases r6 with
        | Ok u => cases u; rfl
        | Err _ =>
            simp! [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hbody_pa
            subst hbody_pa; simp at hloop_rest
      subst hcf6_ok
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hbody_pa
      have hcf_eq : cf_body = ControlFlow.cont (iter1, sec5_pa.set 3#usize ek11_pa, right1_pa) :=
        (ok_inj_l hbody_pa).symm
      subst hcf_eq
      -- Right push matches X1 identically
      have hwe6_x1 : Array.index_usize (mapArray trWideExact v_pa) i7 = ok (trWideExact we6_pa) := by
        have hlt7 : i7.val < 4 := by
          unfold Array.index_usize at hwe6_pa
          by_contra hge
          have hnone7' : v_pa[i7]? = none := List.getElem?_eq_none (by simp; omega)
          rw [hnone7'] at hwe6_pa; dsimp only at hwe6_pa
          have hwp : (fail Error.arrayOutOfBounds : Result ProverAspis.aspis_core.field.wide_exact.WideExact) ⦃ fun _ => True ⦄ :=
            hwe6_pa ▸ (WP.spec_ok we6_pa).mpr trivial
          exact False.elim ((WP.spec_fail Error.arrayOutOfBounds (p := fun (_ : ProverAspis.aspis_core.field.wide_exact.WideExact) => True)).mp hwp)
        have hw6_val : we6_pa = v_pa.val[i7.val]'(by simp; omega) := by
          unfold Array.index_usize at hwe6_pa
          have hs7 : v_pa[i7]? = some (v_pa.val[i7.val]'(by simp; omega)) := List.getElem?_eq_getElem (by simp; omega)
          rw [hs7] at hwe6_pa; exact (ok_inj_l hwe6_pa).symm
        simp [Array.index_usize, hlt7, mapArray_val, hw6_val]
      have hwe6_c : CanonWide we6_pa := by
        have hlt7 : i7.val < 4 := by
          unfold Array.index_usize at hwe6_pa
          by_contra hge
          have hnone7' : v_pa[i7]? = none := List.getElem?_eq_none (by simp; omega)
          rw [hnone7'] at hwe6_pa; dsimp only at hwe6_pa
          have hwp : (fail Error.arrayOutOfBounds : Result ProverAspis.aspis_core.field.wide_exact.WideExact) ⦃ fun _ => True ⦄ :=
            hwe6_pa ▸ (WP.spec_ok we6_pa).mpr trivial
          exact False.elim ((WP.spec_fail Error.arrayOutOfBounds (p := fun (_ : ProverAspis.aspis_core.field.wide_exact.WideExact) => True)).mp hwp)
        have hw6_val : we6_pa = v_pa.val[i7.val]'(by simp; omega) := by
          unfold Array.index_usize at hwe6_pa
          have hs7 : v_pa[i7]? = some (v_pa.val[i7.val]'(by simp; omega)) := List.getElem?_eq_getElem (by simp; omega)
          rw [hs7] at hwe6_pa; exact (ok_inj_l hwe6_pa).symm
        rw [canonWide_iff_canonE_tr, hw6_val]
        simpa [mapArray_val] using hv_canon ⟨i7.val, hlt7⟩
      have hq7_val : q7_pa = c_pa.rho.val[start.val]'hrho_pa_len :=
        ok_inj_l (hq7_pa.symm.trans (vec_index_usize_ok c_pa.rho start hrho_pa_len))
      have hq7_x1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice AspisX1.aspis_core.field.QM31)
          c_x1.rho start = ok (trQM31 q7_pa) := by
        have hr_x1_len : start.val < c_x1.rho.val.length := by rw [hrel.2.2.2.2.1, List.length_map]; exact hrho_pa_len
        refine (vec_index_usize_ok c_x1.rho start hr_x1_len).trans (congrArg ok ?_)
        have hmap := hrel.2.2.2.2.1
        rw [hq7_val]
        have hq := congrArg (fun l => l[start.val]?) hmap
        simp only [List.getElem?_eq_getElem hr_x1_len, List.getElem?_map,
          List.getElem?_eq_getElem hrho_pa_len, Option.map_some, Option.some.injEq] at hq
        exact hq
      have hpe_r_x1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_e (trEbyKDot right_pa)
          (trWideExact we6_pa) (trQM31 q7_pa) = ok (.Ok (), trEbyKDot right1_pa) := by
        have h1 := (pa_push_e_lift right_pa we6_pa q7_pa (.Ok (), right1_pa) hpe_r_pa).1
        simpa [HasTr.tr, mapCoreResult] using h1
      -- Now execute X1's pushes on sec_x1[1] and sec_x1[3] and prove sum equality by `ring`!
      have hc_l0_x1 : AspisRefine.CanonQM31 ((c_x1.line.val[start.val]'hline_x1_len).val[0]'(by simp)) := by
        rw [hl0_eq]; exact canonQM31_tr _ (hl_pa_canon ⟨0, by decide⟩)
      have hc_l3_x1 : AspisRefine.CanonQM31 ((c_x1.line.val[start.val]'hline_x1_len).val[3]'(by simp)) := by
        rw [hl3_eq]; exact canonQM31_tr _ (hl_pa_canon ⟨3, by decide⟩)
      obtain ⟨ek3_x1, hpe1_x1, h1x_next⟩ :=
        edotInv_push_x1 h1x (by omega) b_x1 ((c_x1.line.val[start.val]'hline_x1_len).val[0]'(by simp))
          (habcd_canon 1) hc_l0_x1
      obtain ⟨ek7_x1, hpe3_x1, h3x_next⟩ :=
        edotInv_push_x1 h3x (by omega) d_x1_w ((c_x1.line.val[start.val]'hline_x1_len).val[3]'(by simp))
          (habcd_canon 3) hc_l3_x1
      -- Algebraic identity for channel 1: `d1*(r*lx) + d2*(r*ly) = (d1*lx + d2*ly)*r`
      have hsum1_eq :
          sum1 + absE (trWideExact d1_pa) * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (trQM31 (l_pa.val[1]'(by simp)))) +
            absE (trWideExact d2_pa) * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (trQM31 (l_pa.val[2]'(by simp)))) =
          sum1 + absE b_x1 * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 ((c_x1.line.val[start.val]'hline_x1_len).val[0]'(by simp))) := by
        have h1_abs := pa_qm31_mul_m31_abs _ _ lx (hl_pa_canon ⟨0, by decide⟩) hlx_c hmul_l1
        have h2_abs := pa_qm31_mul_m31_abs _ _ ly (hl_pa_canon ⟨0, by decide⟩) hly_c hmul_l2
        have hb_abs : absE b_x1 = absE d1_x1 * algebraMap QM31Exact AspisWideTower.WideExact (algebraMap M31Exact QM31Exact (absM31 lx)) +
            absE d2_x1 * algebraMap QM31Exact AspisWideTower.WideExact (algebraMap M31Exact QM31Exact (absM31 ly)) := by
          have := habcd_abs 1
          simpa [finalSecondRaw, ed1_abs, ed2_abs] using this
        rw [hl_pa_eq, h1_abs, h2_abs, hd1_eq, hd2_eq, hb_abs, hl0_eq]
        simp only [map_mul]
        ring
      -- Algebraic identity for channel 3: `d1*(rz*lx) + d2*(-(rz*ly)) = (d1*lx - d2*ly)*rz`
      have hsum3_eq :
          sum3 + absE (trWideExact d1_pa) * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (trQM31 (l_pa.val[4]'(by simp)))) +
            absE (trWideExact d2_pa) * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (trQM31 (l_pa.val[5]'(by simp)))) =
          sum3 + absE d_x1_w * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 ((c_x1.line.val[start.val]'hline_x1_len).val[3]'(by simp))) := by
        have h4_abs := pa_qm31_mul_m31_abs _ _ lx (hl_pa_canon ⟨3, by decide⟩) hlx_c hmul_l4
        obtain ⟨q_neg_in, hq_mul, hq_neg⟩ := res_bind_eq_ok hmul_l5
        have hq_mul_c : PVQM31.CanonQM31 q_neg_in := by
          have hx1_q : AspisX1.aspis_core.field.QM31.mul_m31 (trQM31 ((c_pa.line.val[start.val]'hline_pa_len).val[3]'(by simp))) ly = ok (trQM31 q_neg_in) := by
            rw [pa_qm31_mul_m31_eq_x1, hq_mul, mapRes_ok]
          obtain ⟨z, hz, cz, _⟩ := qm31_mul_m31_refines _ ly (canonQM31_tr _ (hl_pa_canon ⟨3, by decide⟩)) hly_c
          have heq := ok_inj_l (hz.symm.trans hx1_q)
          have cz' : AspisRefine.CanonQM31 (trQM31 q_neg_in) := heq ▸ cz
          exact ⟨⟨cz'.1.1, cz'.1.2⟩, ⟨cz'.2.1, cz'.2.2⟩⟩
        have hq_mul_abs := pa_qm31_mul_m31_abs _ _ ly (hl_pa_canon ⟨3, by decide⟩) hly_c hq_mul
        have h5_abs := pa_qm31_neg_abs q_neg_in _ hq_mul_c hq_neg
        have hd_abs : absE d_x1_w = absE d1_x1 * algebraMap QM31Exact AspisWideTower.WideExact (algebraMap M31Exact QM31Exact (absM31 lx)) -
            absE d2_x1 * algebraMap QM31Exact AspisWideTower.WideExact (algebraMap M31Exact QM31Exact (absM31 ly)) := by
          have := habcd_abs 3
          simpa [finalSecondRaw, ed1_abs, ed2_abs] using this
        rw [hl_pa_eq, h4_abs, h5_abs, hq_mul_abs, hd1_eq, hd2_eq, hd_abs, hl3_eq]
        simp only [map_neg, map_mul]
        ring
      -- Build next X1 array `sec_x1_next`
      let sec_x1_1 := sec_x1.set 0#usize (trEbyKDot ek1_pa)
      let sec_x1_2 := sec_x1_1.set 1#usize ek3_x1
      let sec_x1_3 := sec_x1_2.set 2#usize (trEbyKDot ek7_pa)
      let sec_x1_next := sec_x1_3.set 3#usize ek7_x1
      let sec_pa_next := sec5_pa.set 3#usize ek11_pa
      -- Evaluate X1 `second_fold_loop.body`
      have hbody_x1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold_loop.body
          openings queries c_x1 (trQueryGeometry geometry)
          { start := start, «end» := 22#usize } sec_x1 (trEbyKDot right_pa) =
          ok (.cont (iter1, sec_x1_next, trEbyKDot right1_pa)) := by
        unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold_loop.body
        have hOP_eq : AspisX1.aspis_r1_cost_probe.compact.OPENING = ok i1 := by
          rw [← eq_compact_OPENING]; exact hi1
        have hwe0_x : Array.index_usize (mapArray trWideExact v_pa) 0#usize = ok ((mapArray trWideExact v_pa).val[0]'(by simp)) := by simp [Array.index_usize]
        have hwe1_x : Array.index_usize (mapArray trWideExact v_pa) 1#usize = ok ((mapArray trWideExact v_pa).val[1]'(by simp)) := by simp [Array.index_usize]
        have hwe2_x : Array.index_usize (mapArray trWideExact v_pa) 2#usize = ok ((mapArray trWideExact v_pa).val[2]'(by simp)) := by simp [Array.index_usize]
        have hwe3_x : Array.index_usize (mapArray trWideExact v_pa) 3#usize = ok ((mapArray trWideExact v_pa).val[3]'(by simp)) := by simp [Array.index_usize]
        have hlx_i : Array.index_usize ha_geom 2#usize = ok lx := by simp [Array.index_usize, lx]
        have hly_i : Array.index_usize ha_geom 3#usize = ok ly := by simp [Array.index_usize, ly]
        have hmut0_x := array_index_mut_ok_s sec_x1 0#usize (by decide)
        have hmut1_x := array_index_mut_ok_s sec_x1_1 1#usize (by decide)
        have hmut2_x := array_index_mut_ok_s sec_x1_2 2#usize (by decide)
        have hmut3_x := array_index_mut_ok_s sec_x1_3 3#usize (by decide)
        have hget0_x : sec_x1.val[(0#usize).val]'(by simp) = sec_x1.val[0]'(by simp) := rfl
        have hget1_x : sec_x1_1.val[(1#usize).val]'(by simp) = sec_x1.val[1]'(by simp) := by simp [sec_x1_1]
        have hget2_x : sec_x1_2.val[(2#usize).val]'(by simp) = sec_x1.val[2]'(by simp) := by simp [sec_x1_2, sec_x1_1]
        have hget3_x : sec_x1_3.val[(3#usize).val]'(by simp) = sec_x1.val[3]'(by simp) := by simp [sec_x1_3, sec_x1_2, sec_x1_1]
        have hl0_xi : Array.index_usize (c_x1.line.val[start.val]'hline_x1_len) 0#usize = ok ((c_x1.line.val[start.val]'hline_x1_len).val[0]'(by simp)) := by simp [Array.index_usize]
        have hl3_xi : Array.index_usize (c_x1.line.val[start.val]'hline_x1_len) 3#usize = ok ((c_x1.line.val[start.val]'hline_x1_len).val[3]'(by simp)) := by simp [Array.index_usize]
        rw [hget0_x] at hmut0_x; rw [hget1_x] at hmut1_x; rw [hget2_x] at hmut2_x; rw [hget3_x] at hmut3_x
        dsimp only [sec_x1_1, sec_x1_2, sec_x1_3] at hmut1_x hmut2_x hmut3_x
        simp! only [hnext, hOP_eq, Aeneas.Std.lift, bind_ok, hq, hv_x1,
          hwe0_x, hwe1_x, hwe2_x, hwe3_x, hu_x1, hw_x1, hd1_x1, hd2_x1,
          hline_x1_idx, hgeom_x1, hlx_i, hly_i, hp1_x1, hp2_x1,
          hmut0_x, ha_x1, hl0_xi, hpe0_x1, core.result.Result.Insts.CoreOpsTry.branch,
          hmut1_x, hb_x1, hpe1_x1, hmut2_x, hc_x1_w, hl3_xi, hpe2_x1,
          hmut3_x, hd_x1_w, hpe3_x1, hi5, hi7, hwe6_x1, hq7_x1, hpe_r_x1]
        rfl
      -- Apply IH on `iter1.start = start.val + 1`
      dsimp only at hit1_s
      rw [hit1_pa] at hloop_rest
      have hsp0 : sec_pa_next.val[0]'(by simp) = ek1_pa := by simp [sec_pa_next, sec5_pa, sec4_pa, sec3_pa, sec2_pa, sec1_pa]
      have hsp1 : sec_pa_next.val[1]'(by simp) = ek5_pa := by simp [sec_pa_next, sec5_pa, sec4_pa, sec3_pa, sec2_pa, sec1_pa]
      have hsp2 : sec_pa_next.val[2]'(by simp) = ek7_pa := by simp [sec_pa_next, sec5_pa, sec4_pa, sec3_pa, sec2_pa, sec1_pa]
      have hsp3 : sec_pa_next.val[3]'(by simp) = ek11_pa := by simp [sec_pa_next]
      have hsx0 : sec_x1_next.val[0]'(by simp) = trEbyKDot ek1_pa := by simp [sec_x1_next, sec_x1_3, sec_x1_2, sec_x1_1]
      have hsx1 : sec_x1_next.val[1]'(by simp) = ek3_x1 := by simp [sec_x1_next, sec_x1_3, sec_x1_2]
      have hsx2 : sec_x1_next.val[2]'(by simp) = trEbyKDot ek7_pa := by simp [sec_x1_next, sec_x1_3]
      have hsx3 : sec_x1_next.val[3]'(by simp) = ek7_x1 := by simp [sec_x1_next]
      have h2n : 2 * iter1.start.val = 2 * start.val + 1 + 1 := by omega
      obtain ⟨sec_x1_out, sum1_out, sum3_out, hrec_x1, ho0, ho2, ho1p, ho1x, ho3p, ho3x⟩ :=
        ih iter1.start sec_pa_next sec_x1_next right1_pa
          (sum1 + absE b_x1 * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 ((c_x1.line.val[start.val]'hline_x1_len).val[0]'(by simp))))
          (sum3 + absE d_x1_w * algebraMap QM31Exact AspisWideTower.WideExact (absQM31 ((c_x1.line.val[start.val]'hline_x1_len).val[3]'(by simp))))
          (by omega) (by omega)
          (by rw [hsx0, hsp0]) (by rw [hsx2, hsp2])
          (by rw [hsp1, h2n, ← hsum1_eq]; exact h1p_next)
          (by rw [hsx1, hit1_s]; exact h1x_next)
          (by rw [hsp3, h2n, ← hsum3_eq]; exact h3p_next)
          (by rw [hsx3, hit1_s]; exact h3x_next)
          sec_pa_out right_pa_out hloop_rest
      refine ⟨sec_x1_out, sum1_out, sum3_out, ?_, ho0, ho2, ho1p, ho1x, ho3p, ho3x⟩
      unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold_loop at hrec_x1 ⊢
      rw [hQ_x1, loop_step_s]; dsimp only
      rw [hbody_x1]; simp! only [bind_ok]
      rw [hit1_x1]; exact hrec_x1

theorem pa_second_fold_finish_eq_x1
    (openings : Slice U8) (queries : Array U32 22#usize)
    (hlen : 18304 ≤ openings.val.length)
    (hsec : ∀ j : Fin 22, ∀ k : Fin 4, ∃ f : AspisWideTower.WideExact,
      AspisR1.FoldedLeafCodec.decodeWide
        (codecModelBytes (finalMessageCell (finalSecondLeaf (AspisRefine.Parser.byteSlice openings (j.val * 832) 832)) k.val)) = some f)
    (geometry : ProverAspis.verifier.QueryGeometry)
    (hgeom : CanonQueryGeometryFull geometry)
    (c_pa : ProverAspis.verifier.candidate.one_tx.Coefficients)
    (c_x1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Coefficients)
    (hrel : CoeffsRel geometry c_pa c_x1)
    (ek0 : ProverAspis.fast_pairing.EbyKDot)
    (hek0 : ProverAspis.fast_pairing.EbyKDot.new = ok ek0)
    (sec_pa : Array ProverAspis.fast_pairing.EbyKDot 4#usize)
    (right_pa : ProverAspis.fast_pairing.EbyKDot)
    (hpa : ProverAspis.verifier.candidate.one_tx.second_fold openings queries c_pa geometry
      (Array.make 4#usize [ek0, ek0, ek0, ek0]) ek0 = ok (.Ok (), sec_pa, right_pa)) :
    ∃ sec_x1 : Array AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot 4#usize,
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold openings queries c_x1
        (trQueryGeometry geometry)
        (Array.make 4#usize [trEbyKDot ek0, trEbyKDot ek0, trEbyKDot ek0, trEbyKDot ek0])
        (trEbyKDot ek0) = ok (.Ok (), sec_x1, trEbyKDot right_pa) ∧
      ∀ a_pa, ProverAspis.verifier.candidate.one_tx.finish_e4 sec_pa = ok a_pa →
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.finish_e4 sec_x1 = ok (mapArray trWideExact a_pa) ∧
        HasCanon.canon a_pa := by
  obtain ⟨ek0', hek0', _, hinv0⟩ := edotInv_zero
  have hekeq : ek0 = ek0' := ok_inj_l (hek0.symm.trans hek0')
  subst hekeq
  unfold ProverAspis.verifier.candidate.one_tx.second_fold at hpa
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold
  obtain ⟨sec_x1, sum1, sum3, hsec_x1, ho0, ho2, ho1p, ho1x, ho3p, ho3x⟩ :=
    pa_second_fold_loop_eq_x1 openings queries hlen hsec geometry hgeom c_pa c_x1 hrel
      22 0#usize (Array.make 4#usize [ek0, ek0, ek0, ek0])
      (Array.make 4#usize [trEbyKDot ek0, trEbyKDot ek0, trEbyKDot ek0, trEbyKDot ek0])
      ek0 0 0 rfl (Nat.zero_le _) rfl rfl
      (by simpa [Array.make] using hinv0) (by simpa [Array.make] using hinv0)
      (by simpa [Array.make] using hinv0) (by simpa [Array.make] using hinv0)
      sec_pa right_pa hpa
  refine ⟨sec_x1, hsec_x1, ?_⟩
  intro a_pa hfin_pa
  unfold ProverAspis.verifier.candidate.one_tx.finish_e4 at hfin_pa
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.finish_e4
  have hi0_p : Array.index_usize sec_pa 0#usize = ok (sec_pa.val[0]'(by simp)) := by simp [Array.index_usize]
  have hi1_p : Array.index_usize sec_pa 1#usize = ok (sec_pa.val[1]'(by simp)) := by simp [Array.index_usize]
  have hi2_p : Array.index_usize sec_pa 2#usize = ok (sec_pa.val[2]'(by simp)) := by simp [Array.index_usize]
  have hi3_p : Array.index_usize sec_pa 3#usize = ok (sec_pa.val[3]'(by simp)) := by simp [Array.index_usize]
  have hi0_x : Array.index_usize sec_x1 0#usize = ok (sec_x1.val[0]'(by simp)) := by simp [Array.index_usize]
  have hi1_x : Array.index_usize sec_x1 1#usize = ok (sec_x1.val[1]'(by simp)) := by simp [Array.index_usize]
  have hi2_x : Array.index_usize sec_x1 2#usize = ok (sec_x1.val[2]'(by simp)) := by simp [Array.index_usize]
  have hi3_x : Array.index_usize sec_x1 3#usize = ok (sec_x1.val[3]'(by simp)) := by simp [Array.index_usize]
  rw [hi0_p, bind_ok] at hfin_pa
  obtain ⟨we0, hwe0, hfin_pa⟩ := res_bind_eq_ok hfin_pa
  rw [hi1_p, bind_ok] at hfin_pa
  obtain ⟨we1, hwe1, hfin_pa⟩ := res_bind_eq_ok hfin_pa
  rw [hi2_p, bind_ok] at hfin_pa
  obtain ⟨we2, hwe2, hfin_pa⟩ := res_bind_eq_ok hfin_pa
  rw [hi3_p, bind_ok] at hfin_pa
  obtain ⟨we3, hwe3, hfin_pa⟩ := res_bind_eq_ok hfin_pa
  cases ok_inj_l hfin_pa
  obtain ⟨hx0, cw0⟩ := pa_eby_value_lift _ we0 hwe0
  change AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.value (trEbyKDot (sec_pa.val[0]'(by simp))) = ok (trWideExact we0) at hx0
  obtain ⟨hx1, cw1⟩ := edotInv_value_eq ho1p ho1x hwe1
  obtain ⟨hx2, cw2⟩ := pa_eby_value_lift _ we2 hwe2
  change AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.value (trEbyKDot (sec_pa.val[2]'(by simp))) = ok (trWideExact we2) at hx2
  obtain ⟨hx3, cw3⟩ := edotInv_value_eq ho3p ho3x hwe3
  rw [hi0_x, bind_ok, ho0, hx0, bind_ok, hi1_x, bind_ok, hx1, bind_ok,
      hi2_x, bind_ok, ho2, hx2, bind_ok, hi3_x, bind_ok, hx3, bind_ok]
  refine ⟨?_, ?_⟩
  · rfl
  · intro x hx
    change x ∈ [we0, we1, we2, we3] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption

/-! ## Section 4: `FirstBaseScan` & Second-Fold Canonical Decode Extraction from `canonical_scan` -/

theorem firstBaseScan_of_canonical_scan
    (proof : Slice U8) (hlen_proof : proof.val.length = 55815)
    (hscan : AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan proof = ok (.Ok ())) :
    let openings := AspisRefine.Parser.byteSlice proof 10055 18304
    (∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j
      (first_base_window_bound openings (by
        simp [openings, AspisRefine.Parser.byteSlice, Slice.from_val, hlen_proof]) j))) ∧
    (∀ j : Fin 22, ∀ k : Fin 4, ∃ f : AspisWideTower.WideExact,
      AspisR1.FoldedLeafCodec.decodeWide
        (codecModelBytes (finalMessageCell (finalSecondLeaf (AspisRefine.Parser.byteSlice openings (j.val * 832) 832)) k.val)) = some f) := by
  intro openings
  have hsc := (AspisRefine.Parser.canonical_scan_iff
    AspisRefine.Parser.codecFact_M31_accepts
    AspisRefine.Parser.codecFact_QM31_accepts_prefix
    AspisRefine.Parser.codecFact_WideExact_accepts_exact
    proof hlen_proof).mp hscan
  have hlen_op : 18304 ≤ openings.val.length := by
    simp [openings, AspisRefine.Parser.byteSlice, Slice.from_val, hlen_proof]
  constructor
  · intro j
    have hopen : AspisR1.OraclePortCompactDraft.openingCanonical
        (AspisR1.OraclePortCompactDraft.slice (AspisRefine.Parser.modelBytes proof) (10055 + j.val * 832) 832) :=
      hsc.2.2.2 j.val (List.mem_range.mpr j.isLt)
    have h608 : AspisR1.OraclePortCompactDraft.canonical
        (codecModelBytes (Array.to_slice (firstQuery608 openings j
          (first_extension_window_bound openings (Nat.le_trans (by decide) hlen_op) j)))) := by
      have hrec_eq : codecModelBytes (Array.to_slice (firstQuery608 openings j
          (first_extension_window_bound openings (Nat.le_trans (by decide) hlen_op) j))) =
          AspisR1.OraclePortCompactDraft.slice
            (AspisR1.OraclePortCompactDraft.slice (AspisRefine.Parser.modelBytes proof) (10055 + j.val * 832) 832) 0 608 := by
        have hj := j.isLt
        simp only [codecModelBytes, Array.to_slice, Array.from_val, firstQuery608, openings,
          AspisRefine.Parser.byteSlice, Slice.from_val, AspisRefine.Parser.modelBytes,
          AspisR1.OraclePortCompactDraft.slice, List.drop_zero, List.map_take, List.map_drop,
          List.drop_take, List.take_take]
        rw [List.drop_drop]
        have heq1 : 10055 + j.val * 832 = j.val * 832 + 10055 := Nat.add_comm _ _
        rw [heq1]
        have hmin1 : min 608 (18304 - j.val * 832) = 608 := Nat.min_eq_left (by omega)
        have hmin2 : min 608 832 = 608 := by decide
        rw [hmin1, hmin2]
        rfl
      rw [hrec_eq]
      exact hopen.1
    exact (AspisRefine.Join.first_native_initial_cells openings hlen_op j h608).1
  · intro j k
    have hopen : AspisR1.OraclePortCompactDraft.openingCanonical
        (AspisR1.OraclePortCompactDraft.slice (AspisRefine.Parser.modelBytes proof) (10055 + j.val * 832) 832) :=
      hsc.2.2.2 j.val (List.mem_range.mpr j.isLt)
    have hcell_len : (finalMessageCell (finalSecondLeaf (AspisRefine.Parser.byteSlice openings (j.val * 832) 832)) k.val).val.length = 32 := by
      have hj := j.isLt; have hk := k.isLt
      simp only [finalMessageCell, finalSecondLeaf, AspisRefine.Parser.byteSlice, Slice.from_val,
        List.slice_length, List.length_take, List.length_drop, hlen_proof, openings]
      omega
    rw [AspisRefine.Parser.codec_wide_canonical _ hcell_len]
    have hrec_len : (AspisR1.OraclePortCompactDraft.slice (AspisRefine.Parser.modelBytes proof) (10055 + j.val * 832) 832).length = 832 := by
      have hj := j.isLt
      simp [AspisR1.OraclePortCompactDraft.slice, AspisRefine.Parser.modelBytes, hlen_proof]; omega
    have h128 := hopen.2
    have hcell_eq : AspisRefine.Parser.modelBytes
        (finalMessageCell (finalSecondLeaf (AspisRefine.Parser.byteSlice openings (j.val * 832) 832)) k.val) =
        AspisR1.OraclePortCompactDraft.slice
          (AspisR1.OraclePortCompactDraft.slice
            (AspisR1.OraclePortCompactDraft.slice (AspisRefine.Parser.modelBytes proof) (10055 + j.val * 832) 832) 672 128)
          (32 * k.val) 32 := by
      have hj := j.isLt; have hk := k.isLt
      simp only [AspisRefine.Parser.modelBytes, finalMessageCell, finalSecondLeaf,
        AspisRefine.Parser.byteSlice, Slice.from_val, AspisR1.OraclePortCompactDraft.slice,
        List.slice, List.map_take, List.map_drop, List.drop_take, List.take_take, openings,
        Nat.add_sub_cancel_left]
      simp only [List.drop_drop]
      have h2 : min 32 (min (800 - 672) (min 832 (18304 - j.val * 832) - 672) - 32 * k.val) = 32 := by omega
      have h3 : min 32 (min 128 (832 - 672) - 32 * k.val) = 32 := by omega
      rw [h2, h3]
    rw [hcell_eq]
    have hchunk := (AspisRefine.Parser.canonical_chunks _ 8 4 (by decide) (by
      have hj := j.isLt
      simp [AspisR1.OraclePortCompactDraft.slice, AspisRefine.Parser.modelBytes, hlen_proof]; omega)).mp h128
    simpa only [show 4 * 8 = 32 by decide] using hchunk k.val k.isLt

/-! ## Section 5: Complete Stage 5 Bridge (`pa_fold_sums_ok_implies_x1`, Discharges `hFoldSums`) -/

theorem pa_fold_sums_ok_implies_x1
    (hResPA : PATryReserveExactContents)
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallX1 : SmallTryReserveOkX1)
    (openings : Slice U8) (queries : Array U32 22#usize)
    (rho : ProverAspis.aspis_core.field.QM31) (hrho : PVQM31.CanonQM31 rho)
    (alpha : Array ProverAspis.aspis_core.field.wide_exact.WideExact 2#usize) (halpha : HasCanon.canon alpha)
    (g : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize) (hg : HasCanon.canon g)
    (geometry : ProverAspis.verifier.QueryGeometry) (hgeom : CanonQueryGeometryFull geometry)
    (hlen : 18304 ≤ openings.val.length)
    (scan : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j (first_base_window_bound openings (Nat.le_trans (by decide) hlen) j)))
    (hsec : ∀ j : Fin 22, ∀ k : Fin 4, ∃ f : AspisWideTower.WideExact,
      AspisR1.FoldedLeafCodec.decodeWide
        (codecModelBytes (finalMessageCell (finalSecondLeaf (AspisRefine.Parser.byteSlice openings (j.val * 832) 832)) k.val)) = some f)
    (val2 : ProverAspis.verifier.candidate.one_tx.FoldSums)
    (hpa : ProverAspis.verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry
      ProverAspis.verifier.candidate.one_tx.Hook.NONE = ok (.Ok val2)) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.fold_sums openings queries
      (trQM31 rho) (mapArray trWideExact alpha) (mapArray trWideExact g)
      (trQueryGeometry geometry) AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE =
      ok (.Ok (trFoldSums val2)) ∧
    CanonWide val2.rhs2 := by
  unfold ProverAspis.verifier.candidate.one_tx.fold_sums at hpa
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.fold_sums
  rw [← eq_compact_OPENING, ← eq_compact_QUERIES]
  obtain ⟨i1, hi1, hpa⟩ := res_bind_eq_ok hpa
  rw [hi1, bind_ok]
  simp only [Aeneas.Std.lift, bind_ok] at hpa ⊢
  split at hpa
  · cases ok_inj_l hpa
  rename_i hlen_eq
  simp only [hlen_eq, Bool.false_eq_true, ↓reduceIte]
  -- 1. coefficients
  obtain ⟨r_c, hcoeffs_pa, hpa⟩ := res_bind_eq_ok hpa
  cases r_c with
  | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hpa
  | Ok c_pa =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        ProverAspis.verifier.candidate.one_tx.Hook.note,
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note] at hpa ⊢
      obtain ⟨c_x1, hcoeffs_x1, hrel⟩ :=
        pa_coefficients_ok_implies_x1 hResPA hResX1 hSmallX1 rho hrho geometry hgeom c_pa hcoeffs_pa
      rw [hcoeffs_x1, bind_ok]
      simp only [bind_ok]
      -- 2. EbyKDot.new
      obtain ⟨ek0, hek0, hpa⟩ := res_bind_eq_ok hpa
      have ⟨hek0_x1, _⟩ := pa_eby_new_lift ek0 hek0
      have hek0_x1' : AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.new = ok (trEbyKDot ek0) := hek0_x1
      rw [hek0_x1', bind_ok]
      -- 3. fold_sums_loop ↔ base_lanes_tight
      obtain ⟨⟨c_pa', h1_pa⟩, hloop_pa, hpa_post⟩ := res_bind_eq_ok hpa
      obtain ⟨hcpa_eq, hh1_canon, out_x1, htight_x1, hout_deref⟩ :=
        pa_fold_sums_loop_eq_x1_base_lanes_tight hResX1 hSmallX1 openings geometry c_pa c_x1 hrel
          (Nat.le_trans (by decide) hlen) scan
          (Array.repeat 26#usize (Array.repeat 4#usize ProverAspis.aspis_core.field.QM31.ZERO))
          c_pa' h1_pa hloop_pa
      rw [hcpa_eq] at hpa_post
      rw [htight_x1, bind_ok]
      simp only [bind_ok]
      -- 4. first_fold_base
      obtain ⟨⟨r1, first_pa⟩, hfb_pa, hpa⟩ := res_bind_eq_ok hpa_post
      cases r1 with
      | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hpa
      | Ok _ =>
          have hh1_slice_canon : HasCanon.canon (Array.to_slice h1_pa) := by
            intro x hx; exact hh1_canon x (by simpa [Array.to_slice, Slice.from_val] using hx)
          obtain ⟨hfb_x1, _⟩ := pa_first_fold_base_lift (Array.make 4#usize [ek0, ek0, ek0, ek0]) g (Array.to_slice h1_pa) hg hh1_slice_canon (.Ok (), first_pa) hfb_pa
          have hfb_x1' : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_base
              (HasTr.tr (Array.make 4#usize [ek0, ek0, ek0, ek0])) (mapArray trWideExact g) (HasTr.tr (Array.to_slice h1_pa)) =
              ok (.Ok (), mapArray trEbyKDot first_pa) := hfb_x1
          rw [hout_deref]
          have hmk4_ek : ∀ (hpf : [trEbyKDot ek0, trEbyKDot ek0, trEbyKDot ek0, trEbyKDot ek0].length = (4#usize).val),
              Array.make 4#usize [trEbyKDot ek0, trEbyKDot ek0, trEbyKDot ek0, trEbyKDot ek0] hpf =
              HasTr.tr (Array.make 4#usize [ek0, ek0, ek0, ek0]) := by
            intro _; apply array_ext_s; simp [HasTr.tr, mapArray_val, Array.make]
          rw [hmk4_ek, hfb_x1', bind_ok]
          simp! only [bind_ok] at hpa ⊢
          -- 5. extension_lane 0, 1, 2
          have hcirc_canon : HasCanon.canon (alloc.vec.Vec.deref c_pa.circle) := by
            intro row hrow
            have hd_pa : (alloc.vec.Vec.deref c_pa.circle).val = c_pa.circle.val := by
              unfold alloc.vec.Vec.deref; exact Slice.from_val _ _
            rw [hd_pa] at hrow
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hrow
            have hidx22 : idx < 22 := by have := hrel.1; omega
            have hrel_idx := hrel.2.2.2.2.2.2 ⟨idx, hidx22⟩ (by have := hrel.1; omega)
              (by have := hrel.2.1; omega) (by have := hrel.2.2.1; omega) (by have := hrel.2.2.2.2.2.1; omega)
            intro q hq
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
            have hk4 : k < 4 := by simpa using hk
            exact hrel_idx.1 ⟨k, hk4⟩
          have hderef_tr : alloc.vec.Vec.deref c_x1.circle = HasTr.tr (alloc.vec.Vec.deref c_pa.circle) := by
            apply slice_ext_s
            have hd_x1 : (alloc.vec.Vec.deref c_x1.circle).val = c_x1.circle.val := by
              unfold alloc.vec.Vec.deref; exact Slice.from_val _ _
            have hd_pa : (alloc.vec.Vec.deref c_pa.circle).val = c_pa.circle.val := by
              unfold alloc.vec.Vec.deref; exact Slice.from_val _ _
            rw [hd_x1]; change c_x1.circle.val = (mapSlice (mapArray trQM31) (alloc.vec.Vec.deref c_pa.circle)).val
            rw [mapSlice_val, hd_pa]; exact hrel.2.2.2.1
          obtain ⟨r2, hext0_pa, hpa⟩ := res_bind_eq_ok hpa
          cases r2 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at hpa
          | Ok val1 =>
            obtain ⟨hext0_x1, hval1_c⟩ := pa_extension_lane_lift openings (alloc.vec.Vec.deref c_pa.circle) 0#usize hcirc_canon (.Ok val1) hext0_pa
            have hext0_x1' : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane openings
                (HasTr.tr (alloc.vec.Vec.deref c_pa.circle)) 0#usize = ok (.Ok (HasTr.tr val1)) := hext0_x1
            rw [hderef_tr, hext0_x1', bind_ok]
            simp! only [bind_ok] at hpa ⊢
            obtain ⟨r3, hext1_pa, hpa⟩ := res_bind_eq_ok hpa
            cases r3 with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at hpa
            | Ok val2_e =>
              obtain ⟨hext1_x1, hval2_c⟩ := pa_extension_lane_lift openings (alloc.vec.Vec.deref c_pa.circle) 1#usize hcirc_canon (.Ok val2_e) hext1_pa
              have hext1_x1' : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane openings
                  (HasTr.tr (alloc.vec.Vec.deref c_pa.circle)) 1#usize = ok (.Ok (HasTr.tr val2_e)) := hext1_x1
              rw [hext1_x1', bind_ok]
              simp! only [bind_ok] at hpa ⊢
              obtain ⟨r4, hext2_pa, hpa⟩ := res_bind_eq_ok hpa
              cases r4 with
              | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at hpa
              | Ok val3_e =>
                obtain ⟨hext2_x1, hval3_c⟩ := pa_extension_lane_lift openings (alloc.vec.Vec.deref c_pa.circle) 2#usize hcirc_canon (.Ok val3_e) hext2_pa
                have hext2_x1' : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane openings
                    (HasTr.tr (alloc.vec.Vec.deref c_pa.circle)) 2#usize = ok (.Ok (HasTr.tr val3_e)) := hext2_x1
                rw [hext2_x1', bind_ok]
                simp! only [bind_ok] at hpa ⊢
                -- 6. first_fold_extension
                obtain ⟨⟨r5, first1_pa⟩, hfe_pa, hpa⟩ := res_bind_eq_ok hpa
                cases r5 with
                | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at hpa
                | Ok _ =>
                  have hmk3_eq : ∀ (hpf : [HasTr.tr val1, HasTr.tr val2_e, HasTr.tr val3_e].length = (3#usize).val),
                      Array.make 3#usize [HasTr.tr val1, HasTr.tr val2_e, HasTr.tr val3_e] hpf =
                      HasTr.tr (Array.make 3#usize [val1, val2_e, val3_e]) := by
                    intro _; apply array_ext_s; simp [HasTr.tr, mapArray_val, Array.make]
                  have hmk3_c : HasCanon.canon (Array.make 3#usize [val1, val2_e, val3_e]) := by
                    intro x hx; change x ∈ [val1, val2_e, val3_e] at hx
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl <;> assumption
                  obtain ⟨hfe_x1, _⟩ := pa_first_fold_extension_lift first_pa g (Array.make 3#usize [val1, val2_e, val3_e]) hg hmk3_c (.Ok (), first1_pa) hfe_pa
                  have hfe_x1' : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_extension
                      (mapArray trEbyKDot first_pa) (mapArray trWideExact g) (HasTr.tr (Array.make 3#usize [val1, val2_e, val3_e])) =
                      ok (.Ok (), mapArray trEbyKDot first1_pa) := hfe_x1
                  rw [hmk3_eq, hfe_x1', bind_ok]
                  simp! only [bind_ok] at hpa ⊢
                  -- 7. alpha[0], finish_e4 first1, cubic -> lhs1
                  obtain ⟨we_a0, hwe_a0, hpa⟩ := res_bind_eq_ok hpa
                  obtain ⟨hwe_a0_x1, hwe_a0_c⟩ := LiftOk.array_index_usize alpha 0#usize halpha we_a0 hwe_a0
                  have hwe_a0_x1' : Array.index_usize (mapArray trWideExact alpha) 0#usize = ok (trWideExact we_a0) := hwe_a0_x1
                  rw [hwe_a0_x1', bind_ok]
                  obtain ⟨a1_pa, ha1_pa, hpa⟩ := res_bind_eq_ok hpa
                  obtain ⟨ha1_x1, ha1_c⟩ := pa_finish_e4_lift first1_pa a1_pa ha1_pa
                  have ha1_x1' : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.finish_e4 (mapArray trEbyKDot first1_pa) =
                      ok (mapArray trWideExact a1_pa) := ha1_x1
                  rw [ha1_x1', bind_ok]
                  obtain ⟨lhs1_pa, hlhs1_pa, hpa⟩ := res_bind_eq_ok hpa
                  obtain ⟨hlhs1_x1, _⟩ := pa_cubic_lift we_a0 a1_pa hwe_a0_c ha1_c lhs1_pa hlhs1_pa
                  have hlhs1_x1' : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.cubic (trWideExact we_a0) (mapArray trWideExact a1_pa) =
                      ok (trWideExact lhs1_pa) := hlhs1_x1
                  rw [hlhs1_x1', bind_ok]
                  -- 8. second_fold + finish_e4 second + cubic -> rhs2 (+ CanonWide rhs2!)
                  obtain ⟨⟨r6, sec_pa, right_pa⟩, hsf_pa, hpa⟩ := res_bind_eq_ok hpa
                  cases r6 with
                  | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at hpa
                  | Ok _ =>
                    obtain ⟨sec_x1, hsf_x1, hfin_sf⟩ :=
                      pa_second_fold_finish_eq_x1 openings queries hlen hsec geometry hgeom c_pa c_x1 hrel ek0 hek0 sec_pa right_pa hsf_pa
                    rw [← hmk4_ek rfl, hsf_x1, bind_ok]
                    simp! only [bind_ok] at hpa ⊢
                    obtain ⟨we_a1, hwe_a1, hpa⟩ := res_bind_eq_ok hpa
                    obtain ⟨hwe_a1_x1, hwe_a1_c⟩ := LiftOk.array_index_usize alpha 1#usize halpha we_a1 hwe_a1
                    have hwe_a1_x1' : Array.index_usize (mapArray trWideExact alpha) 1#usize = ok (trWideExact we_a1) := hwe_a1_x1
                    rw [hwe_a1_x1', bind_ok]
                    obtain ⟨a2_pa, ha2_pa, hpa⟩ := res_bind_eq_ok hpa
                    obtain ⟨ha2_x1, ha2_c⟩ := hfin_sf a2_pa ha2_pa
                    rw [ha2_x1, bind_ok]
                    obtain ⟨rhs2_pa, hrhs2_pa, hpa⟩ := res_bind_eq_ok hpa
                    obtain ⟨hrhs2_x1, hrhs2_c⟩ := pa_cubic_lift we_a1 a2_pa hwe_a1_c ha2_c rhs2_pa hrhs2_pa
                    have hrhs2_x1' : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.cubic (trWideExact we_a1) (mapArray trWideExact a2_pa) =
                        ok (trWideExact rhs2_pa) := hrhs2_x1
                    rw [hrhs2_x1', bind_ok]
                    -- 9. EbyKDot.finish right -> rhs1
                    obtain ⟨rhs1_pa, hrhs1_pa, hpa⟩ := res_bind_eq_ok hpa
                    have hrhs1_x1 : AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot.finish (trEbyKDot right_pa) =
                        ok (trWideExact rhs1_pa) := (pa_eby_finish_lift right_pa rhs1_pa hrhs1_pa).1
                    rw [hrhs1_x1, bind_ok]
                    have hval2_eq : ({ lhs1 := lhs1_pa, rhs1 := rhs1_pa, rhs2 := rhs2_pa } : ProverAspis.verifier.candidate.one_tx.FoldSums) = val2 := by
                      have := ok_inj_l hpa; injection this
                    subst hval2_eq
                    exact ⟨rfl, hrhs2_c⟩

#print axioms pa_second_fold_finish_eq_x1
#print axioms firstBaseScan_of_canonical_scan
#print axioms pa_fold_sums_ok_implies_x1

end CpLink.VerifyBridge
