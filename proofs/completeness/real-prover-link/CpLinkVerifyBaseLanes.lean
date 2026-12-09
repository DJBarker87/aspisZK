import PlatformWord
import CpLinkVerifyCoeffs
import AspisFirstBaseTight
import AspisFirstBaseSum

/-! # Cross-Emission Verifier Bridge: Stage 5 (`fold_sums`) Part 2 — `base_lane` ↔ `base_lanes_tight` & `extension_lane`

Proves:
1. `x1_base_lanes_tight_exists`: existence + exact `firstBaseTerm` sum semantics of
   `AspisX1...base_lanes_tight openings circle_x1` (reusing `AspisFirstBaseTight`,
   `AspisFirstBaseAccumulate`, `AspisFirstBaseOutput`, `AspisFirstBaseStorage`).
2. `pa_base_lane_refines`: exact `firstBaseTerm` sum + `CanonQM31` semantics of
   `ProverAspis...base_lane openings circle_pa lane` for each `lane < 26`
   (including the 4-step periodic `IterMut` fold and final `M31.reduce_u64`).
3. `pa_fold_sums_loop_eq_x1_base_lanes_tight`: full equivalence between PA's 26-lane
   `fold_sums_loop` (`base_lane`) and X1's `base_lanes_tight` via `CanonQM31` injectivity.
4. `pa_extension_lane_lift`: 0-diff `LiftOk` for `extension_lane`.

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

private theorem loop_step_b {α β : Type} (f : α → Result (ControlFlow α β)) (a : α) :
    loop f a =
      Aeneas.Std.bind (f a) (fun cf => match cf with
        | .cont a' => loop f a'
        | .done r => ok r) := by
  rw [loop]
  cases f a with
  | ret cf => simp only [bind_ok]; cases cf <;> rfl
  | vis _ _ => rfl
  | div => rfl

private theorem array_ext {α : Type} {N : Usize} {a b : Array α N} (h : a.val = b.val) : a = b :=
  array_eq_of_val_eq_l h

private theorem slice_ext {α : Type} {a b : Slice α} (h : a.val = b.val) : a = b :=
  Slice.ext a b h

private theorem array_update_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (x : α) (hi : i.val < N.val) :
    Array.update a i x = ok (a.set i x) := by
  unfold Array.update; simp [hi]; apply array_ext; simp

private theorem array_index_mut_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_mut_usize a i = ok (a.val[i.val]'(by have := a.property; omega), a.set i) := by
  unfold Array.index_mut_usize
  simp [Array.index_usize, hi]

private theorem usize_add_small (a b : Usize) (h : a.val + b.val < 4294967296) :
    a + b = ok (UScalar.ofNatCore (a.val + b.val) (by
      have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega)) := by
  have hle : a.val + b.val ≤ UScalar.max UScalarTy.Usize := by
    have := PlatformWord.uscalar_usize_max_ge; omega
  obtain ⟨c, hc, hcv⟩ := wp_to_ok_l (UScalar.add_spec (x := a) (y := b) hle)
  rw [hc]; congr 1; apply UScalar.eq_of_val_eq; simpa [UScalar.ofNatCore_val_eq] using hcv

private theorem pa_compact_OPENING_eq : ProverAspis.compact.OPENING = ok 832#usize := by
  unfold ProverAspis.compact.OPENING
  have h1 : (480#usize : Usize) + 128#usize = ok 608#usize := by
    rw [usize_add_small 480#usize 128#usize (by decide)]; congr 1
  have h2 : (608#usize : Usize) + 32#usize = ok 640#usize := by
    rw [usize_add_small 608#usize 32#usize (by decide)]; congr 1
  have h3 : (640#usize : Usize) + 32#usize = ok 672#usize := by
    rw [usize_add_small 640#usize 32#usize (by decide)]; congr 1
  have h4 : (672#usize : Usize) + 128#usize = ok 800#usize := by
    rw [usize_add_small 672#usize 128#usize (by decide)]; congr 1
  have h5 : (800#usize : Usize) + 32#usize = ok 832#usize := by
    rw [usize_add_small 800#usize 32#usize (by decide)]; congr 1
  rw [h1, bind_ok, h2, bind_ok, h3, bind_ok, h4, bind_ok, h5]

private theorem liftOk_of_mapRes {α β : Type} {tr : α → β} {m1 : Result α} {m2 : Result β}
    (h : m2 = mapRes tr m1) : LiftOkWith tr (fun _ => True) m1 m2 := by
  intro a ha; rw [h, ha, mapRes_ok]; exact ⟨rfl, trivial⟩

/-! ## Section 1: `CanonQM31` Injectivity & `M31.reduce_u64` / `P64` Equality -/

theorem canonM31_eq_of_absM31_eq {a b : U32}
    (ha : AspisRefine.CanonM31 a) (hb : AspisRefine.CanonM31 b)
    (heq : AspisRefine.absM31 a = AspisRefine.absM31 b) : a = b := by
  have hcast : (a.val : ZMod P) = (b.val : ZMod P) := heq
  have hmod : a.val % P = b.val % P :=
    (ZMod.natCast_eq_natCast_iff' a.val b.val P).mp hcast
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact UScalar.eq_of_val_eq hmod

theorem canonQM31_eq_of_absQM31_eq {x y : AspisX1.aspis_core.field.QM31}
    (hx : AspisRefine.CanonQM31 x) (hy : AspisRefine.CanonQM31 y)
    (heq : AspisRefine.absQM31 x = AspisRefine.absQM31 y) : x = y := by
  have h0a : AspisRefine.absM31 x.c0.a = AspisRefine.absM31 y.c0.a := by
    have := congrArg (fun q : QM31Exact => q.re.re) heq; exact this
  have h0b : AspisRefine.absM31 x.c0.b = AspisRefine.absM31 y.c0.b := by
    have := congrArg (fun q : QM31Exact => q.re.im) heq; exact this
  have h1a : AspisRefine.absM31 x.c1.a = AspisRefine.absM31 y.c1.a := by
    have := congrArg (fun q : QM31Exact => q.im.re) heq; exact this
  have h1b : AspisRefine.absM31 x.c1.b = AspisRefine.absM31 y.c1.b := by
    have := congrArg (fun q : QM31Exact => q.im.im) heq; exact this
  have e0a := canonM31_eq_of_absM31_eq hx.1.1 hy.1.1 h0a
  have e0b := canonM31_eq_of_absM31_eq hx.1.2 hy.1.2 h0b
  have e1a := canonM31_eq_of_absM31_eq hx.2.1 hy.2.1 h1a
  have e1b := canonM31_eq_of_absM31_eq hx.2.2 hy.2.2 h1b
  rcases x with ⟨⟨xa, xb⟩, ⟨xc, xd⟩⟩
  rcases y with ⟨⟨ya, yb⟩, ⟨yc, yd⟩⟩
  dsimp only at e0a e0b e1a e1b
  subst e0a; subst e0b; subst e1a; subst e1b; rfl

theorem pa_P64_eq_x1 :
    ProverAspis.verifier.candidate.one_tx.P64 =
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.P64 := by
  unfold ProverAspis.verifier.candidate.one_tx.P64
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.P64; rfl

theorem pa_reduce_u64_eq_x1 (x : U64) :
    ProverAspis.aspis_core.field.M31.reduce_u64 x =
      AspisX1.aspis_core.field.M31.reduce_u64 x := by
  unfold ProverAspis.aspis_core.field.M31.reduce_u64
    AspisX1.aspis_core.field.M31.reduce_u64
    ProverAspis.aspis_core.field.reduce_u64
    AspisX1.aspis_core.field.reduce_u64
  rw [pa_P_eq_x1]

/-! ## Section 2: Existence + Semantics of X1 `base_lanes_tight` -/

theorem x1_base_lanes_tight_exists
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallX1 : SmallTryReserveOkX1)
    (openings : Slice U8) (circle : Slice (Array AspisX1.aspis_core.field.QM31 4#usize))
    (hlen : 17952 ≤ openings.val.length) (hcircle : 22 ≤ circle.val.length)
    (scan : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j (first_base_window_bound openings hlen j)))
    (cc : ∀ j : Fin 22, ∀ k : Fin 4,
      AspisRefine.CanonQM31 ((circle.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle)).val[k.val]'(by simp))) :
    ∃ out : alloc.vec.Vec (Array AspisX1.aspis_core.field.QM31 4#usize),
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight openings circle = ok (.Ok out) ∧
      out.val.length = 26 ∧
      ∀ a : Fin 26, ∀ b : Fin 4,
        AspisRefine.CanonQM31 (firstBaseOutputAt out a b) ∧
        AspisRefine.absQM31 (firstBaseOutputAt out a b) =
          (⟨⟨∑ j ∈ Finset.range 22, firstBaseTerm openings circle hlen hcircle j a b 0,
             ∑ j ∈ Finset.range 22, firstBaseTerm openings circle hlen hcircle j a b 1⟩,
           ⟨∑ j ∈ Finset.range 22, firstBaseTerm openings circle hlen hcircle j a b 2,
             ∑ j ∈ Finset.range 22, firstBaseTerm openings circle hlen hcircle j a b 3⟩⟩ : QM31Exact) := by
  have hmul : Usize.wrapping_mul 26#usize 16#usize = 416#usize := by
    apply UScalar.val_eq_imp
    rw [geometry_small_mul]
    · simp only [UScalar.ofNatCore_val_eq]
    · simpa only [UScalar.ofNatCore_val_eq] using (by decide : 26 * 16 < 4294967296)
  have hcl_u64 : core.marker.CopyU64.cloneInst.clone 0#u64 = ok 0#u64 := rfl
  have hcl_arr4 : (Array.Insts.CoreMarkerCopy 4#usize
      AspisX1.aspis_core.field.QM31.Insts.CoreMarkerCopy).cloneInst.clone
      (Array.repeat 4#usize AspisX1.aspis_core.field.QM31.ZERO) =
      ok (Array.repeat 4#usize AspisX1.aspis_core.field.QM31.ZERO) := by
    obtain ⟨a', ha', heq⟩ := wp_to_ok_l
      (core.array.CloneArray.clone_spec AspisX1.aspis_core.field.QM31.Insts.CoreCloneClone
        (Array.repeat 4#usize AspisX1.aspis_core.field.QM31.ZERO) (fun _ _ => rfl))
    exact heq ▸ ha'
  obtain ⟨raw, hraw, hraw_val⟩ := x1_heap_filled_ok hResX1 hSmallX1 core.marker.CopyU64 416#usize 0#u64 (by decide) hcl_u64
  obtain ⟨out0, hout0, hout0_val⟩ := x1_heap_filled_ok hResX1 hSmallX1
    (Array.Insts.CoreMarkerCopy 4#usize AspisX1.aspis_core.field.QM31.Insts.CoreMarkerCopy)
    26#usize (Array.repeat 4#usize AspisX1.aspis_core.field.QM31.ZERO) (by decide) hcl_arr4
  have lr : raw.val.length = 416 := by rw [hraw_val]; simp
  let init : Array U64 416#usize := Array.from raw.val (by simpa using lr)
  have iz (a : Fin 26) (b c : Fin 4) : firstBaseAt init a b c = 0#u64 := by
    have hb := first_base_index_bound a b c
    have hlt : firstBaseIndex a b c < raw.val.length := by rw [lr]; exact hb
    have h := congrArg (fun xs : List U64 => xs[firstBaseIndex a b c]?) hraw_val
    simp only [List.getElem?_replicate, UScalar.ofNatCore_val_eq, if_pos hb] at h
    rw [List.getElem?_eq_getElem hlt] at h
    simpa only [firstBaseAt, init, Array.from_val] using Option.some.inj h
  obtain ⟨mid, hacc, _, _⟩ := first_base_accumulate_refines init openings circle hlen hcircle scan cc
    (fun a b c => by rw [iz a b c]; decide)
  have hst := first_base_storage raw lr
  obtain ⟨⟨s, back⟩, hs_eq, hst'⟩ := res_bind_eq_ok hst
  obtain ⟨⟨r2, back1⟩, hr2_eq, hst''⟩ := res_bind_eq_ok hst'
  have hpair := ok_inj_l hst''
  have hr2_ok : r2 = .Ok init := congrArg Prod.fst hpair
  have hback_eq : (fun r => back (back1 r)) =
      (fun r : core.result.Result (Array U64 416#usize) core.array.TryFromSliceError => ⟨firstBaseMutBack raw r⟩) :=
    congrArg Prod.snd hpair
  have hback_mid : back (back1 (.Ok mid)) = firstBaseVec mid := by
    have h1 := congrFun hback_eq (.Ok mid)
    exact h1.trans (first_base_storage_back raw lr mid)
  obtain ⟨result, hloop_res, _, _⟩ := first_base_output_refines mid (firstBaseVec mid) out0
    (by simp [firstBaseVec]) (by rw [hout0_val]; simp)
  have htight : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight openings circle =
      ok (.Ok result) := by
    unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight
    rw [hmul, bind_lift]
    simp! only [hraw, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    simp! only [hs_eq, bind_ok, hr2_eq]
    rw [hr2_ok]
    dsimp only
    rw [hacc, bind_ok]
    simp! only [hout0, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hback_mid, hloop_res, bind_ok]
  obtain ⟨hlen_out, hspec_out⟩ := first_base_tight_refines hResX1 openings circle result hlen hcircle scan cc htight
  exact ⟨result, htight, hlen_out, hspec_out⟩

/-! ## Section 3: PA `base_lane` Exact `firstBaseTerm` Semantics -/

/-- Inner `IterMut U64` loop folds each element from `it.i` to `it.slice.len` via `firstBaseFoldValue`. -/
private theorem pa_base_lane_fold_u64_loop :
    ∀ (rem : ℕ) (it : core.slice.iter.IterMut U64)
      (back : core.slice.iter.IterMut U64 → core.slice.iter.IterMut U64),
      it.i ≤ it.slice.val.length →
      it.slice.val.length - it.i = rem →
      ∃ it_end back_end,
        ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1_loop0 it back = ok (it_end, back_end) ∧
        (back_end it_end).slice.val =
          (back (core.slice.iter.IterMut.mk
            (Slice.from (List.ofFn (fun j : Fin it.slice.val.length =>
              if j.val < it.i then it.slice.val[j.val] else firstBaseFoldValue (it.slice.val[j.val]))) (by simp [it.slice.property]))
            it.slice.val.length)).slice.val := by
  intro rem
  induction rem with
  | zero =>
      intro it back hle hrem
      have hge : ¬ (it.i < it.slice.val.length) := by omega
      have heq_idx : it.i = it.slice.val.length := by omega
      refine ⟨it, fun im => back im, ?_, ?_⟩
      · unfold ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1_loop0
        rw [loop_step_b]
        simp! [ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1_loop0.body,
          core.slice.iter.IteratorIterMut.next, hge]
      · congr 2
        rcases it with ⟨sl, idx⟩
        dsimp only at heq_idx ⊢
        subst heq_idx
        have hsl : sl = Slice.from (List.ofFn (fun j : Fin sl.val.length =>
            if j.val < sl.val.length then sl.val[j.val] else firstBaseFoldValue (sl.val[j.val]))) (by simp [sl.property]) := by
          apply slice_ext
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp [hj1]
        exact congrArg (fun s => back (core.slice.iter.IterMut.mk s sl.val.length)) hsl
  | succ rem ih =>
      intro it back hle hrem
      have hlt : it.i < it.slice.val.length := by omega
      have hlt_len : it.i < it.slice.len.val := by simpa [Slice.len] using hlt
      let x : U64 := it.slice[it.i]'hlt_len
      let x1 := firstBaseFoldValue x
      let it1 : core.slice.iter.IterMut U64 := { slice := it.slice, i := it.i + 1 }
      let next_back : core.slice.iter.IterMut U64 → Option U64 → core.slice.iter.IterMut U64 :=
        fun it' o => match o with | none => it' | some y => { slice := it'.slice.setAtNat it.i y, i := it'.i }
      let back1 : core.slice.iter.IterMut U64 → core.slice.iter.IterMut U64 :=
        fun im => back (next_back im (some x1))
      have hnxt : core.slice.iter.IteratorIterMut.next it = ok (some x, it1, next_back) := by
        unfold core.slice.iter.IteratorIterMut.next
        rw [dif_pos hlt_len]
        simp only [x, it1, next_back]
        congr 3; funext it' o; cases o <;> rfl
      have hstep : ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1_loop0.body it back =
          ok (ControlFlow.cont (it1, back1)) := by
        unfold ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1_loop0.body
        rw [hnxt, bind_ok]
        simp only [Aeneas.Std.lift, bind_ok]
        unfold back1 next_back x1 firstBaseFoldValue ProverAspis.verifier.candidate.one_tx.P64
          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.P64
        rfl
      obtain ⟨it_end, back_end, hrec, hval⟩ := ih it1 back1 (by dsimp [it1]; omega) (by dsimp [it1]; omega)
      refine ⟨it_end, back_end, ?_, ?_⟩
      · unfold ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1_loop0 at hrec ⊢
        rw [loop_step_b]; dsimp only
        rw [hstep]; simp! only [bind_ok]; exact hrec
      · rw [hval]
        congr 2
        rcases it with ⟨sl, idx⟩
        dsimp only [back1, next_back, it1]
        have hsl : (Slice.from (List.ofFn (fun j : Fin sl.val.length =>
              if j.val < idx + 1 then sl.val[j.val] else firstBaseFoldValue (sl.val[j.val]))) (by simp [sl.property])).setAtNat idx x1 =
            Slice.from (List.ofFn (fun j : Fin sl.val.length =>
              if j.val < idx then sl.val[j.val] else firstBaseFoldValue (sl.val[j.val]))) (by simp [sl.property]) := by
          apply slice_ext
          apply List.ext_getElem
          · simp [Slice.setAtNat]
          · intro j hj1 hj2
            simp only [Slice.setAtNat, Slice.from_val, List.getElem_set, List.getElem_ofFn]
            by_cases hji : j = idx
            · subst hji; simp only [↓reduceIte, lt_irrefl, x1, x]; rfl
            · simp only [Ne.symm hji, ↓reduceIte]
              by_cases hjlt : j < idx
              · have : j < idx + 1 := by omega
                simp [hjlt, this]
              · have : ¬ (j < idx + 1) := by omega
                simp [hjlt, this]
        exact congrArg (fun s => back (core.slice.iter.IterMut.mk s sl.val.length)) hsl

private def foldRow4 (row : Array U64 4#usize) : Array U64 4#usize :=
  Array.from (row.val.map firstBaseFoldValue) (by simp)

private theorem pa_base_lane_fold_row4 (row : Array U64 4#usize) :
    ∃ it_end back_end,
      (do
        let (iter2, into_iter_back) ←
          MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter row
        let (im, back1) ←
          ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1_loop0 iter2 (fun im1 => im1)
        ok (im, back1, into_iter_back (back1 im))) =
      ok (it_end, back_end, foldRow4 row) := by
  unfold MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
  simp only [bind_ok]
  let it0 : core.slice.iter.IterMut U64 := { slice := Array.to_slice row }
  obtain ⟨it_end, back_end, hloop, hval⟩ := pa_base_lane_fold_u64_loop 4 it0 (fun im => im) (by simp [it0]) (by simp [it0])
  refine ⟨it_end, back_end, ?_⟩
  change Aeneas.Std.bind (ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1_loop0 it0 (fun im1 => im1))
    (fun p => ok (p.1, p.2, Array.from_slice row (p.2 p.1).slice)) = _
  rw [hloop, bind_ok]
  dsimp only
  congr 3
  apply array_ext
  have hlen : (back_end it_end).slice.val.length = 4 := by
    rw [hval]; simp [it0]
  have hfrom : (Array.from_slice row (back_end it_end).slice).val = (back_end it_end).slice.val := by
    unfold Array.from_slice
    simp [hlen]
  rw [hfrom, hval]
  apply List.ext_getElem
  · simp [foldRow4, it0]
  · intro j hj1 hj2
    have hj4 : j < 4 := by simpa [foldRow4] using hj2
    interval_cases j <;> simp [foldRow4, it0]

/-- Outer `IterMut (Array U64 4)` loop applies `foldRow4` to every row from `it.i` to `it.slice.len`. -/
private theorem pa_base_lane_fold_rows_loop :
    ∀ (rem : ℕ) (it : core.slice.iter.IterMut (Array U64 4#usize))
      (back : core.slice.iter.IterMut (Array U64 4#usize) → core.slice.iter.IterMut (Array U64 4#usize)),
      it.i ≤ it.slice.val.length →
      it.slice.val.length - it.i = rem →
      ∃ it_end back_end,
        ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1 it back = ok (it_end, back_end) ∧
        (back_end it_end).slice.val =
          (back (core.slice.iter.IterMut.mk
            (Slice.from (List.ofFn (fun j : Fin it.slice.val.length =>
              if j.val < it.i then it.slice.val[j.val] else foldRow4 (it.slice.val[j.val]))) (by simp [it.slice.property]))
            it.slice.val.length)).slice.val := by
  intro rem
  induction rem with
  | zero =>
      intro it back hle hrem
      have hge : ¬ (it.i < it.slice.val.length) := by omega
      have heq_idx : it.i = it.slice.val.length := by omega
      refine ⟨it, fun im => back im, ?_, ?_⟩
      · unfold ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1
        rw [loop_step_b]
        simp! [ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1.body,
          core.slice.iter.IteratorIterMut.next, hge]
      · congr 2
        rcases it with ⟨sl, idx⟩
        dsimp only at heq_idx ⊢
        subst heq_idx
        have hsl : sl = Slice.from (List.ofFn (fun j : Fin sl.val.length =>
            if j.val < sl.val.length then sl.val[j.val] else foldRow4 (sl.val[j.val]))) (by simp [sl.property]) := by
          apply slice_ext
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp [hj1]
        exact congrArg (fun s => back (core.slice.iter.IterMut.mk s sl.val.length)) hsl
  | succ rem ih =>
      intro it back hle hrem
      have hlt : it.i < it.slice.val.length := by omega
      have hlt_len : it.i < it.slice.len.val := by simpa [Slice.len] using hlt
      let row : Array U64 4#usize := it.slice[it.i]'hlt_len
      let it1 : core.slice.iter.IterMut (Array U64 4#usize) := { slice := it.slice, i := it.i + 1 }
      let next_back : core.slice.iter.IterMut (Array U64 4#usize) → Option (Array U64 4#usize) →
          core.slice.iter.IterMut (Array U64 4#usize) :=
        fun it' o => match o with | none => it' | some y => { slice := it'.slice.setAtNat it.i y, i := it'.i }
      have hnxt : core.slice.iter.IteratorIterMut.next it = ok (some row, it1, next_back) := by
        unfold core.slice.iter.IteratorIterMut.next
        rw [dif_pos hlt_len]
        simp only [row, it1, next_back]
        congr 3; funext it' o; cases o <;> rfl
      obtain ⟨im_r, back_r, hrow_eq⟩ := pa_base_lane_fold_row4 row
      unfold MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter at hrow_eq
      simp! only [bind_ok] at hrow_eq
      obtain ⟨⟨im_r', back_r'⟩, hinner, hrow_fin⟩ :=
        res_bind_eq_ok (α := core.slice.iter.IterMut U64 × (core.slice.iter.IterMut U64 → core.slice.iter.IterMut U64)) hrow_eq
      have hrf := ok_inj_l hrow_fin
      have hfold_eq : Array.from_slice row (back_r' im_r').slice = foldRow4 row := congrArg (fun p => p.2.2) hrf
      let back1 : core.slice.iter.IterMut (Array U64 4#usize) → core.slice.iter.IterMut (Array U64 4#usize) :=
        fun im => back { slice := im.slice.setAtNat it.i (foldRow4 row), i := im.i }
      let it_row : core.slice.iter.IterMut U64 := { slice := Array.to_slice row }
      have hstep : ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1.body it back =
          ok (ControlFlow.cont (it1, back1)) := by
        unfold ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1.body
        rw [hnxt, bind_ok]
        dsimp only
        unfold MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
        simp! only [bind_ok]
        change Aeneas.Std.bind (ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1_loop0 it_row (fun im1 => im1))
          (fun p => ok (ControlFlow.cont (it1, fun (im1 : core.slice.iter.IterMut (Array U64 4#usize)) =>
            back { slice := im1.slice.setAtNat it.i (Array.from_slice row (p.2 p.1).slice), i := im1.i }))) = _
        rw [hinner, bind_ok]
        dsimp only
        rw [hfold_eq]
      obtain ⟨it_end, back_end, hrec, hval⟩ := ih it1 back1 (by dsimp [it1]; omega) (by dsimp [it1]; omega)
      refine ⟨it_end, back_end, ?_, ?_⟩
      · unfold ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1 at hrec ⊢
        rw [loop_step_b]; dsimp only
        rw [hstep]; simp! only [bind_ok]; exact hrec
      · rw [hval]
        congr 2
        rcases it with ⟨sl, idx⟩
        dsimp only [back1, it1]
        have hsl : (Slice.from (List.ofFn (fun j : Fin sl.val.length =>
              if j.val < idx + 1 then sl.val[j.val] else foldRow4 (sl.val[j.val]))) (by simp [sl.property])).setAtNat idx (foldRow4 row) =
            Slice.from (List.ofFn (fun j : Fin sl.val.length =>
              if j.val < idx then sl.val[j.val] else foldRow4 (sl.val[j.val]))) (by simp [sl.property]) := by
          apply slice_ext
          apply List.ext_getElem
          · simp [Slice.setAtNat]
          · intro j hj1 hj2
            simp only [Slice.setAtNat, Slice.from_val, List.getElem_set, List.getElem_ofFn]
            by_cases hji : j = idx
            · subst hji; simp only [↓reduceIte, lt_irrefl, row]; rfl
            · simp only [Ne.symm hji, ↓reduceIte]
              by_cases hjlt : j < idx
              · have : j < idx + 1 := by omega
                simp [hjlt, this]
              · have : ¬ (j < idx + 1) := by omega
                simp [hjlt, this]
        exact congrArg (fun s => back (core.slice.iter.IterMut.mk s sl.val.length)) hsl

private theorem pa_base_lane_fold_acc (acc : Array (Array U64 4#usize) 4#usize) :
    ∃ a' : Array (Array U64 4#usize) 4#usize,
      (do
        let (iter2, into_iter_back) ←
          MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter acc
        let (im, back) ←
          ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1 iter2 (fun im1 => im1)
        let im1 := back im
        ok (into_iter_back im1)) = ok a' ∧
      ∀ b c : Fin 4, (a'.val[b.val]'(by simp)).val[c.val]'(by simp) =
        firstBaseFoldValue ((acc.val[b.val]'(by simp)).val[c.val]'(by simp)) := by
  unfold MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
  simp only [bind_ok]
  let it0 : core.slice.iter.IterMut (Array U64 4#usize) := { slice := Array.to_slice acc }
  obtain ⟨it_end, back_end, hloop, hval⟩ := pa_base_lane_fold_rows_loop 4 it0 (fun im => im) (by simp [it0]) (by simp [it0])
  refine ⟨Array.from_slice acc (back_end it_end).slice, ?_, ?_⟩
  · change Aeneas.Std.bind (ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop1 it0 (fun im1 => im1))
      (fun p => ok (Array.from_slice acc (p.2 p.1).slice)) = _
    rw [hloop, bind_ok]
  have hlen : (back_end it_end).slice.val.length = 4 := by rw [hval]; simp [it0]
  have hfrom : (Array.from_slice acc (back_end it_end).slice).val = (back_end it_end).slice.val := by
    unfold Array.from_slice; simp [hlen]
  intro b c
  have hrow : (Array.from_slice acc (back_end it_end).slice).val[b.val]'(by simp) =
      foldRow4 (acc.val[b.val]'(by simp)) := by
    simp only [hfrom, hval]
    rcases b with ⟨bv, hbv⟩
    interval_cases bv <;> simp [it0]
  rw [hrow]
  simp [foldRow4]

/-- One-step reduction `s1` in `base_lane_loop0_loop0.body`: for `x < 4 * P`,
`s1` equals `firstBaseFoldValue x` if `< P` or `firstBaseFoldValue x - P`, so `s1 < P`
and `(s1.val : M31Exact) = (x.val : M31Exact) = ((firstBaseFoldValue x).val : M31Exact)`. -/
private theorem pa_base_lane_signed_reduce (x : U64) (hx : x.val < 4 * AspisV8R15.ExactTowerBase.P) :
    let s := U64.wrapping_add (x &&& ProverAspis.verifier.candidate.one_tx.P64) (U64.wrapping_shr x 31#u32)
    let s1 := if s >= ProverAspis.verifier.candidate.one_tx.P64 then U64.wrapping_sub s ProverAspis.verifier.candidate.one_tx.P64 else s
    s1.val < AspisV8R15.ExactTowerBase.P ∧
    (s1.val : M31Exact) = ((firstBaseFoldValue x).val : M31Exact) := by
  dsimp only
  have hs_eq : U64.wrapping_add (x &&& ProverAspis.verifier.candidate.one_tx.P64) (U64.wrapping_shr x 31#u32) =
      firstBaseFoldValue x := by rw [pa_P64_eq_x1]; rfl
  rw [hs_eq]
  have hfv := first_base_fold_value x
  have hmers : mersenneFold x.val < 2 * AspisV8R15.ExactTowerBase.P := by
    unfold mersenneFold AspisV8R15.ExactTowerBase.P at *
    have h1 : x.val % 2 ^ 31 ≤ 2 ^ 31 - 1 := by omega
    have h2 : x.val / 2 ^ 31 ≤ 3 := by omega
    omega
  have hs_lt : (firstBaseFoldValue x).val < 2 * AspisV8R15.ExactTowerBase.P := by rw [hfv.1]; exact hmers
  have hP64 : ProverAspis.verifier.candidate.one_tx.P64.val = AspisV8R15.ExactTowerBase.P := by
    unfold ProverAspis.verifier.candidate.one_tx.P64 AspisV8R15.ExactTowerBase.P; decide
  split_ifs with hge
  · have hge' : AspisV8R15.ExactTowerBase.P ≤ (firstBaseFoldValue x).val := by
      have : ProverAspis.verifier.candidate.one_tx.P64.val ≤ (firstBaseFoldValue x).val := hge
      omega
    have hsub : (U64.wrapping_sub (firstBaseFoldValue x) ProverAspis.verifier.candidate.one_tx.P64).val =
        (firstBaseFoldValue x).val - AspisV8R15.ExactTowerBase.P := by
      change ((firstBaseFoldValue x).bv - ProverAspis.verifier.candidate.one_tx.P64.bv).toNat = _
      rw [BitVec.toNat_sub_of_le (by change ProverAspis.verifier.candidate.one_tx.P64.val ≤ (firstBaseFoldValue x).val; omega)]
      change (firstBaseFoldValue x).val - ProverAspis.verifier.candidate.one_tx.P64.val = _
      rw [hP64]
    refine ⟨by omega, ?_⟩
    rw [hsub]
    have hcast : (((firstBaseFoldValue x).val - AspisV8R15.ExactTowerBase.P : ℕ) : M31Exact) + (AspisV8R15.ExactTowerBase.P : M31Exact) =
        ((firstBaseFoldValue x).val : M31Exact) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hge']
    have hp0 : (AspisV8R15.ExactTowerBase.P : M31Exact) = 0 := ZMod.natCast_self AspisV8R15.ExactTowerBase.P
    rw [hp0, add_zero] at hcast
    exact hcast
  · have hlt' : (firstBaseFoldValue x).val < AspisV8R15.ExactTowerBase.P := by
      have : ¬ (ProverAspis.verifier.candidate.one_tx.P64.val ≤ (firstBaseFoldValue x).val) := hge
      omega
    exact ⟨hlt', rfl⟩

/-- PA `base_lane.closure` reads the exact same `firstBaseLaneWord` as X1 `base_query.closure`. -/
private theorem pa_base_lane_read_word (openings : Slice U8) (hlen : 17952 ≤ openings.val.length)
    (j : Fin 22) (lane : Fin 26) (slot : Fin 4) :
    let q_slice := Slice.from (openings.val.slice (j.val * 832) (j.val * 832 + 480))
      (by have := openings.property; rw [List.slice_length]; omega)
    let q480 := firstQuery480 openings j (first_base_window_bound openings hlen j)
    ProverAspis.verifier.candidate.one_tx.base_lane.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
      (q_slice, UScalar.ofNatCore (4 * lane.val) (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; have := lane.isLt; omega))
      (UScalar.ofNatCore slot.val (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; have := slot.isLt; omega)) =
    ok (firstBaseLaneWord q480 lane slot) := by
  dsimp only
  have hj := j.isLt; have hl := lane.isLt; have hs := slot.isLt
  have hqlen : (openings.val.slice (j.val * 832) (j.val * 832 + 480)).length = 480 := by
    rw [List.slice_length]; omega
  unfold ProverAspis.verifier.candidate.one_tx.base_lane.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
  simp only [Aeneas.Std.lift, bind_ok]
  have h4 : (4#usize : Usize).val = 4 := rfl
  have h120 : (120#usize : Usize).val = 120 := rfl
  have hm : (Usize.wrapping_mul (UScalar.ofNatCore slot.val (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega)) 120#usize).val =
      slot.val * 120 := by
    apply geometry_small_mul; simp only [UScalar.ofNatCore_val_eq, h120]; omega
  have ha1 : (Usize.wrapping_add (Usize.wrapping_mul (UScalar.ofNatCore slot.val (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega)) 120#usize)
      (UScalar.ofNatCore (4 * lane.val) (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega))).val =
      120 * slot.val + 4 * lane.val := by
    rw [geometry_small_add]; rw [hm]; simp only [UScalar.ofNatCore_val_eq]; omega
    rw [hm]; simp only [UScalar.ofNatCore_val_eq]; omega
  have ha2 : (Usize.wrapping_add (Usize.wrapping_add (Usize.wrapping_mul (UScalar.ofNatCore slot.val (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega)) 120#usize)
      (UScalar.ofNatCore (4 * lane.val) (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega))) 4#usize).val =
      120 * slot.val + 4 * lane.val + 4 := by
    rw [geometry_small_add]; rw [ha1, h4]
    rw [ha1, h4]; omega
  have hq480_len : (firstQuery480 openings j (first_base_window_bound openings hlen j)).val.length = 480 := by
    simpa using (firstQuery480 openings j (first_base_window_bound openings hlen j)).property
  have hslice4_len : ((firstQuery480 openings j (first_base_window_bound openings hlen j)).val.slice
      (120 * slot.val + 4 * lane.val) (120 * slot.val + 4 * lane.val + 4)).length = 4 := by
    rw [List.slice_length, hq480_len]; omega
  have hsub : (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Slice.from (openings.val.slice (j.val * 832) (j.val * 832 + 480)) (by have := openings.property; rw [List.slice_length]; omega))
      { start := Usize.wrapping_add (Usize.wrapping_mul (UScalar.ofNatCore slot.val (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega)) 120#usize)
          (UScalar.ofNatCore (4 * lane.val) (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega)),
        «end» := Usize.wrapping_add (Usize.wrapping_add (Usize.wrapping_mul (UScalar.ofNatCore slot.val (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega)) 120#usize)
          (UScalar.ofNatCore (4 * lane.val) (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega))) 4#usize }) =
      ok (Slice.from ((firstQuery480 openings j (first_base_window_bound openings hlen j)).val.slice (120 * slot.val + 4 * lane.val) (120 * slot.val + 4 * lane.val + 4))
        (by rw [hslice4_len]; have := openings.property; omega)) := by
    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
      core.slice.index.SliceIndexRangeUsizeSlice.index
    dsimp only
    have hcond : Usize.wrapping_add (Usize.wrapping_mul (UScalar.ofNatCore slot.val (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega)) 120#usize)
        (UScalar.ofNatCore (4 * lane.val) (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega)) ≤
        Usize.wrapping_add (Usize.wrapping_add (Usize.wrapping_mul (UScalar.ofNatCore slot.val (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega)) 120#usize)
        (UScalar.ofNatCore (4 * lane.val) (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega))) 4#usize ∧
        (Usize.wrapping_add (Usize.wrapping_add (Usize.wrapping_mul (UScalar.ofNatCore slot.val (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega)) 120#usize)
        (UScalar.ofNatCore (4 * lane.val) (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; omega))) 4#usize).val ≤
        (Slice.from (openings.val.slice (j.val * 832) (j.val * 832 + 480)) (by have := openings.property; rw [List.slice_length]; omega)).length := by
      refine ⟨?_, ?_⟩
      · change (Usize.wrapping_add _ _).val ≤ (Usize.wrapping_add _ _).val; rw [ha1, ha2]; omega
      · rw [ha2, Slice.length, Slice.from_val, hqlen]; omega
    simp only [hcond, and_self, ↓reduceIte]
    congr 1
    apply slice_ext
    simp only [Slice.from_val, ha1, ha2, firstQuery480, Array.from_val, AspisRefine.Parser.byteSlice, List.slice, Nat.add_sub_cancel_left]
  simp! only [hsub, bind_ok]
  unfold core.array.TryFromArrayCopySlice.try_from
  have hlen4_eq : (Slice.from ((firstQuery480 openings j (first_base_window_bound openings hlen j)).val.slice (120 * slot.val + 4 * lane.val) (120 * slot.val + 4 * lane.val + 4))
      (by rw [hslice4_len]; have := openings.property; omega)).length = (4#usize).val := by
    rw [Slice.length, Slice.from_val, hslice4_len, h4]
  simp only [hlen4_eq, ↓reduceDIte, bind_ok, core.result.Result.unwrap]
  unfold firstBaseLaneWord firstBaseWord64 firstBaseWord
  apply congrArg (fun a => ok (UScalar.cast UScalarTy.U64 (core.num.U32.from_le_bytes a)))
  apply array_ext
  simp only [Array.from_val, Slice.from_val, firstBaseBytes4, List.slice, Nat.add_sub_cancel_left]
  apply List.ext_getElem
  · simp [hq480_len]; omega
  · intro k hk1 hk2
    have hk4 : k < 4 := by simpa [Array.make] using hk2
    interval_cases k
    · simp only [Array.make, List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero]
      exact (List.getD_eq_getElem _ _ (by omega)).symm
    · simp only [Array.make, List.getElem_take, List.getElem_drop, List.getElem_cons_succ, List.getElem_cons_zero]
      exact (List.getD_eq_getElem _ _ (by omega)).symm
    · simp only [Array.make, List.getElem_take, List.getElem_drop, List.getElem_cons_succ, List.getElem_cons_zero]
      exact (List.getD_eq_getElem _ _ (by omega)).symm
    · simp only [Array.make, List.getElem_take, List.getElem_drop, List.getElem_cons_succ, List.getElem_cons_zero]
      exact (List.getD_eq_getElem _ _ (by omega)).symm

/-- Inner 4-step loop `base_lane_loop0_loop0` adds `circle[k].limb[c] * s1` into `acc[k][c]` for each `k, c < 4`. -/
private theorem pa_base_lane_inner_loop
    (signed : Array U64 4#usize) (c : Array ProverAspis.aspis_core.field.QM31 4#usize)
    (hsigned : ∀ b : Fin 4, (signed.val[b.val]'(by simp)).val < 4 * AspisV8R15.ExactTowerBase.P)
    (hc : ∀ b : Fin 4, PVQM31.CanonQM31 (c.val[b.val]'(by simp))) :
    ∀ (rem : ℕ) (start : Usize) (acc : Array (Array U64 4#usize) 4#usize),
      4 - start.val = rem → start.val ≤ 4 →
      (∀ b c' : Fin 4, start.val ≤ b.val →
        ((acc.val[b.val]'(by simp)).val[c'.val]'(by simp)).val ≤ 10737418238 + 3 * 4611686014132420609) →
      ∃ acc' : Array (Array U64 4#usize) 4#usize,
        ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop0
          { start := start, «end» := 4#usize } acc signed c = ok acc' ∧
        (∀ b c' : Fin 4, b.val < start.val →
          (acc'.val[b.val]'(by simp)).val[c'.val]'(by simp) =
            (acc.val[b.val]'(by simp)).val[c'.val]'(by simp)) ∧
        (∀ b c' : Fin 4, start.val ≤ b.val →
          ((acc'.val[b.val]'(by simp)).val[c'.val]'(by simp)).val ≤
            ((acc.val[b.val]'(by simp)).val[c'.val]'(by simp)).val + 4611686014132420609 ∧
          (((acc'.val[b.val]'(by simp)).val[c'.val]'(by simp)).val : M31Exact) =
            (((acc.val[b.val]'(by simp)).val[c'.val]'(by simp)).val : M31Exact) +
              ((firstBaseCoefficientLimb (mapArray trQM31 c) b c').val *
                ((firstBaseFoldValue (signed.val[b.val]'(by simp))).val : M31Exact))) := by
  intro rem
  induction rem with
  | zero =>
      intro start acc hrem hle _
      have hs4 : start.val = 4 := by omega
      have hnone := AspisRefine.Parser.range_next_none { start := start, «end» := 4#usize } (by simp [hs4])
      refine ⟨acc, ?_, fun _ _ _ => rfl, fun b _ hge => by have := b.isLt; omega⟩
      unfold ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop0
      rw [loop_step_b]
      simp! [ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop0.body, hnone]
  | succ rem ih =>
      intro start acc hrem hle hbound
      have hlt : start.val < 4 := by omega
      let b0 : Fin 4 := ⟨start.val, hlt⟩
      obtain ⟨iter1, hnext, hit1_s, hit1_e⟩ :=
        AspisRefine.Parser.range_next_some { start := start, «end» := 4#usize } (by simpa using hlt)
      have hit1_eq : iter1 = { start := iter1.start, «end» := 4#usize } := by
        rcases iter1 with ⟨s1, e1⟩; dsimp only at hit1_e; subst hit1_e; rfl
      have hx := hsigned b0
      let x := signed.val[b0.val]'(by simp)
      let s := U64.wrapping_add (x &&& ProverAspis.verifier.candidate.one_tx.P64) (U64.wrapping_shr x 31#u32)
      let s1 := if s >= ProverAspis.verifier.candidate.one_tx.P64 then U64.wrapping_sub s ProverAspis.verifier.candidate.one_tx.P64 else s
      have ⟨hs1_lt, hs1_mod⟩ := pa_base_lane_signed_reduce x hx
      change s1.val < AspisV8R15.ExactTowerBase.P at hs1_lt
      change (s1.val : M31Exact) = ((firstBaseFoldValue x).val : M31Exact) at hs1_mod
      let q := c.val[b0.val]'(by simp)
      have hcq := hc b0
      let a0 := acc.val[b0.val]'(by simp)
      let u0 := U64.wrapping_add (a0.val[0]'(by simp)) (U64.wrapping_mul (core.convert.num.FromU64U32.from q.c0.a) s1)
      let u1 := U64.wrapping_add (a0.val[1]'(by simp)) (U64.wrapping_mul (core.convert.num.FromU64U32.from q.c0.b) s1)
      let u2 := U64.wrapping_add (a0.val[2]'(by simp)) (U64.wrapping_mul (core.convert.num.FromU64U32.from q.c1.a) s1)
      let u3 := U64.wrapping_add (a0.val[3]'(by simp)) (U64.wrapping_mul (core.convert.num.FromU64U32.from q.c1.b) s1)
      let row_new : Array U64 4#usize := Array.make 4#usize [u0, u1, u2, u3]
      let acc_mid : Array (Array U64 4#usize) 4#usize := acc.set start row_new
      have hstep_body : ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop0.body signed c
          { start := start, «end» := 4#usize } acc = ok (.cont (iter1, acc_mid)) := by
        unfold ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop0.body
        simp! only [hnext, bind_ok]
        have hidx_s : Array.index_usize signed start = ok x := by simp [Array.index_usize, hlt, x, b0]
        have hidx_c : Array.index_usize c start = ok q := by simp [Array.index_usize, hlt, q, b0]
        have hidx_a : Array.index_usize acc start = ok a0 := by simp [Array.index_usize, hlt, a0, b0]
        simp only [hidx_s, hidx_c, hidx_a, Aeneas.Std.lift, bind_ok]
        have hmut0 : Array.index_mut_usize acc start = ok (a0, acc.set start) :=
          array_index_mut_ok acc start hlt
        have hupd0 : Array.update a0 0#usize u0 = ok (a0.set 0#usize u0) := array_update_ok a0 0#usize u0 (by decide)
        have hidx_a0 : Array.index_usize a0 0#usize = ok (a0.val[0]'(by simp)) := by simp [Array.index_usize]
        have h1_idx : Array.index_usize (acc.set start (a0.set 0#usize u0)) start = ok (a0.set 0#usize u0) := by
          simp [Array.index_usize, hlt]
        have h1_mut : Array.index_mut_usize (acc.set start (a0.set 0#usize u0)) start =
            ok (a0.set 0#usize u0, (acc.set start (a0.set 0#usize u0)).set start) := by
          simpa using array_index_mut_ok (acc.set start (a0.set 0#usize u0)) start hlt
        have h1_a1 : Array.index_usize (a0.set 0#usize u0) 1#usize = ok (a0.val[1]'(by simp)) := by
          simp [Array.index_usize]
        have hupd1 : Array.update (a0.set 0#usize u0) 1#usize u1 = ok ((a0.set 0#usize u0).set 1#usize u1) :=
          array_update_ok _ 1#usize u1 (by decide)
        have h2_idx : Array.index_usize ((acc.set start (a0.set 0#usize u0)).set start ((a0.set 0#usize u0).set 1#usize u1)) start =
            ok ((a0.set 0#usize u0).set 1#usize u1) := by simp [Array.index_usize, hlt]
        have h2_mut : Array.index_mut_usize ((acc.set start (a0.set 0#usize u0)).set start ((a0.set 0#usize u0).set 1#usize u1)) start =
            ok ((a0.set 0#usize u0).set 1#usize u1, ((acc.set start (a0.set 0#usize u0)).set start ((a0.set 0#usize u0).set 1#usize u1)).set start) := by
          simpa using array_index_mut_ok ((acc.set start (a0.set 0#usize u0)).set start ((a0.set 0#usize u0).set 1#usize u1)) start hlt
        have h2_a2 : Array.index_usize ((a0.set 0#usize u0).set 1#usize u1) 2#usize = ok (a0.val[2]'(by simp)) := by
          simp [Array.index_usize]
        have hupd2 : Array.update ((a0.set 0#usize u0).set 1#usize u1) 2#usize u2 =
            ok (((a0.set 0#usize u0).set 1#usize u1).set 2#usize u2) := array_update_ok _ 2#usize u2 (by decide)
        have h3_idx : Array.index_usize (((acc.set start (a0.set 0#usize u0)).set start ((a0.set 0#usize u0).set 1#usize u1)).set start (((a0.set 0#usize u0).set 1#usize u1).set 2#usize u2)) start =
            ok (((a0.set 0#usize u0).set 1#usize u1).set 2#usize u2) := by simp [Array.index_usize, hlt]
        have h3_mut : Array.index_mut_usize (((acc.set start (a0.set 0#usize u0)).set start ((a0.set 0#usize u0).set 1#usize u1)).set start (((a0.set 0#usize u0).set 1#usize u1).set 2#usize u2)) start =
            ok (((a0.set 0#usize u0).set 1#usize u1).set 2#usize u2, ((((acc.set start (a0.set 0#usize u0)).set start ((a0.set 0#usize u0).set 1#usize u1)).set start (((a0.set 0#usize u0).set 1#usize u1).set 2#usize u2))).set start) := by
          simpa using array_index_mut_ok (((acc.set start (a0.set 0#usize u0)).set start ((a0.set 0#usize u0).set 1#usize u1)).set start (((a0.set 0#usize u0).set 1#usize u1).set 2#usize u2)) start hlt
        have h3_a3 : Array.index_usize (((a0.set 0#usize u0).set 1#usize u1).set 2#usize u2) 3#usize = ok (a0.val[3]'(by simp)) := by
          simp [Array.index_usize]
        have hupd3 : Array.update (((a0.set 0#usize u0).set 1#usize u1).set 2#usize u2) 3#usize u3 =
            ok ((((a0.set 0#usize u0).set 1#usize u1).set 2#usize u2).set 3#usize u3) := array_update_ok _ 3#usize u3 (by decide)
        have hrow_eq : ((((a0.set 0#usize u0).set 1#usize u1).set 2#usize u2).set 3#usize u3) = row_new := by
          apply array_ext
          apply List.ext_getElem
          · simp [row_new, Array.make]
          · intro j hj1 hj2
            have hj4 : j < 4 := by simpa using hj1
            interval_cases j <;> simp [row_new, Array.make]
        have hacc_eq : ((((acc.set start (a0.set 0#usize u0)).set start ((a0.set 0#usize u0).set 1#usize u1)).set start (((a0.set 0#usize u0).set 1#usize u1).set 2#usize u2))).set start row_new = acc_mid := by
          apply array_ext; simp [acc_mid]
        dsimp only [u0, u1, u2, u3] at hupd0 h1_idx h1_a1 h1_mut hupd1 h2_idx h2_a2 h2_mut hupd2 h3_idx h3_a3 h3_mut hupd3 hrow_eq hacc_eq
        by_cases hge : s >= ProverAspis.verifier.candidate.one_tx.P64
        · have hs1_val : U64.wrapping_sub s ProverAspis.verifier.candidate.one_tx.P64 = s1 := by
            simp only [s1, hge, ↓reduceIte]
          dsimp only [s] at hge hs1_val
          simp only [hge, ↓reduceIte, bind_ok, hs1_val]
          simp! only [hidx_a0, hmut0, hupd0, h1_idx, h1_a1, h1_mut, hupd1,
            h2_idx, h2_a2, h2_mut, hupd2, h3_idx, h3_a3, h3_mut, hupd3, bind_ok, hrow_eq, hacc_eq]
        · have hs1_val : s = s1 := by simp only [s1, hge, ↓reduceIte]
          dsimp only [s] at hge hs1_val
          simp only [hge, ↓reduceIte, bind_ok]
          rw [hs1_val]
          simp! only [hidx_a0, hmut0, hupd0, h1_idx, h1_a1, h1_mut, hupd1,
            h2_idx, h2_a2, h2_mut, hupd2, h3_idx, h3_a3, h3_mut, hupd3, bind_ok, hrow_eq, hacc_eq]
      -- Arithmetic lemma for each limb c' : Fin 4
      have hlimb : ∀ (old : U64) (m : U32),
          old.val ≤ 10737418238 + 3 * 4611686014132420609 →
          m.val < AspisV8R15.ExactTowerBase.P →
          let prod := U64.wrapping_mul (core.convert.num.FromU64U32.from m) s1
          let res := U64.wrapping_add old prod
          res.val ≤ old.val + 4611686014132420609 ∧
          (res.val : M31Exact) = (old.val : M31Exact) + (m.val : M31Exact) * ((firstBaseFoldValue x).val : M31Exact) := by
        intro old m hold hm
        dsimp only
        have hP : AspisV8R15.ExactTowerBase.P = 2147483647 := rfl
        have hfrom : (core.convert.num.FromU64U32.from m).val = m.val := U32.cast_U64_val_eq m
        have hprod_lt : m.val * s1.val ≤ 4611686014132420609 := by nlinarith
        have hprod_val : (U64.wrapping_mul (core.convert.num.FromU64U32.from m) s1).val = m.val * s1.val := by
          change ((core.convert.num.FromU64U32.from m).bv * s1.bv).toNat = _
          rw [BitVec.toNat_mul]
          change (core.convert.num.FromU64U32.from m).val * s1.val % 2 ^ 64 = _
          rw [hfrom, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hprod_lt (by decide))]
        have hadd_val : (U64.wrapping_add old (U64.wrapping_mul (core.convert.num.FromU64U32.from m) s1)).val =
            old.val + m.val * s1.val := by
          change (old.bv + (U64.wrapping_mul (core.convert.num.FromU64U32.from m) s1).bv).toNat = _
          rw [BitVec.toNat_add]
          change (old.val + (U64.wrapping_mul (core.convert.num.FromU64U32.from m) s1).val) % 2 ^ 64 = _
          rw [hprod_val, Nat.mod_eq_of_lt (by omega)]
        refine ⟨by omega, ?_⟩
        rw [hadd_val, Nat.cast_add, Nat.cast_mul, hs1_mod]
      dsimp only at hit1_s
      obtain ⟨acc', hrec, hpre', hpost'⟩ := ih iter1.start acc_mid (by omega) (by omega)
        (fun b c' hb => by
          have hne : start.val ≠ b.val := by omega
          simpa [acc_mid, List.getElem_set_ne hne] using hbound b c' (by omega))
      refine ⟨acc', ?_, ?_, ?_⟩
      · unfold ProverAspis.verifier.candidate.one_tx.base_lane_loop0_loop0 at hrec ⊢
        rw [loop_step_b]; dsimp only
        rw [hstep_body]; simp! only [bind_ok]
        rw [hit1_eq]; exact hrec
      · intro b c' hb
        rw [hpre' b c' (by omega)]
        have hne : start.val ≠ b.val := by omega
        simp [acc_mid, List.getElem_set_ne hne]
      · intro b c' hb
        by_cases hbeq : b.val = start.val
        · have hbe : b = b0 := Fin.ext hbeq
          subst hbe
          rw [hpre' b0 c' (by omega)]
          have hget_row : acc_mid.val[b0.val]'(by simp) = row_new := by
            simp [acc_mid, b0]
          rw [hget_row]
          rcases c' with ⟨cv, hcv⟩
          interval_cases cv
          · have h := hlimb (a0.val[0]'(by simp)) q.c0.a (hbound b0 ⟨0, by decide⟩ (by omega)) hcq.1.1
            dsimp only [row_new, Array.make, firstBaseCoefficientLimb]
            simp only [mapArray_val, List.getElem_map, List.getElem_cons_zero, trQM31]
            exact h
          · have h := hlimb (a0.val[1]'(by simp)) q.c0.b (hbound b0 ⟨1, by decide⟩ (by omega)) hcq.1.2
            dsimp only [row_new, Array.make, firstBaseCoefficientLimb]
            simp only [mapArray_val, List.getElem_map, List.getElem_cons_succ, List.getElem_cons_zero, trQM31]
            exact h
          · have h := hlimb (a0.val[2]'(by simp)) q.c1.a (hbound b0 ⟨2, by decide⟩ (by omega)) hcq.2.1
            dsimp only [row_new, Array.make, firstBaseCoefficientLimb]
            simp only [mapArray_val, List.getElem_map, List.getElem_cons_succ, List.getElem_cons_zero, trQM31]
            exact h
          · have h := hlimb (a0.val[3]'(by simp)) q.c1.b (hbound b0 ⟨3, by decide⟩ (by omega)) hcq.2.2
            dsimp only [row_new, Array.make, firstBaseCoefficientLimb]
            simp only [mapArray_val, List.getElem_map, List.getElem_cons_succ, List.getElem_cons_zero, trQM31]
            exact h
        · have hne : start.val ≠ b.val := fun h => hbeq h.symm
          have hgt : iter1.start.val ≤ b.val := by omega
          simpa [acc_mid, List.getElem_set_ne hne] using hpost' b c' hgt

/-- Outer 22-query loop `base_lane_loop0` accumulates `firstBaseTerm` for a single `lane : Fin 26`. -/
private theorem pa_base_lane_outer_loop
    (openings : Slice U8)
    (circle_pa : Slice (Array ProverAspis.aspis_core.field.QM31 4#usize))
    (circle_x1 : Slice (Array AspisX1.aspis_core.field.QM31 4#usize))
    (hcx : circle_x1.val = circle_pa.val.map (mapArray trQM31))
    (hlen : 17952 ≤ openings.val.length) (hcircle : 22 ≤ circle_pa.val.length)
    (hcircle_x1 : 22 ≤ circle_x1.val.length)
    (scan : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j (first_base_window_bound openings hlen j)))
    (cc_pa : ∀ j : Fin 22, ∀ k : Fin 4,
      PVQM31.CanonQM31 ((circle_pa.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle)).val[k.val]'(by simp)))
    (lane : Fin 26) :
    let at_u := UScalar.ofNatCore (4 * lane.val) (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; have := lane.isLt; omega)
    ∀ (rem : ℕ) (start : Usize) (acc : Array (Array U64 4#usize) 4#usize),
      22 - start.val = rem → start.val ≤ 22 →
      (∀ b c : Fin 4, ((acc.val[b.val]'(by simp)).val[c.val]'(by simp)).val ≤
        10737418238 + (start.val % 4) * 4611686014132420609) →
      (∀ b c : Fin 4, (((acc.val[b.val]'(by simp)).val[c.val]'(by simp)).val : M31Exact) =
        ∑ j ∈ Finset.range start.val, firstBaseTerm openings circle_x1 hlen hcircle_x1 j lane b c) →
      ∃ acc_out : Array (Array U64 4#usize) 4#usize,
        ProverAspis.verifier.candidate.one_tx.base_lane_loop0
          { start := start, «end» := ProverAspis.compact.QUERIES } openings circle_pa acc at_u = ok acc_out ∧
        ∀ b c : Fin 4, (((acc_out.val[b.val]'(by simp)).val[c.val]'(by simp)).val : M31Exact) =
          ∑ j ∈ Finset.range 22, firstBaseTerm openings circle_x1 hlen hcircle_x1 j lane b c := by
  intro at_u rem
  induction rem with
  | zero =>
      intro start acc hrem hle _ hinv
      have hs22 : start.val = 22 := by omega
      have hQ : ProverAspis.compact.QUERIES = 22#usize := by unfold ProverAspis.compact.QUERIES; rfl
      have hnone := AspisRefine.Parser.range_next_none { start := start, «end» := 22#usize } (by simp [hs22])
      refine ⟨acc, ?_, fun b c => by simpa [hs22] using hinv b c⟩
      unfold ProverAspis.verifier.candidate.one_tx.base_lane_loop0
      rw [hQ, loop_step_b]
      simp! [ProverAspis.verifier.candidate.one_tx.base_lane_loop0.body, hnone]
  | succ rem ih =>
      intro start acc hrem hle hbound hinv
      have hlt : start.val < 22 := by omega
      let j0 : Fin 22 := ⟨start.val, hlt⟩
      have hQ : ProverAspis.compact.QUERIES = 22#usize := by unfold ProverAspis.compact.QUERIES; rfl
      obtain ⟨iter1, hnext, hit1_s, hit1_e⟩ :=
        AspisRefine.Parser.range_next_some { start := start, «end» := 22#usize } (by simpa using hlt)
      have hit1_eq : iter1 = { start := iter1.start, «end» := ProverAspis.compact.QUERIES } := by
        rcases iter1 with ⟨s1, e1⟩; dsimp only at hit1_e; subst hit1_e; rw [hQ]
      have hOP : ProverAspis.compact.OPENING = ok 832#usize := pa_compact_OPENING_eq
      have h832 : (832#usize : Usize).val = 832 := rfl
      have h480 : (480#usize : Usize).val = 480 := rfl
      have hm_off : (Usize.wrapping_mul start 832#usize).val = start.val * 832 := by
        apply geometry_small_mul; rw [h832]; omega
      have ha_off : (Usize.wrapping_add (Usize.wrapping_mul start 832#usize) 480#usize).val = start.val * 832 + 480 := by
        rw [geometry_small_add, hm_off, h480]; rw [hm_off, h480]; omega
      let q_slice := Slice.from (openings.val.slice (j0.val * 832) (j0.val * 832 + 480))
        (by have := openings.property; rw [List.slice_length]; omega)
      have hq_idx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) openings
          { start := Usize.wrapping_mul start 832#usize, «end» := Usize.wrapping_add (Usize.wrapping_mul start 832#usize) 480#usize } =
          ok q_slice := by
        unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
          core.slice.index.SliceIndexRangeUsizeSlice.index
        dsimp only
        have hcond : Usize.wrapping_mul start 832#usize ≤ Usize.wrapping_add (Usize.wrapping_mul start 832#usize) 480#usize ∧
            (Usize.wrapping_add (Usize.wrapping_mul start 832#usize) 480#usize).val ≤ openings.length := by
          refine ⟨?_, ?_⟩
          · change (Usize.wrapping_mul _ _).val ≤ (Usize.wrapping_add _ _).val; rw [hm_off, ha_off]; omega
          · rw [ha_off, Slice.length]; omega
        simp only [hcond, and_self, ↓reduceIte]
        congr 1; apply slice_ext; simp [q_slice, hm_off, ha_off, j0]
      let q480 := firstQuery480 openings j0 (first_base_window_bound openings hlen j0)
      have hr0 : ProverAspis.verifier.candidate.one_tx.base_lane.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
          (q_slice, at_u) 0#usize = ok (firstBaseLaneWord q480 lane 0) :=
        pa_base_lane_read_word openings hlen j0 lane 0
      have hr1 : ProverAspis.verifier.candidate.one_tx.base_lane.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
          (q_slice, at_u) 1#usize = ok (firstBaseLaneWord q480 lane 1) :=
        pa_base_lane_read_word openings hlen j0 lane 1
      have hr2 : ProverAspis.verifier.candidate.one_tx.base_lane.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
          (q_slice, at_u) 2#usize = ok (firstBaseLaneWord q480 lane 2) :=
        pa_base_lane_read_word openings hlen j0 lane 2
      have hr3 : ProverAspis.verifier.candidate.one_tx.base_lane.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
          (q_slice, at_u) 3#usize = ok (firstBaseLaneWord q480 lane 3) :=
        pa_base_lane_read_word openings hlen j0 lane 3
      let v0 := firstBaseLaneWord q480 lane 0
      let v1 := firstBaseLaneWord q480 lane 1
      let v2 := firstBaseLaneWord q480 lane 2
      let v3 := firstBaseLaneWord q480 lane 3
      have hv0 : v0.val < AspisV8R15.ExactTowerBase.P := first_base_scan_bound q480 (scan j0) lane 0
      have hv1 : v1.val < AspisV8R15.ExactTowerBase.P := first_base_scan_bound q480 (scan j0) lane 1
      have hv2 : v2.val < AspisV8R15.ExactTowerBase.P := first_base_scan_bound q480 (scan j0) lane 2
      have hv3 : v3.val < AspisV8R15.ExactTowerBase.P := first_base_scan_bound q480 (scan j0) lane 3
      let p64 := ProverAspis.verifier.candidate.one_tx.P64
      let u := U64.wrapping_add v0 v1
      let w := U64.wrapping_add v2 v3
      let x_ := U64.wrapping_sub (U64.wrapping_add v0 p64) v1
      let y_ := U64.wrapping_sub (U64.wrapping_add v3 p64) v2
      let pp := U64.wrapping_mul 2#u64 p64
      let z0 := U64.wrapping_add u w
      let z1 := U64.wrapping_add x_ y_
      let z2 := U64.wrapping_sub (U64.wrapping_add u pp) w
      let z3 := U64.wrapping_sub (U64.wrapping_add x_ pp) y_
      let signed : Array U64 4#usize := Array.make 4#usize [z0, z1, z2, z3]
      have hP64v : p64.val = AspisV8R15.ExactTowerBase.P := by unfold p64 ProverAspis.verifier.candidate.one_tx.P64 AspisV8R15.ExactTowerBase.P; decide
      have hPval : AspisV8R15.ExactTowerBase.P = 2147483647 := rfl
      have hsigned_lt : ∀ b : Fin 4, (signed.val[b.val]'(by simp)).val < 4 * AspisV8R15.ExactTowerBase.P := by
        have hadd : ∀ a b : U64, a.val + b.val < 2 ^ 64 → (U64.wrapping_add a b).val = a.val + b.val := fun a b h => by
          change (a.bv + b.bv).toNat = _; rw [BitVec.toNat_add]; change (a.val + b.val) % 2 ^ 64 = _; rw [Nat.mod_eq_of_lt h]
        have hsub : ∀ a b : U64, b.val ≤ a.val → (U64.wrapping_sub a b).val = a.val - b.val := fun a b h => by
          change (a.bv - b.bv).toNat = _; rw [BitVec.toNat_sub_of_le (by exact h)]; rfl
        have hpp : pp.val = 2 * AspisV8R15.ExactTowerBase.P := by
          unfold pp p64 ProverAspis.verifier.candidate.one_tx.P64 AspisV8R15.ExactTowerBase.P; decide
        have hu_v : u.val = v0.val + v1.val := hadd v0 v1 (by omega)
        have hw_v : w.val = v2.val + v3.val := hadd v2 v3 (by omega)
        have hx_v : x_.val = v0.val + AspisV8R15.ExactTowerBase.P - v1.val := by
          rw [hsub _ _ (by rw [hadd _ _ (by omega), hP64v]; omega), hadd _ _ (by omega), hP64v]
        have hy_v : y_.val = v3.val + AspisV8R15.ExactTowerBase.P - v2.val := by
          rw [hsub _ _ (by rw [hadd _ _ (by omega), hP64v]; omega), hadd _ _ (by omega), hP64v]
        intro b; rcases b with ⟨bv, hbv⟩
        interval_cases bv
        · change z0.val < 4 * AspisV8R15.ExactTowerBase.P; rw [hadd u w (by omega)]; omega
        · change z1.val < 4 * AspisV8R15.ExactTowerBase.P; rw [hadd x_ y_ (by omega)]; omega
        · change z2.val < 4 * AspisV8R15.ExactTowerBase.P
          rw [hsub _ _ (by rw [hadd u pp (by omega)]; omega), hadd u pp (by omega)]; omega
        · change z3.val < 4 * AspisV8R15.ExactTowerBase.P
          rw [hsub _ _ (by rw [hadd x_ pp (by omega)]; omega), hadd x_ pp (by omega)]; omega
      have hfold_signed : ∀ b : Fin 4,
          firstBaseFoldValue (signed.val[b.val]'(by simp)) =
            (firstBaseLaneSigned q480 lane).val[b.val]'(by simp) := by
        intro b
        unfold firstBaseLaneSigned firstBaseSigned
        rcases b with ⟨bv, hbv⟩
        interval_cases bv <;>
          simp [signed, Array.make, z0, z1, z2, z3, u, w, x_, y_, pp, p64, v0, v1, v2, v3, pa_P64_eq_x1]
      let c_row := circle_pa.val[j0.val]'(Nat.lt_of_lt_of_le hlt hcircle)
      have hc_idx : Slice.index_usize circle_pa start = ok c_row := by
        simp [Slice.index_usize, Nat.lt_of_lt_of_le hlt hcircle, c_row, j0]
      obtain ⟨acc1, hinner, _, hpost⟩ := pa_base_lane_inner_loop signed c_row hsigned_lt (cc_pa j0) 4 0#usize acc
        rfl (Nat.zero_le _) (fun b c _ => by
          have h1 := hbound b c
          have h2 : start.val % 4 ≤ 3 := by omega
          nlinarith)
      have hterm_eq : ∀ b c : Fin 4,
          ((firstBaseCoefficientLimb (mapArray trQM31 c_row) b c).val : M31Exact) *
            ((firstBaseFoldValue (signed.val[b.val]'(by simp))).val : M31Exact) =
          firstBaseTerm openings circle_x1 hlen hcircle_x1 start.val lane b c := by
        intro b c
        rw [hfold_signed b]
        simp only [firstBaseTerm, hlt, ↓reduceDIte, firstBaseQueryContribution]
        have hcrow_x1 : circle_x1.val[start.val]'(Nat.lt_of_lt_of_le hlt hcircle_x1) = mapArray trQM31 c_row := by
          simp [hcx, c_row, j0]
        rw [hcrow_x1, Nat.cast_mul]
      have hinv1 : ∀ b c : Fin 4, (((acc1.val[b.val]'(by simp)).val[c.val]'(by simp)).val : M31Exact) =
          ∑ j ∈ Finset.range (start.val + 1), firstBaseTerm openings circle_x1 hlen hcircle_x1 j lane b c := by
        intro b c
        rw [Finset.sum_range_succ, ← hinv b c, (hpost b c (Nat.zero_le _)).2, hterm_eq b c]
      have hmod_and : (start &&& 3#usize).val = start.val % 4 := by
        let three : Usize := 3#usize
        change (start.bv &&& three.bv).toNat = start.bv.toNat % 4
        rw [BitVec.toNat_and]
        have h3 : three.bv.toNat = 2 ^ 2 - 1 := rfl
        rw [h3, Nat.and_two_pow_sub_one_eq_mod]
      by_cases hfold_branch : (start &&& 3#usize) = 3#usize
      · have hmod3 : start.val % 4 = 3 := by
          have := congrArg UScalar.val hfold_branch
          rw [hmod_and] at this; exact this
        obtain ⟨acc2, hfold_run, hfold_el⟩ := pa_base_lane_fold_acc acc1
        obtain ⟨⟨iter2_f, back_f⟩, hiter_f, hfold_run'⟩ := res_bind_eq_ok hfold_run
        obtain ⟨⟨im_f, back_f2⟩, hloop_f, hfold_fin⟩ := res_bind_eq_ok hfold_run'
        have hacc2_eq : back_f (back_f2 im_f) = acc2 := ok_inj_l hfold_fin
        have hinner' := hinner
        dsimp only [signed, z0, z1, z2, z3, u, w, x_, y_, pp, p64, v0, v1, v2, v3] at hinner'
        have hstep_outer : ProverAspis.verifier.candidate.one_tx.base_lane_loop0.body openings circle_pa at_u
            { start := start, «end» := ProverAspis.compact.QUERIES } acc = ok (.cont (iter1, acc2)) := by
          unfold ProverAspis.verifier.candidate.one_tx.base_lane_loop0.body
          rw [hQ]
          simp! only [hnext, hOP, Aeneas.Std.lift, bind_ok, hq_idx, hr0, hr1, hr2, hr3, hc_idx, hinner', hfold_branch, ↓reduceIte,
            hiter_f, hloop_f, hacc2_eq]
        dsimp only at hit1_s
        obtain ⟨acc_out, hrec, hout⟩ := ih iter1.start acc2 (by omega) (by omega)
          (fun b c => by
            rw [hfold_el b c]
            have hfv := (first_base_fold_value ((acc1.val[b.val]'(by simp)).val[c.val]'(by simp))).2.1
            omega)
          (fun b c => by
            rw [hfold_el b c, (first_base_fold_value _).2.2, hinv1 b c, hit1_s])
        refine ⟨acc_out, ?_, hout⟩
        unfold ProverAspis.verifier.candidate.one_tx.base_lane_loop0 at hrec ⊢
        rw [loop_step_b]; dsimp only
        rw [hstep_outer]; simp! only [bind_ok]
        rw [hit1_eq]; exact hrec
      · have hmod_ne3 : start.val % 4 ≠ 3 := by
          intro h3
          apply hfold_branch
          apply UScalar.eq_of_val_eq
          rw [hmod_and, h3]; rfl
        have hinner' := hinner
        dsimp only [signed, z0, z1, z2, z3, u, w, x_, y_, pp, p64, v0, v1, v2, v3] at hinner'
        have hstep_outer : ProverAspis.verifier.candidate.one_tx.base_lane_loop0.body openings circle_pa at_u
            { start := start, «end» := ProverAspis.compact.QUERIES } acc = ok (.cont (iter1, acc1)) := by
          unfold ProverAspis.verifier.candidate.one_tx.base_lane_loop0.body
          rw [hQ]
          simp! only [hnext, hOP, Aeneas.Std.lift, bind_ok, hq_idx, hr0, hr1, hr2, hr3, hc_idx, hinner', hfold_branch, ↓reduceIte]
        dsimp only at hit1_s
        have hmod_next : iter1.start.val % 4 = start.val % 4 + 1 := by omega
        obtain ⟨acc_out, hrec, hout⟩ := ih iter1.start acc1 (by omega) (by omega)
          (fun b c => by
            have h1 := (hpost b c (Nat.zero_le _)).1
            have h2 := hbound b c
            rw [hmod_next]; nlinarith)
          (fun b c => by rw [hit1_s]; exact hinv1 b c)
        refine ⟨acc_out, ?_, hout⟩
        unfold ProverAspis.verifier.candidate.one_tx.base_lane_loop0 at hrec ⊢
        rw [loop_step_b]; dsimp only
        rw [hstep_outer]; simp! only [bind_ok]
        rw [hit1_eq]; exact hrec

theorem pa_base_lane_refines
    (openings : Slice U8)
    (circle_pa : Slice (Array ProverAspis.aspis_core.field.QM31 4#usize))
    (circle_x1 : Slice (Array AspisX1.aspis_core.field.QM31 4#usize))
    (hcx : circle_x1.val = circle_pa.val.map (mapArray trQM31))
    (hlen : 17952 ≤ openings.val.length) (hcircle : 22 ≤ circle_pa.val.length)
    (hcircle_x1 : 22 ≤ circle_x1.val.length)
    (scan : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j (first_base_window_bound openings hlen j)))
    (cc_pa : ∀ j : Fin 22, ∀ k : Fin 4,
      PVQM31.CanonQM31 ((circle_pa.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle)).val[k.val]'(by simp)))
    (lane : Fin 26) :
    ∃ row : Array ProverAspis.aspis_core.field.QM31 4#usize,
      ProverAspis.verifier.candidate.one_tx.base_lane openings circle_pa
        (UScalar.ofNatCore lane.val (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; have := lane.isLt; omega)) = ok row ∧
      ∀ b : Fin 4,
        PVQM31.CanonQM31 (row.val[b.val]'(by simp)) ∧
        AspisRefine.absQM31 (trQM31 (row.val[b.val]'(by simp))) =
          (⟨⟨∑ j ∈ Finset.range 22, firstBaseTerm openings circle_x1 hlen hcircle_x1 j lane b 0,
             ∑ j ∈ Finset.range 22, firstBaseTerm openings circle_x1 hlen hcircle_x1 j lane b 1⟩,
           ⟨∑ j ∈ Finset.range 22, firstBaseTerm openings circle_x1 hlen hcircle_x1 j lane b 2,
             ∑ j ∈ Finset.range 22, firstBaseTerm openings circle_x1 hlen hcircle_x1 j lane b 3⟩⟩ : QM31Exact) := by
  have hat : Usize.wrapping_mul 4#usize
      (UScalar.ofNatCore lane.val (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; have := lane.isLt; omega)) =
      UScalar.ofNatCore (4 * lane.val) (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; have := lane.isLt; omega) := by
    apply UScalar.eq_of_val_eq
    apply geometry_small_mul; change 4 * lane.val < 4294967296; have := lane.isLt; omega
  let acc0 := Array.repeat 4#usize (Array.repeat 4#usize 0#u64)
  obtain ⟨acc1, hloop, hinv⟩ := pa_base_lane_outer_loop openings circle_pa circle_x1 hcx hlen hcircle hcircle_x1
    scan cc_pa lane 22 0#usize acc0 rfl (Nat.zero_le _)
    (fun b c => by rcases b with ⟨bv, hbv⟩; rcases c with ⟨cv, hcv⟩; interval_cases bv <;> interval_cases cv <;> simp [acc0, Array.repeat])
    (fun b c => by rcases b with ⟨bv, hbv⟩; rcases c with ⟨cv, hcv⟩; interval_cases bv <;> interval_cases cv <;> simp [acc0, Array.repeat])
  -- Reduce each of the 4 rows via `M31.reduce_u64`
  have hcl : ∀ (i : Usize) (hi : i.val < 4),
      ∃ q : ProverAspis.aspis_core.field.QM31,
        ProverAspis.verifier.candidate.one_tx.base_lane.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut acc1 i =
          ok (q, acc1) ∧
        PVQM31.CanonQM31 q ∧
        AspisRefine.absQM31 (trQM31 q) =
          (⟨⟨∑ j ∈ Finset.range 22, firstBaseTerm openings circle_x1 hlen hcircle_x1 j lane ⟨i.val, hi⟩ 0,
             ∑ j ∈ Finset.range 22, firstBaseTerm openings circle_x1 hlen hcircle_x1 j lane ⟨i.val, hi⟩ 1⟩,
           ⟨∑ j ∈ Finset.range 22, firstBaseTerm openings circle_x1 hlen hcircle_x1 j lane ⟨i.val, hi⟩ 2,
             ∑ j ∈ Finset.range 22, firstBaseTerm openings circle_x1 hlen hcircle_x1 j lane ⟨i.val, hi⟩ 3⟩⟩ : QM31Exact) := by
    intro i hi
    let row_u := acc1.val[i.val]'(by simp; omega)
    obtain ⟨m0, hm0, cm0, em0⟩ := m31_reduce_u64_refines (row_u.val[0]'(by simp))
    obtain ⟨m1, hm1, cm1, em1⟩ := m31_reduce_u64_refines (row_u.val[1]'(by simp))
    obtain ⟨m2, hm2, cm2, em2⟩ := m31_reduce_u64_refines (row_u.val[2]'(by simp))
    obtain ⟨m3, hm3, cm3, em3⟩ := m31_reduce_u64_refines (row_u.val[3]'(by simp))
    refine ⟨⟨⟨m0, m1⟩, ⟨m2, m3⟩⟩, ?_, ⟨⟨cm0, cm1⟩, ⟨cm2, cm3⟩⟩, ?_⟩
    · unfold ProverAspis.verifier.candidate.one_tx.base_lane.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      have hi_a : Array.index_usize acc1 i = ok row_u := by simp [Array.index_usize, hi, row_u]
      have h0 : Array.index_usize row_u 0#usize = ok (row_u.val[0]'(by simp)) := by simp [Array.index_usize]
      have h1 : Array.index_usize row_u 1#usize = ok (row_u.val[1]'(by simp)) := by simp [Array.index_usize]
      have h2 : Array.index_usize row_u 2#usize = ok (row_u.val[2]'(by simp)) := by simp [Array.index_usize]
      have h3 : Array.index_usize row_u 3#usize = ok (row_u.val[3]'(by simp)) := by simp [Array.index_usize]
      simp only [hi_a, h0, h1, h2, h3, pa_reduce_u64_eq_x1, hm0, hm1, hm2, hm3, bind_ok]
    · apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext
      · change AspisRefine.absM31 m0 = _; rw [em0]; exact hinv ⟨i.val, hi⟩ ⟨0, by decide⟩
      · change AspisRefine.absM31 m1 = _; rw [em1]; exact hinv ⟨i.val, hi⟩ ⟨1, by decide⟩
      · change AspisRefine.absM31 m2 = _; rw [em2]; exact hinv ⟨i.val, hi⟩ ⟨2, by decide⟩
      · change AspisRefine.absM31 m3 = _; rw [em3]; exact hinv ⟨i.val, hi⟩ ⟨3, by decide⟩
  obtain ⟨q0, hq0, cq0, eq0⟩ := hcl 0#usize (by decide)
  obtain ⟨q1, hq1, cq1, eq1⟩ := hcl 1#usize (by decide)
  obtain ⟨q2, hq2, cq2, eq2⟩ := hcl 2#usize (by decide)
  obtain ⟨q3, hq3, cq3, eq3⟩ := hcl 3#usize (by decide)
  let row_res : Array ProverAspis.aspis_core.field.QM31 4#usize := Array.make 4#usize [q0, q1, q2, q3]
  have hfrom_fn : core.array.from_fn 4#usize
      ProverAspis.verifier.candidate.one_tx.base_lane.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 acc1 =
      ok row_res := by
    have hspec := core.array.from_fn.spec_stateless 4#usize
      ProverAspis.verifier.candidate.one_tx.base_lane.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 acc1
      (post := fun j v => (∀ hj : j < 4, v.1 = row_res.val[j]'(by simp; omega)) ∧ v.2 = acc1)
      (by
        intro i hi
        change WP.spec (ProverAspis.verifier.candidate.one_tx.base_lane.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut acc1 i) _
        have hi4 : i.val < 4 := hi
        rcases i with ⟨iv⟩
        have hv : iv.toNat < 4 := hi4
        interval_cases h : iv.toNat
        · have heq : UScalar.mk iv = 0#usize := UScalar.eq_of_val_eq h
          rw [heq, hq0]; apply (WP.spec_ok _).mpr; exact ⟨fun _ => rfl, rfl⟩
        · have heq : UScalar.mk iv = 1#usize := UScalar.eq_of_val_eq h
          rw [heq, hq1]; apply (WP.spec_ok _).mpr; exact ⟨fun _ => rfl, rfl⟩
        · have heq : UScalar.mk iv = 2#usize := UScalar.eq_of_val_eq h
          rw [heq, hq2]; apply (WP.spec_ok _).mpr; exact ⟨fun _ => rfl, rfl⟩
        · have heq : UScalar.mk iv = 3#usize := UScalar.eq_of_val_eq h
          rw [heq, hq3]; apply (WP.spec_ok _).mpr; exact ⟨fun _ => rfl, rfl⟩)
      (by intro i v hv; exact hv.2)
    obtain ⟨arr, harr, hget⟩ := wp_to_ok_l hspec
    have harreq : arr = row_res := by
      apply array_ext
      apply List.ext_getElem
      · simp [row_res, Array.make]
      · intro j hj1 hj2
        have hj4 : j < 4 := by simpa using hj1
        exact (hget j (by simpa using hj4)).1 hj4
    rw [harreq] at harr; exact harr
  refine ⟨row_res, ?_, ?_⟩
  · unfold ProverAspis.verifier.candidate.one_tx.base_lane
    simp only [Aeneas.Std.lift, bind_ok, hat]
    let r0 : core.ops.range.Range Usize := { start := 0#usize, «end» := ProverAspis.compact.QUERIES }
    change Aeneas.Std.bind (ProverAspis.verifier.candidate.one_tx.base_lane_loop0 r0 openings circle_pa acc0 _)
      (fun acc1_ => core.array.from_fn 4#usize ProverAspis.verifier.candidate.one_tx.base_lane.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 acc1_) = _
    dsimp only [r0]
    rw [hloop, bind_ok]; exact hfrom_fn
  · intro b; rcases b with ⟨bv, hbv⟩
    interval_cases bv
    · exact ⟨cq0, eq0⟩
    · exact ⟨cq1, eq1⟩
    · exact ⟨cq2, eq2⟩
    · exact ⟨cq3, eq3⟩

/-! ## Section 4: `fold_sums_loop` ↔ `base_lanes_tight` Main Bridge Theorem -/

private theorem pa_fold_sums_loop_step
    (openings : Slice U8)
    (c_pa : ProverAspis.verifier.candidate.one_tx.Coefficients)
    (circle_x1 : Slice (Array AspisX1.aspis_core.field.QM31 4#usize))
    (hcx : circle_x1.val = c_pa.circle.val.map (mapArray trQM31))
    (hlen : 17952 ≤ openings.val.length) (hcircle : 22 ≤ c_pa.circle.val.length)
    (hcircle_x1 : 22 ≤ circle_x1.val.length)
    (scan : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j (first_base_window_bound openings hlen j)))
    (cc_pa : ∀ j : Fin 22, ∀ k : Fin 4,
      PVQM31.CanonQM31 ((c_pa.circle.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle)).val[k.val]'(by simp)))
    (out_x1 : alloc.vec.Vec (Array AspisX1.aspis_core.field.QM31 4#usize))
    (hout_len : out_x1.val.length = 26)
    (hout_spec : ∀ a : Fin 26, ∀ b : Fin 4,
      AspisRefine.CanonQM31 (firstBaseOutputAt out_x1 a b) ∧
      AspisRefine.absQM31 (firstBaseOutputAt out_x1 a b) =
        (⟨⟨∑ j ∈ Finset.range 22, firstBaseTerm openings circle_x1 hlen hcircle_x1 j a b 0,
           ∑ j ∈ Finset.range 22, firstBaseTerm openings circle_x1 hlen hcircle_x1 j a b 1⟩,
         ⟨∑ j ∈ Finset.range 22, firstBaseTerm openings circle_x1 hlen hcircle_x1 j a b 2,
           ∑ j ∈ Finset.range 22, firstBaseTerm openings circle_x1 hlen hcircle_x1 j a b 3⟩⟩ : QM31Exact)) :
    ∀ (rem : ℕ) (start : Usize) (h : Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 26#usize),
      26 - start.val = rem → start.val ≤ 26 →
      (∀ a : Fin 26, a.val < start.val →
        (∀ b : Fin 4, PVQM31.CanonQM31 ((h.val[a.val]'(by simp)).val[b.val]'(by simp))) ∧
        mapArray trQM31 (h.val[a.val]'(by simp)) = out_x1.val[a.val]'(by omega)) →
      ∃ h_out : Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 26#usize,
        ProverAspis.verifier.candidate.one_tx.fold_sums_loop
          { start := start, «end» := 26#usize } openings c_pa h = ok (c_pa, h_out) ∧
        HasCanon.canon h_out ∧
        out_x1.val = h_out.val.map (mapArray trQM31) := by
  intro rem
  induction rem with
  | zero =>
      intro start h hrem hle hinv
      have hs26 : start.val = 26 := by omega
      have hnone := AspisRefine.Parser.range_next_none { start := start, «end» := 26#usize } (by simp [hs26])
      refine ⟨h, ?_, ?_, ?_⟩
      · unfold ProverAspis.verifier.candidate.one_tx.fold_sums_loop
        rw [loop_step_b]
        simp! [ProverAspis.verifier.candidate.one_tx.fold_sums_loop.body, hnone]
      · intro row hrow
        obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hrow
        have ha26 : a < 26 := by simpa using ha
        intro q hq
        obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hq
        have hb4 : b < 4 := by simpa using hb
        exact (hinv ⟨a, ha26⟩ (by omega)).1 ⟨b, hb4⟩
      · apply List.ext_getElem
        · simp [hout_len]
        · intro j hj1 hj2
          have hj26 : j < 26 := by omega
          simp only [List.getElem_map]
          exact ((hinv ⟨j, hj26⟩ (by omega)).2).symm
  | succ rem ih =>
      intro start h hrem hle hinv
      have hlt : start.val < 26 := by omega
      let a0 : Fin 26 := ⟨start.val, hlt⟩
      obtain ⟨iter1, hnext, hit1_s, hit1_e⟩ :=
        AspisRefine.Parser.range_next_some { start := start, «end» := 26#usize } (by simpa using hlt)
      have hit1_eq : iter1 = { start := iter1.start, «end» := 26#usize } := by
        rcases iter1 with ⟨s1, e1⟩; dsimp only at hit1_e; subst hit1_e; rfl
      have hstart_eq : UScalar.ofNatCore a0.val (by have := PlatformWord.two_pow_32_le_two_pow_usize_numBits; have := a0.isLt; omega) = start :=
        UScalar.eq_of_val_eq rfl
      have hderef_pa : (alloc.vec.Vec.deref c_pa.circle).val = c_pa.circle.val := by
        unfold alloc.vec.Vec.deref; exact Slice.from_val _ _
      obtain ⟨row, hrow_pa, hrow_spec⟩ :=
        pa_base_lane_refines openings (alloc.vec.Vec.deref c_pa.circle) circle_x1
          (by rw [hderef_pa]; exact hcx) hlen (by rw [hderef_pa]; exact hcircle) hcircle_x1
          scan (fun j k => by simpa [hderef_pa] using cc_pa j k) a0
      rw [hstart_eq] at hrow_pa
      have hrow_eq_out : mapArray trQM31 row = out_x1.val[a0.val]'(by omega) := by
        apply array_ext
        apply List.ext_getElem
        · simp
        · intro bv hbv1 hbv2
          have hbv4 : bv < 4 := by simpa using hbv1
          let b : Fin 4 := ⟨bv, hbv4⟩
          have ⟨hc_pa, habs_pa⟩ := hrow_spec b
          have ⟨hc_x1, habs_x1⟩ := hout_spec a0 b
          have hout_at : firstBaseOutputAt out_x1 a0 b = (out_x1.val[a0.val]'(by omega)).val[b.val]'(by simp) := by
            unfold firstBaseOutputAt
            have h1 : out_x1.val.getD a0.val (Array.repeat 4#usize AspisX1.aspis_core.field.QM31.ZERO) =
                out_x1.val[a0.val]'(by omega) := List.getD_eq_getElem _ _ (by omega)
            rw [h1]
            exact List.getD_eq_getElem _ _ (by simp)
          rw [hout_at] at hc_x1 habs_x1
          have heq := canonQM31_eq_of_absQM31_eq (canonQM31_tr _ hc_pa) hc_x1 (habs_pa.trans habs_x1.symm)
          simpa [mapArray_val, b, List.getElem_map] using heq
      have hupd : Array.update h start row = ok (h.set start row) := array_update_ok h start row hlt
      have hstep : ProverAspis.verifier.candidate.one_tx.fold_sums_loop.body openings c_pa
          { start := start, «end» := 26#usize } h = ok (.cont (iter1, h.set start row)) := by
        unfold ProverAspis.verifier.candidate.one_tx.fold_sums_loop.body
        simp! only [hnext, bind_ok, hrow_pa, hupd]
      dsimp only at hit1_s
      obtain ⟨h_out, hrec, hcanon, hmap_eq⟩ := ih iter1.start (h.set start row) (by omega) (by omega)
        (fun a ha => by
          by_cases haeq : a.val = start.val
          · have hae : a = a0 := Fin.ext haeq
            subst hae
            simp only [Array.set_val_eq, List.getElem_set_self, a0]
            exact ⟨fun b => (hrow_spec b).1, hrow_eq_out⟩
          · have hne : start.val ≠ a.val := fun h => haeq h.symm
            simpa [Array.set_val_eq, List.getElem_set_ne hne] using hinv a (by omega))
      refine ⟨h_out, ?_, hcanon, hmap_eq⟩
      unfold ProverAspis.verifier.candidate.one_tx.fold_sums_loop at hrec ⊢
      rw [loop_step_b]; dsimp only
      rw [hstep]; simp! only [bind_ok]
      rw [hit1_eq]; exact hrec

theorem pa_fold_sums_loop_eq_x1_base_lanes_tight
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallX1 : SmallTryReserveOkX1)
    (openings : Slice U8)
    (geometry : ProverAspis.verifier.QueryGeometry)
    (c_pa : ProverAspis.verifier.candidate.one_tx.Coefficients)
    (c_x1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Coefficients)
    (hrel : CoeffsRel geometry c_pa c_x1)
    (hlen : 17952 ≤ openings.val.length)
    (scan : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j (first_base_window_bound openings hlen j)))
    (h0 : Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 26#usize)
    (c_pa' : ProverAspis.verifier.candidate.one_tx.Coefficients)
    (h1 : Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 26#usize)
    (hpa : ProverAspis.verifier.candidate.one_tx.fold_sums_loop
      { start := 0#usize, «end» := 26#usize } openings c_pa h0 = ok (c_pa', h1)) :
    c_pa' = c_pa ∧
    HasCanon.canon h1 ∧
    ∃ out : alloc.vec.Vec (Array AspisX1.aspis_core.field.QM31 4#usize),
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight openings
        (alloc.vec.Vec.deref c_x1.circle) = ok (.Ok out) ∧
      (alloc.vec.Vec.deref out) = HasTr.tr (Array.to_slice h1) := by
  have hcircle_pa : 22 ≤ c_pa.circle.val.length := by have := hrel.1; omega
  have hderef_x1 : (alloc.vec.Vec.deref c_x1.circle).val = c_x1.circle.val := by
    unfold alloc.vec.Vec.deref; exact Slice.from_val _ _
  have hcircle_x1 : 22 ≤ (alloc.vec.Vec.deref c_x1.circle).val.length := by
    rw [hderef_x1, hrel.2.2.2.1, List.length_map]; exact hcircle_pa
  have cc_pa : ∀ j : Fin 22, ∀ k : Fin 4,
      PVQM31.CanonQM31 ((c_pa.circle.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle_pa)).val[k.val]'(by simp)) := by
    intro j k
    have hj := hrel.2.2.2.2.2.2 j (by have := hrel.1; omega) (by have := hrel.2.1; omega)
      (by have := hrel.2.2.1; omega) (by have := hrel.2.2.2.2.2.1; omega)
    exact hj.1 k
  have cc_x1 : ∀ j : Fin 22, ∀ k : Fin 4,
      AspisRefine.CanonQM31 (((alloc.vec.Vec.deref c_x1.circle).val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle_x1)).val[k.val]'(by simp)) := by
    intro j k
    have heq : (alloc.vec.Vec.deref c_x1.circle).val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle_x1) =
        mapArray trQM31 (c_pa.circle.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle_pa)) := by
      simp [hderef_x1, hrel.2.2.2.1]
    rw [heq]
    simpa [mapArray_val] using canonQM31_tr _ (cc_pa j k)
  obtain ⟨out, htight, hout_len, hout_spec⟩ :=
    x1_base_lanes_tight_exists hResX1 hSmallX1 openings (alloc.vec.Vec.deref c_x1.circle)
      hlen hcircle_x1 scan cc_x1
  obtain ⟨h_out, hloop_ok, hcanon, hmap_eq⟩ :=
    pa_fold_sums_loop_step openings c_pa (alloc.vec.Vec.deref c_x1.circle)
      (by rw [hderef_x1]; exact hrel.2.2.2.1)
      hlen hcircle_pa hcircle_x1 scan cc_pa out hout_len hout_spec
      26 0#usize h0 rfl (Nat.zero_le _) (fun a ha => by simp at ha)
  have hpair := ok_inj_l (hpa.symm.trans hloop_ok)
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  refine ⟨rfl, hcanon, out, htight, ?_⟩
  apply slice_ext
  have hderef_out : (alloc.vec.Vec.deref out).val = out.val := by
    unfold alloc.vec.Vec.deref; exact Slice.from_val _ _
  rw [hderef_out]
  change out.val = (mapSlice (mapArray trQM31) (Array.to_slice h1)).val
  rw [mapSlice_val]
  unfold Array.to_slice; rw [Slice.from_val]
  exact hmap_eq

/-! ## Section 5: 0-Diff `extension_lane` Bridge (`LiftOk`) -/

private theorem pa_scanned_k_lift (q : Array U8 608#usize) (at_u : Usize) :
    ProverAspis.verifier.candidate.one_tx.scanned_k q at_u =
      ProverAspis.verifier.candidate.one_tx.scanned_k q at_u ∧
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k q at_u =
      mapRes trQM31 (ProverAspis.verifier.candidate.one_tx.scanned_k q at_u) := by
  refine ⟨rfl, ?_⟩
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k
    ProverAspis.verifier.candidate.one_tx.scanned_k
  have hcl : ∀ off : Usize,
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k.closure.Insts.CoreOpsFunctionFnTupleUsizeM31.call q off =
      ProverAspis.verifier.candidate.one_tx.scanned_k.closure.Insts.CoreOpsFunctionFnTupleUsizeM31.call q off := by
    intro off
    unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k.closure.Insts.CoreOpsFunctionFnTupleUsizeM31.call
      ProverAspis.verifier.candidate.one_tx.scanned_k.closure.Insts.CoreOpsFunctionFnTupleUsizeM31.call
    rfl
  simp only [hcl, Aeneas.Std.lift, bind_ok, mapRes_bind]
  congr 1; funext m; congr 1; funext m1; congr 1; funext m2; congr 1; funext m3
  simp only [mapRes_ok]; rfl

private theorem pa_kby_value_canon_lift (d : ProverAspis.fast_pairing.KbyKDot) :
    LiftOk (ProverAspis.fast_pairing.KbyKDot.value d)
           (AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.value (HasTr.tr d)) := by
  intro q hq
  refine ⟨by
    change AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.value (trKbyKDot d) = ok (trQM31 q)
    rw [pa_kby_value_eq_x1, hq, mapRes_ok], ?_⟩
  unfold ProverAspis.fast_pairing.KbyKDot.value
    ProverAspis.fast_pairing.canonical.Dot.value at hq
  obtain ⟨limbs, hlimbs, hq⟩ := res_bind_eq_ok hq
  unfold ProverAspis.fast_pairing.qm31_of ProverAspis.fast_pairing.canonical.Q.limbs at hq
  obtain ⟨a, ha, hq⟩ := res_bind_eq_ok hq
  obtain ⟨a1, ha1, hq⟩ := res_bind_eq_ok hq
  obtain ⟨b, hb, hq⟩ := res_bind_eq_ok hq
  obtain ⟨c, hc, hq⟩ := res_bind_eq_ok hq
  obtain ⟨d0, hd0, hq⟩ := res_bind_eq_ok hq
  cases ok_inj_l hq
  have hred : ∀ x r, ProverAspis.fast_pairing.canonical.reduce x = ok r → PVQM31.CanonM31 r := by
    intro x r hr
    unfold ProverAspis.fast_pairing.canonical.reduce at hr
    set p64 : U64 := core.convert.num.FromU64U32.from ProverAspis.fast_pairing.canonical.P
    have hP : p64.val = 2147483647 := by
      unfold p64 ProverAspis.fast_pairing.canonical.P; decide
    simp only [Aeneas.Std.lift, bind_ok] at hr
    have hand_le : ∀ z : U64, (z &&& p64).val ≤ 2147483647 := fun z => by
      change (z.bv &&& p64.bv).toNat ≤ 2147483647
      rw [BitVec.toNat_and, show p64.bv.toNat = 2 ^ 31 - 1 from hP, Nat.and_two_pow_sub_one_eq_mod]
      have := Nat.mod_lt z.bv.toNat (by decide : 0 < 2 ^ 31); omega
    have hshr : ∀ z : U64, (U64.wrapping_shr z 31#u32).val = z.val / 2 ^ 31 := fun z => by
      change (BitVec.ushiftRight z.bv (31 % 64)).toNat = z.bv.toNat / 2 ^ 31
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hadd : ∀ u v : U64, u.val + v.val < 2 ^ 64 → (U64.wrapping_add u v).val = u.val + v.val := fun u v h => by
      change (u.bv + v.bv).toNat = _; rw [BitVec.toNat_add]; change (u.val + v.val) % 2 ^ 64 = _; rw [Nat.mod_eq_of_lt h]
    have hx_lt : x.val < 2 ^ 64 := x.bv.isLt
    set x1 := U64.wrapping_add (x &&& p64) (U64.wrapping_shr x 31#u32)
    have hx1 : x1.val ≤ 2147483647 + 2 ^ 33 := by
      have := hand_le x; have := hshr x; rw [hadd _ _ (by omega)]; omega
    set x2 := U64.wrapping_add (x1 &&& p64) (U64.wrapping_shr x1 31#u32)
    have hx2 : x2.val < 2 * 2147483647 := by
      have := hand_le x1; have := hshr x1; rw [hadd _ _ (by omega)]; omega
    split at hr
    · rename_i hge
      cases ok_inj_l hr
      have hge' : 2147483647 ≤ x2.val := by have : p64.val ≤ x2.val := hge; omega
      have hsub : (U64.wrapping_sub x2 p64).val = x2.val - 2147483647 := by
        change (x2.bv - p64.bv).toNat = _; rw [BitVec.toNat_sub_of_le (by change p64.val ≤ x2.val; omega)]; change x2.val - p64.val = _; rw [hP]
      change ((UScalar.cast UScalarTy.U32 (U64.wrapping_sub x2 p64)).bv).toNat < 2147483647
      have hcast_eq : (UScalar.cast UScalarTy.U32 (U64.wrapping_sub x2 p64)).bv.toNat =
          (U64.wrapping_sub x2 p64).val % 2 ^ 32 := BitVec.toNat_setWidth _ _
      rw [hcast_eq, Nat.mod_eq_of_lt (by omega)]; omega
    · rename_i hlt
      cases ok_inj_l hr
      have hlt' : x2.val < 2147483647 := by have : ¬ (p64.val ≤ x2.val) := hlt; omega
      change ((UScalar.cast UScalarTy.U32 x2).bv).toNat < 2147483647
      have hcast_eq : (UScalar.cast UScalarTy.U32 x2).bv.toNat = x2.val % 2 ^ 32 :=
        BitVec.toNat_setWidth _ _
      rw [hcast_eq, Nat.mod_eq_of_lt (by omega)]; exact hlt'
  obtain ⟨s0, _, hlimbs⟩ := res_bind_eq_ok hlimbs
  obtain ⟨r0, hr0, hlimbs⟩ := res_bind_eq_ok hlimbs
  obtain ⟨s1, _, hlimbs⟩ := res_bind_eq_ok hlimbs
  obtain ⟨r1, hr1, hlimbs⟩ := res_bind_eq_ok hlimbs
  obtain ⟨s2, _, hlimbs⟩ := res_bind_eq_ok hlimbs
  obtain ⟨r2, hr2, hlimbs⟩ := res_bind_eq_ok hlimbs
  obtain ⟨s3, _, hlimbs⟩ := res_bind_eq_ok hlimbs
  obtain ⟨r3, hr3, hlimbs⟩ := res_bind_eq_ok hlimbs
  cases ok_inj_l hlimbs
  cases ok_inj_l ha
  have e0 : a1 = r0 := (ok_inj_l (by simpa [Array.index_usize, Array.make] using ha1)).symm
  have e1 : b = r1 := (ok_inj_l (by simpa [Array.index_usize, Array.make] using hb)).symm
  have e2 : c = r2 := (ok_inj_l (by simpa [Array.index_usize, Array.make] using hc)).symm
  have e3 : d0 = r3 := (ok_inj_l (by simpa [Array.index_usize, Array.make] using hd0)).symm
  subst e0; subst e1; subst e2; subst e3
  exact ⟨⟨hred _ _ hr0, hred _ _ hr1⟩, ⟨hred _ _ hr2, hred _ _ hr3⟩⟩

theorem pa_extension_lane_lift
    (openings : Slice U8)
    (circle : Slice (Array ProverAspis.aspis_core.field.QM31 4#usize))
    (which : Usize) (hcircle : HasCanon.canon circle) :
    LiftOk (ProverAspis.verifier.candidate.one_tx.extension_lane openings circle which)
           (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane openings (HasTr.tr circle) which) := by
  unfold ProverAspis.verifier.candidate.one_tx.extension_lane
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane
  apply LiftOkWith.bind pa_kby_new_lift; intro kk _
  rw [← eq_compact_QUERIES]
  unfold ProverAspis.verifier.candidate.one_tx.extension_lane_loop
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane_loop
  apply LiftOk.loop
  · intro ⟨iter, dots⟩ _
    unfold ProverAspis.verifier.candidate.one_tx.extension_lane_loop.body
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane_loop.body
    apply LiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none =>
        apply LiftOkWith.bind (LiftOk.array_index_usize dots 0#usize (fun _ _ => trivial)); intro kk0 _
        apply LiftOkWith.bind (pa_kby_value_canon_lift kk0); intro q0 hq0
        apply LiftOkWith.bind (LiftOk.array_index_usize dots 1#usize (fun _ _ => trivial)); intro kk1 _
        apply LiftOkWith.bind (pa_kby_value_canon_lift kk1); intro q1 hq1
        apply LiftOkWith.bind (LiftOk.array_index_usize dots 2#usize (fun _ _ => trivial)); intro kk2 _
        apply LiftOkWith.bind (pa_kby_value_canon_lift kk2); intro q2 hq2
        apply LiftOkWith.bind (LiftOk.array_index_usize dots 3#usize (fun _ _ => trivial)); intro kk3 _
        apply LiftOkWith.bind (pa_kby_value_canon_lift kk3); intro q3 hq3
        intro res hres
        cases ok_inj_l hres
        refine ⟨rfl, ?_⟩
        intro x hx
        change x ∈ [q0, q1, q2, q3] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
    | some i =>
        rw [← eq_compact_OPENING]
        apply LiftOkWith.bind_eq; intro i1
        simp only [Aeneas.Std.lift, bind_ok]
        apply LiftOkWith.bind_eq; intro s
        apply LiftOkWith.bind_eq; intro r
        cases r with
        | Err e =>
            intro res hres
            simp! [core.result.Result.map_err,
              ProverAspis.verifier.candidate.one_tx.extension_lane.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hres
            subst hres
            exact ⟨by simp! [HasTr.tr, mapCF2, mapCoreResult, trError, core.result.Result.map_err,
              AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from], trivial⟩
        | Ok val =>
            simp! only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            have hcl1 : ∀ s_u : Usize,
                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsize.call which s_u =
                ProverAspis.verifier.candidate.one_tx.extension_lane.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsize.call which s_u := by
              intro s_u; rfl
            simp only [hcl1]
            apply LiftOkWith.bind_eq; intro i5
            apply LiftOkWith.bind (liftOk_of_mapRes (pa_scanned_k_lift val i5).2); intro v0 _
            apply LiftOkWith.bind_eq; intro i6
            apply LiftOkWith.bind (liftOk_of_mapRes (pa_scanned_k_lift val i6).2); intro v1 _
            apply LiftOkWith.bind_eq; intro i7
            apply LiftOkWith.bind (liftOk_of_mapRes (pa_scanned_k_lift val i7).2); intro v2 _
            apply LiftOkWith.bind_eq; intro i8
            apply LiftOkWith.bind (liftOk_of_mapRes (pa_scanned_k_lift val i8).2); intro v3 _
            apply LiftOkWith.bind (liftOk_of_mapRes (pa_qm31_add_eq_x1 v0 v1)); intro u _
            apply LiftOkWith.bind (liftOk_of_mapRes (pa_qm31_add_eq_x1 v2 v3)); intro w _
            apply LiftOkWith.bind (liftOk_of_mapRes (pa_qm31_sub_eq_x1 v0 v1)); intro x _
            apply LiftOkWith.bind (liftOk_of_mapRes (pa_qm31_sub_eq_x1 v3 v2)); intro y _
            apply LiftOkWith.bind (liftOk_of_mapRes (pa_qm31_add_eq_x1 u w)); intro q _
            apply LiftOkWith.bind (liftOk_of_mapRes (pa_qm31_add_eq_x1 x y)); intro q1 _
            apply LiftOkWith.bind (liftOk_of_mapRes (pa_qm31_sub_eq_x1 u w)); intro q2 _
            apply LiftOkWith.bind (liftOk_of_mapRes (pa_qm31_sub_eq_x1 x y)); intro q3 _
            apply LiftOkWith.bind (LiftOk.slice_index_usize circle i hcircle); intro a ha
            -- `push_k4` doesn't need `hs` for `pa_kby_push_lift` (unconditional); lift directly!
            have hpk4 : LiftOk (ProverAspis.verifier.candidate.one_tx.push_k4 dots a (Array.make 4#usize [q, q1, q2, q3]))
                (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4 (HasTr.tr dots) (HasTr.tr a)
                  (HasTr.tr (Array.make 4#usize [q, q1, q2, q3]))) := by
              unfold ProverAspis.verifier.candidate.one_tx.push_k4
                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4
                ProverAspis.verifier.candidate.one_tx.push_k4_loop
                AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4_loop
              apply LiftOk.loop
              · intro ⟨itk, ds⟩ _
                unfold ProverAspis.verifier.candidate.one_tx.push_k4_loop.body
                  AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.push_k4_loop.body
                apply LiftOkWith.bind_eq; intro ⟨ok_, itk1⟩
                cases ok_ with
                | none => exact LiftOkWith.ok ⟨trivial, fun _ _ => trivial⟩
                | some k =>
                    apply LiftOk.array_index_mut_usize ds k (fun _ _ => trivial)
                    intro kkd b1 b2 _ hback
                    apply LiftOkWith.bind (LiftOk.array_index_usize a k ha); intro qa _
                    have hidx_s : Array.index_usize (HasTr.tr (Array.make 4#usize [q, q1, q2, q3])) k =
                        mapRes trQM31 (Array.index_usize (Array.make 4#usize [q, q1, q2, q3]) k) := by
                      change Array.index_usize (mapArray trQM31 (Array.make 4#usize [q, q1, q2, q3])) k = _
                      unfold Array.index_usize
                      cases hget : (Array.make 4#usize [q, q1, q2, q3]).val[k.val]? with
                      | none =>
                          have h2 : (mapArray trQM31 (Array.make 4#usize [q, q1, q2, q3]))[k]? = none := by
                            change (mapArray trQM31 (Array.make 4#usize [q, q1, q2, q3])).val[k.val]? = none
                            rw [mapArray_val, List.getElem?_map, hget]; rfl
                          rw [h2]; simp [mapRes]
                      | some xv =>
                          have h2 : (mapArray trQM31 (Array.make 4#usize [q, q1, q2, q3]))[k]? = some (trQM31 xv) := by
                            change (mapArray trQM31 (Array.make 4#usize [q, q1, q2, q3])).val[k.val]? = some (trQM31 xv)
                            rw [mapArray_val, List.getElem?_map, hget]; rfl
                          rw [h2]; simp [mapRes]
                    apply LiftOkWith.bind (liftOk_of_mapRes hidx_s)
                    intro qs _
                    apply LiftOkWith.bind (pa_kby_push_lift kkd qa qs); intro ⟨rk, kkd1⟩ _
                    obtain ⟨hb_eq, hb_c⟩ := hback kkd1 trivial
                    cases rk with
                    | Ok _ =>
                        intro res hres; cases ok_inj_l hres
                        exact ⟨by simp [HasTr.tr, mapCF2, mapCoreResult]; exact hb_eq.symm, trivial, hb_c⟩
                    | Err _ =>
                        intro res hres; cases ok_inj_l hres
                        exact ⟨by simp [HasTr.tr, mapCF2, mapCoreResult, trError]; exact hb_eq.symm, trivial, hb_c⟩
              · exact ⟨trivial, fun _ _ => trivial⟩
            apply LiftOkWith.bind hpk4; intro ⟨r2, dots1⟩ _
            cases r2 with
            | Ok _ =>
                intro res hres
                simp! [core.result.Result.Insts.CoreOpsTry.branch] at hres; subst hres
                exact ⟨by simp! [HasTr.tr, mapCF2, mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch],
                  trivial, fun _ _ => trivial⟩
            | Err _ =>
                intro res hres
                simp! [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from] at hres; subst hres
                exact ⟨by simp! [HasTr.tr, mapCF2, mapCoreResult, trError, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from], trivial⟩
  · exact ⟨trivial, fun _ _ => trivial⟩

#print axioms x1_base_lanes_tight_exists
#print axioms pa_base_lane_refines
#print axioms pa_fold_sums_loop_eq_x1_base_lanes_tight
#print axioms pa_extension_lane_lift

end CpLink.VerifyBridge
end
