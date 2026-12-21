import model5.PrepDotFG

/-!
# Unconditional PIN-3 Copy-Helper Refinement (`Faerie.LocalSteps` Discharged)

Proves `localSteps_proved : Faerie.LocalSteps a` directly against the frozen
`V2-PIN-3` Aeneas prover translation `FGProver.Funs` (`AspisV2Prover/Funs.lean`,
SHA-256 `54792cd6`), discharging the `Faerie.LocalSteps` scope condition from
`REFEREE-MODEL4.md` §3.2:
1. `powers_init_refines`: `build_copy_helper_f5w24_loop0` computes `powers[k] = λ^(k+1)`
   for `k < 24` with canonical limbs;
2. `recipient_salt_offsets_24_refines`: `recipient_salt_offsets_24` computes the head
   (`k = 0..3`) and tail (`k = 4..9`) linear combinations of `RECIPIENT_SALT_OFFSET_24`
   matching `Payment.Pin3.offset` on links `135` and `136`;
3. `slice_sum_refines`: `build_copy_helper_f5w24.slice_sum` sums `λ^(k+1) * cell(row, start+k)`;
4. `link_weight_24_refines`: `link_weight_24` matches `Payment.Pin3.enabled`;
5. `copy_links_24_match`: all `139` entries of `COPY_LINKS_24` match `Payment.Pin3.edges`
   (rows, tags, weights, levels, pattern codes, and `p_row, c_row < 1024`);
6. `localSteps_proved`: one step of `build_copy_helper_f5w24_loop1.body` updates the
   canonical `1,024`-entry `Quintic` accumulator identically to `Faerie.increment`
   for all `16` patterns (`0..15`) and all challenges `(λ, χ)` including poles.

Zero `sorry`, zero `native_decide`, zero external axioms (standard Lean axioms only).
-/

namespace V2Model.Model5.HelperRefine
open Aeneas Aeneas.Std FGProver V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.Helper3 V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open FGProver.aspis_core.field FGProver.aspis_core.field.quintic
open FGProver.aspis_statement.pool_v1.f5w24_copy
open FGProver.aspis_statement.poseidon24
open V2Model.Faerie V2Model.Model5.FGArith
open scoped V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option autoImplicit false

private theorem len_10 {T : Type} (a : Array T 10#usize) : a.val.length = 10 := a.property
private theorem len_24 {T : Type} (a : Array T 24#usize) : a.val.length = 24 := a.property
private theorem len_139 {T : Type} (a : Array T 139#usize) : a.val.length = 139 := a.property
private theorem len_1024 {T : Type} (a : Array T 1024#usize) : a.val.length = 1024 := a.property

private theorem usize_lt_pow (n : ℕ) (h : n ≤ 2048) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : (2048 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  omega

private theorem array_index_get {T : Type} {n : Usize} (a : Array T n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = Result.ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.index_usize, List.getElem?_eq_getElem hlen]

private theorem array_update_set {T : Type} {n : Usize} (a : Array T n) (i : Usize) (v : T)
    (hi : i.val < n.val) :
    ∃ a', Array.update a i v = Result.ok a' ∧ a'.val = a.val.set i.val v := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  refine ⟨Aeneas.Std.Array.set a i v, ?_, by simp⟩
  simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hlen]

private theorem vec_index_get {T : Type} (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i =
      Result.ok (v.val[i.val]'hi) := by
  unfold alloc.vec.Vec.index
  change (match v.val[i.val]? with | none => Result.fail Error.arrayOutOfBounds | some x => Result.ok x) = _
  rw [List.getElem?_eq_getElem hi]

private theorem usize_wrapping_add_lt (i j : Usize) (h : i.val + j.val ≤ 2048) :
    (Usize.wrapping_add i j).val = i.val + j.val := by
  rw [Usize.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt (usize_lt_pow (i.val + j.val) h)

private theorem usize_wrapping_sub_le (i j : Usize) (h : j.val ≤ i.val) (hi : i.val ≤ 2048) :
    (Usize.wrapping_sub i j).val = i.val - j.val := by
  rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
  have hsz := usize_lt_pow 2048 (le_refl _)
  have he : i.val + (2 ^ UScalarTy.Usize.numBits - j.val) =
      (i.val - j.val) + 2 ^ UScalarTy.Usize.numBits := by omega
  rw [he, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-! ### Step 1: Power table `build_copy_helper_f5w24_loop0` -/

def PowersSpec (powers : Array Quintic 24#usize) (l : F) : Prop :=
  ∀ k : ℕ, (hk : k < 24) →
    let q := powers.val[k]'(by rw [len_24]; exact hk)
    CanonF q ∧ absF q = l ^ (k + 1)

theorem powers_loop_refines (lambda : Quintic) (hlam : CanonF lambda)
    (i : Usize) (hi : i.val ≤ 24)
    (powers : Array Quintic 24#usize) (pcur : Quintic)
    (hpcur_c : CanonF pcur) (hpcur_v : absF pcur = (absF lambda) ^ (i.val + 1))
    (hprev : ∀ k : ℕ, (hk : k < i.val) →
      let q := powers.val[k]'(by rw [len_24]; omega)
      CanonF q ∧ absF q = (absF lambda) ^ (k + 1)) :
    ∃ powers1,
      build_copy_helper_f5w24_loop0 lambda powers pcur i = Result.ok powers1 ∧
      PowersSpec powers1 (absF lambda) := by
  generalize hrem : 24 - i.val = rem
  induction rem generalizing i powers pcur with
  | zero =>
    have hge : ¬ i < 24#usize := by
      change ¬ i.val < (24#usize).val
      simp only [UScalar.ofNatCore_val_eq]; omega
    refine ⟨powers, ?_, fun k hk => hprev k (by omega)⟩
    have hbody : build_copy_helper_f5w24_loop0.body lambda powers pcur i =
        Result.ok (ControlFlow.done powers) := by
      unfold build_copy_helper_f5w24_loop0.body
      rw [ite_eq_right hge]
    unfold build_copy_helper_f5w24_loop0
    rw [loop]; dsimp only; rw [hbody, bind_ok]
  | succ rem ih =>
    have hlt : i < 24#usize := by
      change i.val < (24#usize).val
      simp only [UScalar.ofNatCore_val_eq]; omega
    have hlt_val : i.val < 24 := by
      have := hlt; change i.val < (24#usize).val at this
      simp only [UScalar.ofNatCore_val_eq] at this; exact this
    obtain ⟨a, ha, haval⟩ := array_update_set powers i pcur hlt_val
    obtain ⟨p1, hp1, hp1_c, hp1_v⟩ := f_mul pcur lambda hpcur_c hlam
    let i1 := Usize.wrapping_add i 1#usize
    have hi1 : i1.val = i.val + 1 := usize_wrapping_add_lt i 1#usize (by
      simp only [UScalar.ofNatCore_val_eq]; omega)
    have hbody : build_copy_helper_f5w24_loop0.body lambda powers pcur i =
        Result.ok (ControlFlow.cont (a, p1, i1)) := by
      unfold build_copy_helper_f5w24_loop0.body
      rw [ite_eq_left hlt, ha, bind_ok, hp1, bind_ok, bind_lift]
    have hprev' : ∀ k : ℕ, (hk : k < i1.val) →
        let q := a.val[k]'(by rw [len_24]; omega)
        CanonF q ∧ absF q = (absF lambda) ^ (k + 1) := by
      intro k hk
      dsimp only
      have hlen : k < a.val.length := by rw [len_24]; omega
      have heq : a.val[k]'hlen = (powers.val.set i.val pcur)[k]'(by rw [← haval]; exact hlen) := by
        simp [haval]
      rw [heq]
      by_cases hki : k = i.val
      · subst hki
        rw [List.getElem_set_self]
        exact ⟨hpcur_c, hpcur_v⟩
      · rw [List.getElem_set_ne (Ne.symm hki)]
        exact hprev k (by omega)
    have hp1_v' : absF p1 = (absF lambda) ^ (i1.val + 1) := by
      rw [hp1_v, hpcur_v, hi1]; ring
    obtain ⟨powers1, hres, hspec⟩ := ih i1 (by omega) a p1 hp1_c hp1_v' hprev' (by omega)
    refine ⟨powers1, ?_, hspec⟩
    unfold build_copy_helper_f5w24_loop0
    rw [loop]; dsimp only; rw [hbody, bind_ok]
    exact hres

theorem powers_init_refines (lambda : Quintic) (hlam : CanonF lambda) :
    ∃ p, build_copy_helper_f5w24_loop0 lambda (Array.repeat 24#usize Quintic.ZERO) lambda 0#usize =
        Result.ok p ∧
      PowersSpec p (absF lambda) :=
  powers_loop_refines lambda hlam 0#usize (by decide) (Array.repeat 24#usize Quintic.ZERO)
    lambda hlam (by simp) (fun k hk => by simp at hk)

/-! ### Step 2: `recipient_salt_offsets_24` refinement -/

def headOffsetVal (l : F) : F :=
  ∑ k ∈ Finset.range 4, l ^ (k + 1) * algebraMap M F (V2Model.recipientSaltOffset24 ⟨k % 10, by omega⟩)

def tailOffsetVal (l : F) : F :=
  ∑ k ∈ Finset.range 6, l ^ (k + 1) * algebraMap M F (V2Model.recipientSaltOffset24 ⟨(4 + k) % 10, by omega⟩)

private theorem rso_val_eq :
    ∀ k : Fin 10,
      (RECIPIENT_SALT_OFFSET_24.val[k.val]'(by rw [len_10]; exact k.isLt)).val < 2147483647 ∧
      (RECIPIENT_SALT_OFFSET_24.val[k.val]'(by rw [len_10]; exact k.isLt)).val =
        (V2Model.recipientSaltOffset24 k).val := by
  unfold RECIPIENT_SALT_OFFSET_24 V2Model.recipientSaltOffset24
  decide

private theorem rso_entry_spec (k : Fin 10) :
    let m := RECIPIENT_SALT_OFFSET_24.val[k.val]'(by rw [len_10]; exact k.isLt)
    CanonM31 m ∧ absM31 m = V2Model.recipientSaltOffset24 k := by
  obtain ⟨hlt, heq⟩ := rso_val_eq k
  refine ⟨hlt, ?_⟩
  unfold absM31
  rw [heq, ZMod.natCast_zmod_val]

private theorem offset_powers_loop_refines (p_lam : Prepared) (hpl : built p_lam)
    (i : Usize) (hi_lo : 1 ≤ i.val) (hi_hi : i.val ≤ 6)
    (powers : Array Quintic 10#usize)
    (hprev : ∀ k : ℕ, (hk : k < i.val) →
      let q := powers.val[k]'(by rw [len_10]; omega)
      CanonF q ∧ absF q = (absF p_lam.value) ^ (k + 1)) :
    ∃ powers1,
      recipient_salt_offsets_24_loop p_lam powers i = Result.ok powers1 ∧
      ∀ k : ℕ, (hk : k < 6) →
        let q := powers1.val[k]'(by rw [len_10]; omega)
        CanonF q ∧ absF q = (absF p_lam.value) ^ (k + 1) := by
  generalize hrem : 6 - i.val = rem
  induction rem generalizing i powers with
  | zero =>
    have hge : ¬ i < 6#usize := by
      change ¬ i.val < (6#usize).val
      simp only [UScalar.ofNatCore_val_eq]; omega
    refine ⟨powers, ?_, fun k hk => hprev k (by omega)⟩
    have hbody : recipient_salt_offsets_24_loop.body p_lam powers i =
        Result.ok (ControlFlow.done powers) := by
      unfold recipient_salt_offsets_24_loop.body
      rw [ite_eq_right hge]
    unfold recipient_salt_offsets_24_loop
    rw [loop]; dsimp only; rw [hbody, bind_ok]
  | succ rem ih =>
    have hlt : i < 6#usize := by
      change i.val < (6#usize).val
      simp only [UScalar.ofNatCore_val_eq]; omega
    have hlt_val : i.val < 6 := by
      have := hlt; change i.val < (6#usize).val at this
      simp only [UScalar.ofNatCore_val_eq] at this; exact this
    let im1 := Usize.wrapping_sub i 1#usize
    have him1 : im1.val = i.val - 1 := usize_wrapping_sub_le i 1#usize (by
      simp only [UScalar.ofNatCore_val_eq]; omega) (by omega)
    have hget := array_index_get powers im1 (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hq_spec : CanonF (powers.val[im1.val]'(by rw [len_10]; omega)) ∧
        absF (powers.val[im1.val]'(by rw [len_10]; omega)) = (absF p_lam.value) ^ i.val := by
      have h := hprev im1.val (by omega)
      rwa [show im1.val + 1 = i.val by omega] at h
    obtain ⟨q1, hq1, hq1_c, hq1_v⟩ := prepared_mul p_lam _ hpl hq_spec.1
    obtain ⟨a, ha, haval⟩ := array_update_set powers i q1 (by simp only [UScalar.ofNatCore_val_eq]; omega)
    let i2 := Usize.wrapping_add i 1#usize
    have hi2 : i2.val = i.val + 1 := usize_wrapping_add_lt i 1#usize (by
      simp only [UScalar.ofNatCore_val_eq]; omega)
    have hbody : recipient_salt_offsets_24_loop.body p_lam powers i =
        Result.ok (ControlFlow.cont (a, i2)) := by
      unfold recipient_salt_offsets_24_loop.body
      rw [ite_eq_left hlt, bind_lift, hget, bind_ok, hq1, bind_ok, ha, bind_ok, bind_lift]
    have hprev' : ∀ k : ℕ, (hk : k < i2.val) →
        let q := a.val[k]'(by rw [len_10]; omega)
        CanonF q ∧ absF q = (absF p_lam.value) ^ (k + 1) := by
      intro k hk
      dsimp only
      have hlen : k < a.val.length := by rw [len_10]; omega
      have heq : a.val[k]'hlen = (powers.val.set i.val q1)[k]'(by rw [← haval]; exact hlen) := by
        simp [haval]
      rw [heq]
      by_cases hki : k = i.val
      · subst hki
        rw [List.getElem_set_self]
        refine ⟨hq1_c, ?_⟩
        rw [hq1_v, hq_spec.2, pow_succ]
      · rw [List.getElem_set_ne (Ne.symm hki)]
        exact hprev k (by omega)
    obtain ⟨powers1, hres, hspec⟩ := ih i2 (by omega) (by omega) a hprev' (by omega)
    refine ⟨powers1, ?_, hspec⟩
    unfold recipient_salt_offsets_24_loop
    rw [loop]; dsimp only; rw [hbody, bind_ok]
    exact hres

theorem recipient_salt_offsets_24_refines (lambda : Quintic) (hlam : CanonF lambda) :
    ∃ dh dt,
      recipient_salt_offsets_24 lambda = Result.ok (dh, dt) ∧
      CanonF dh ∧ absF dh = headOffsetVal (absF lambda) ∧
      CanonF dt ∧ absF dt = tailOffsetVal (absF lambda) := by
  obtain ⟨p_lam, hpl_ok, hpl_val, hpl_built⟩ := build_multiplier lambda hlam
  obtain ⟨a0, ha0, ha0_val⟩ := array_update_set (Array.repeat 10#usize Quintic.ZERO) 0#usize lambda (by decide)
  have hprev0 : ∀ k : ℕ, (hk : k < (1#usize).val) →
      let q := a0.val[k]'(by rw [len_10]; simp only [UScalar.ofNatCore_val_eq] at hk; omega)
      CanonF q ∧ absF q = (absF p_lam.value) ^ (k + 1) := by
    intro k hk
    have hk0 : k = 0 := by simp only [UScalar.ofNatCore_val_eq] at hk; omega
    subst hk0
    dsimp only
    have heq : a0.val[0]'(by rw [len_10]; decide) = lambda := by
      simp [ha0_val]
    rw [heq, hpl_val, pow_one]
    exact ⟨hlam, rfl⟩
  obtain ⟨pw, hpw_ok, hpw_spec⟩ := offset_powers_loop_refines p_lam hpl_built 1#usize
    (by decide) (by decide) a0 hprev0
  have hq : ∀ (i : Usize) (hi : i.val < 6),
      Array.index_usize pw i = Result.ok (pw.val[i.val]'(by rw [len_10]; omega)) ∧
      CanonF (pw.val[i.val]'(by rw [len_10]; omega)) ∧
      absF (pw.val[i.val]'(by rw [len_10]; omega)) = (absF lambda) ^ (i.val + 1) := fun i hi => by
    have hs := hpw_spec i.val hi
    rw [hpl_val] at hs
    exact ⟨array_index_get pw i (by simp only [UScalar.ofNatCore_val_eq]; omega), hs⟩
  have hm : ∀ (i : Usize) (hi : i.val < 10),
      Array.index_usize RECIPIENT_SALT_OFFSET_24 i =
        Result.ok (RECIPIENT_SALT_OFFSET_24.val[i.val]'(by rw [len_10]; omega)) ∧
      CanonM31 (RECIPIENT_SALT_OFFSET_24.val[i.val]'(by rw [len_10]; omega)) ∧
      absM31 (RECIPIENT_SALT_OFFSET_24.val[i.val]'(by rw [len_10]; omega)) =
        V2Model.recipientSaltOffset24 ⟨i.val, hi⟩ := fun i hi =>
    ⟨array_index_get RECIPIENT_SALT_OFFSET_24 i (by simp only [UScalar.ofNatCore_val_eq]; omega),
      rso_entry_spec ⟨i.val, hi⟩⟩
  obtain ⟨dh0, hdh0, hdh0_i⟩ := scalarDot_new_inv
  obtain ⟨dh1, hdh1, hdh1_i⟩ := scalarDot_push_inv dh0 _ _ hdh0_i (hq 0#usize (by decide)).2.1 (hm 0#usize (by decide)).2.1 (by decide) (by decide)
  obtain ⟨dh2, hdh2, hdh2_i⟩ := scalarDot_push_inv dh1 _ _ hdh1_i (hq 1#usize (by decide)).2.1 (hm 1#usize (by decide)).2.1 (by decide) (by decide)
  obtain ⟨dh3, hdh3, hdh3_i⟩ := scalarDot_push_inv dh2 _ _ hdh2_i (hq 2#usize (by decide)).2.1 (hm 2#usize (by decide)).2.1 (by decide) (by decide)
  obtain ⟨dh4, hdh4, hdh4_i⟩ := scalarDot_push_inv dh3 _ _ hdh3_i (hq 3#usize (by decide)).2.1 (hm 3#usize (by decide)).2.1 (by decide) (by decide)
  obtain ⟨dt1, hdt1, hdt1_i⟩ := scalarDot_push_inv dh0 _ _ hdh0_i (hq 0#usize (by decide)).2.1 (hm 4#usize (by decide)).2.1 (by decide) (by decide)
  obtain ⟨dt2, hdt2, hdt2_i⟩ := scalarDot_push_inv dt1 _ _ hdt1_i (hq 1#usize (by decide)).2.1 (hm 5#usize (by decide)).2.1 (by decide) (by decide)
  obtain ⟨dt3, hdt3, hdt3_i⟩ := scalarDot_push_inv dt2 _ _ hdt2_i (hq 2#usize (by decide)).2.1 (hm 6#usize (by decide)).2.1 (by decide) (by decide)
  obtain ⟨dt4, hdt4, hdt4_i⟩ := scalarDot_push_inv dt3 _ _ hdt3_i (hq 3#usize (by decide)).2.1 (hm 7#usize (by decide)).2.1 (by decide) (by decide)
  obtain ⟨dt5, hdt5, hdt5_i⟩ := scalarDot_push_inv dt4 _ _ hdt4_i (hq 4#usize (by decide)).2.1 (hm 8#usize (by decide)).2.1 (by decide) (by decide)
  obtain ⟨dt6, hdt6, hdt6_i⟩ := scalarDot_push_inv dt5 _ _ hdt5_i (hq 5#usize (by decide)).2.1 (hm 9#usize (by decide)).2.1 (by decide) (by decide)
  obtain ⟨q6, hq6, hq6_c, hq6_v⟩ := scalarDot_finish_inv dh4 hdh4_i
  obtain ⟨q7, hq7, hq7_c, hq7_v⟩ := scalarDot_finish_inv dt6 hdt6_i
  refine ⟨q6, q7, ?_, hq6_c, ?_, hq7_c, ?_⟩
  · unfold recipient_salt_offsets_24
    dsimp only
    rw [hpl_ok, bind_ok, ha0, bind_ok, hpw_ok, bind_ok]
    unfold recipient_salt_offsets_from_powers
    rw [hdh0, bind_ok,
      (hq 0#usize (by decide)).1, bind_ok, (hm 0#usize (by decide)).1, bind_ok, hdh1, bind_ok,
      (hq 1#usize (by decide)).1, bind_ok, (hm 1#usize (by decide)).1, bind_ok, hdh2, bind_ok,
      (hq 2#usize (by decide)).1, bind_ok, (hm 2#usize (by decide)).1, bind_ok, hdh3, bind_ok,
      (hq 3#usize (by decide)).1, bind_ok, (hm 3#usize (by decide)).1, bind_ok, hdh4, bind_ok,
      (hm 4#usize (by decide)).1, bind_ok, hdt1, bind_ok,
      (hm 5#usize (by decide)).1, bind_ok, hdt2, bind_ok,
      (hm 6#usize (by decide)).1, bind_ok, hdt3, bind_ok,
      (hm 7#usize (by decide)).1, bind_ok, hdt4, bind_ok,
      (hq 4#usize (by decide)).1, bind_ok, (hm 8#usize (by decide)).1, bind_ok, hdt5, bind_ok,
      (hq 5#usize (by decide)).1, bind_ok, (hm 9#usize (by decide)).1, bind_ok, hdt6, bind_ok,
      hq6, bind_ok, hq7, bind_ok]
  · rw [hq6_v,
      (hq 0#usize (by decide)).2.2, (hq 1#usize (by decide)).2.2,
      (hq 2#usize (by decide)).2.2, (hq 3#usize (by decide)).2.2,
      (hm 0#usize (by decide)).2.2, (hm 1#usize (by decide)).2.2,
      (hm 2#usize (by decide)).2.2, (hm 3#usize (by decide)).2.2]
    unfold headOffsetVal
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rfl
  · rw [hq7_v,
      (hq 0#usize (by decide)).2.2, (hq 1#usize (by decide)).2.2,
      (hq 2#usize (by decide)).2.2, (hq 3#usize (by decide)).2.2,
      (hq 4#usize (by decide)).2.2, (hq 5#usize (by decide)).2.2,
      (hm 4#usize (by decide)).2.2, (hm 5#usize (by decide)).2.2,
      (hm 6#usize (by decide)).2.2, (hm 7#usize (by decide)).2.2,
      (hm 8#usize (by decide)).2.2, (hm 9#usize (by decide)).2.2]
    unfold tailOffsetVal
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rfl

/-! ### Step 3: `slice_sum` refinement -/

def TraceStateRefines (trace_state : Array (alloc.vec.Vec M31) 24#usize) (b : BaseTrace) : Prop :=
  ∀ (c : Fin 24),
    let v := trace_state.val[c.val]'(by rw [len_24]; exact c.isLt)
    ∃ hlen : v.val.length = 1024, ∀ (r : Fin 1024),
      let m := v.val[r.val]'(by rw [hlen]; exact r.isLt)
      CanonM31 m ∧ algebraMap M F (absM31 m) = Payment.cell b r.val c.val

private theorem slice_sum_loop_refines (trace_state : Array (alloc.vec.Vec M31) 24#usize)
    (b : BaseTrace) (hts : TraceStateRefines trace_state b)
    (powers : Array Quintic 24#usize) (l : F) (hpw : PowersSpec powers l)
    (row start len : Usize) (hrow : row.val < 1024) (hbound : start.val + len.val ≤ 24)
    (acc : Quintic) (k : Usize) (hk : k.val ≤ len.val)
    (hacc_c : CanonF acc)
    (hacc_v : absF acc = ∑ j ∈ Finset.range k.val,
      l ^ (j + 1) * Payment.cell b row.val (start.val + j)) :
    ∃ res,
      build_copy_helper_f5w24.slice_sum_loop trace_state powers row start len acc k = Result.ok res ∧
      CanonF res ∧
      absF res = ∑ j ∈ Finset.range len.val,
        l ^ (j + 1) * Payment.cell b row.val (start.val + j) := by
  generalize hrem : len.val - k.val = rem
  induction rem generalizing acc k with
  | zero =>
    have hge : ¬ k < len := by change ¬ k.val < len.val; omega
    have hkeq : k.val = len.val := by omega
    rw [hkeq] at hacc_v
    refine ⟨acc, ?_, hacc_c, hacc_v⟩
    have hbody : build_copy_helper_f5w24.slice_sum_loop.body trace_state powers row start len acc k =
        Result.ok (ControlFlow.done acc) := by
      unfold build_copy_helper_f5w24.slice_sum_loop.body
      rw [ite_eq_right hge]
    unfold build_copy_helper_f5w24.slice_sum_loop
    rw [loop]; dsimp only; rw [hbody, bind_ok]
  | succ rem ih =>
    have hlt : k < len := by change k.val < len.val; omega
    have hlt_val : k.val < len.val := hlt
    have hget_p := array_index_get powers k (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hp_spec := hpw k.val (by omega)
    let col := Usize.wrapping_add start k
    have hcol : col.val = start.val + k.val := usize_wrapping_add_lt start k (by omega)
    have hget_v := array_index_get trace_state col (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨hvlen, hvspec⟩ := hts ⟨col.val, by omega⟩
    have hget_m := vec_index_get _ row (by rw [hvlen]; exact hrow)
    have hm_spec := hvspec ⟨row.val, hrow⟩
    obtain ⟨q1, hq1, hq1_c, hq1_v⟩ := f_mul_m31 _ _ hp_spec.1 hm_spec.1
    obtain ⟨acc1, hacc1, hacc1_c, hacc1_v⟩ := f_add acc q1 hacc_c hq1_c
    let k1 := Usize.wrapping_add k 1#usize
    have hk1 : k1.val = k.val + 1 := usize_wrapping_add_lt k 1#usize (by
      simp only [UScalar.ofNatCore_val_eq]; omega)
    have hbody : build_copy_helper_f5w24.slice_sum_loop.body trace_state powers row start len acc k =
        Result.ok (ControlFlow.cont (acc1, k1)) := by
      unfold build_copy_helper_f5w24.slice_sum_loop.body
      rw [ite_eq_left hlt, hget_p, bind_ok, bind_lift, hget_v, bind_ok, hget_m, bind_ok,
        hq1, bind_ok, hacc1, bind_ok, bind_lift]
    have hacc1_v' : absF acc1 = ∑ j ∈ Finset.range k1.val,
        l ^ (j + 1) * Payment.cell b row.val (start.val + j) := by
      have hcell : Payment.cell b (⟨row.val, hrow⟩ : Fin 1024).val (⟨col.val, by omega⟩ : Fin 24).val =
          Payment.cell b row.val (start.val + k.val) := by
        dsimp only; rw [hcol]
      rw [hacc1_v, hacc_v, hq1_v, hp_spec.2, hm_spec.2, hcell, hk1, Finset.sum_range_succ]
    obtain ⟨res, hres, hres_c, hres_v⟩ := ih acc1 k1 (by omega) hacc1_c hacc1_v' (by omega)
    refine ⟨res, ?_, hres_c, hres_v⟩
    unfold build_copy_helper_f5w24.slice_sum_loop
    rw [loop]; dsimp only; rw [hbody, bind_ok]
    exact hres

private theorem slice_sum_refines (trace_state : Array (alloc.vec.Vec M31) 24#usize)
    (b : BaseTrace) (hts : TraceStateRefines trace_state b)
    (powers : Array Quintic 24#usize) (l : F) (hpw : PowersSpec powers l)
    (row start len : Usize) (hrow : row.val < 1024) (hbound : start.val + len.val ≤ 24) :
    ∃ res,
      build_copy_helper_f5w24.slice_sum trace_state powers row start len = Result.ok res ∧
      CanonF res ∧
      absF res = ∑ j ∈ Finset.range len.val,
        l ^ (j + 1) * Payment.cell b row.val (start.val + j) :=
  slice_sum_loop_refines trace_state b hts powers l hpw row start len hrow hbound
    Quintic.ZERO 0#usize (Nat.zero_le _) quintic_zero_canon (by simp [quintic_zero_abs])

private theorem single_col_refines (trace_state : Array (alloc.vec.Vec M31) 24#usize)
    (b : BaseTrace) (hts : TraceStateRefines trace_state b)
    (powers : Array Quintic 24#usize) (l : F) (hpw : PowersSpec powers l)
    (row col : Usize) (hrow : row.val < 1024) (hcol : col.val < 24) :
    ∃ res,
      (do
        let q ← Array.index_usize powers 0#usize
        let v ← Array.index_usize trace_state col
        let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v row
        Quintic.mul_m31 q m) = Result.ok res ∧
      CanonF res ∧
      absF res = ∑ j ∈ Finset.range 1, l ^ (j + 1) * Payment.cell b row.val (col.val + j) := by
  have hget_p := array_index_get powers 0#usize (by decide)
  have hp_spec := hpw 0 (by decide)
  have hget_v := array_index_get trace_state col (by simp only [UScalar.ofNatCore_val_eq]; exact hcol)
  obtain ⟨hvlen, hvspec⟩ := hts ⟨col.val, hcol⟩
  have hget_m := vec_index_get _ row (by rw [hvlen]; exact hrow)
  have hm_spec := hvspec ⟨row.val, hrow⟩
  obtain ⟨q1, hq1, hq1_c, hq1_v⟩ := f_mul_m31 _ _ hp_spec.1 hm_spec.1
  refine ⟨q1, ?_, hq1_c, ?_⟩
  · simp only [UScalar.ofNatCore_val_eq] at hget_p
    simp only [hget_p, bind_ok, hget_v, hget_m, hq1]
  · rw [hq1_v, hp_spec.2, hm_spec.2]
    simp only [Finset.sum_range_one, Nat.zero_add, Nat.add_zero]

/-! ### Step 4: `link_weight_24` and `COPY_LINKS_24` table correspondence (139 links, 16 patterns) -/

private def patStart (p : ℕ) : ℕ :=
  match p with
  | 0 | 1 | 6 | 7 => 0
  | 2 | 8 => 1
  | 3 | 9 => 2
  | 10 => 6
  | 15 => 9
  | 4 | 5 | 11 => 10
  | 12 => 12
  | 13 => 14
  | 14 => 18
  | _ => 0

private def patWidth (p : ℕ) : ℕ :=
  match p with
  | 0 => 24
  | 1 | 2 | 3 | 4 => 10
  | 5 | 13 => 4
  | 6 | 14 => 6
  | 7 | 8 | 9 | 10 | 11 | 12 | 15 => 1
  | _ => 0

private def checkLink24 (j : ℕ) : Bool :=
  match COPY_LINKS_24.val[j]?, Payment.Pin3.edges[j]? with
  | some lk, some e =>
    decide (lk.wk.val = e.kind) &&
    decide (lk.wl.val = e.level) &&
    decide (lk.wl.val < 64) &&
    decide (lk.tag.val = 0x44000000 + j) &&
    decide (lk.p_row.val = e.src.r) &&
    decide (lk.p_row.val < 1024) &&
    decide (lk.c_row.val = e.dst.r) &&
    decide (lk.c_row.val < 1024) &&
    decide (lk.p_pat.val < 16) &&
    decide (lk.c_pat.val < 16) &&
    decide (patStart lk.p_pat.val = e.src.start) &&
    decide (patWidth lk.p_pat.val = e.src.width) &&
    decide (patStart lk.c_pat.val = e.dst.start) &&
    decide (patWidth lk.c_pat.val = e.dst.width) &&
    decide (e.kind < 5)
  | _, _ => false

private theorem copy_links_24_all_ok : (List.range 139).all checkLink24 = true := by
  unfold checkLink24 patStart patWidth COPY_LINKS_24 Payment.Pin3.edges
  decide

private structure LinkProps (j : Link3) : Prop where
  wk : (COPY_LINKS_24.val[j.val]'(by rw [len_139]; exact j.isLt)).wk.val = (Payment.Pin3.edge j).kind
  wl : (COPY_LINKS_24.val[j.val]'(by rw [len_139]; exact j.isLt)).wl.val = (Payment.Pin3.edge j).level
  wl_lt : (COPY_LINKS_24.val[j.val]'(by rw [len_139]; exact j.isLt)).wl.val < 64
  tag : (COPY_LINKS_24.val[j.val]'(by rw [len_139]; exact j.isLt)).tag.val = 0x44000000 + j.val
  p_row : (COPY_LINKS_24.val[j.val]'(by rw [len_139]; exact j.isLt)).p_row.val = (Payment.Pin3.edge j).src.r
  p_row_lt : (COPY_LINKS_24.val[j.val]'(by rw [len_139]; exact j.isLt)).p_row.val < 1024
  c_row : (COPY_LINKS_24.val[j.val]'(by rw [len_139]; exact j.isLt)).c_row.val = (Payment.Pin3.edge j).dst.r
  c_row_lt : (COPY_LINKS_24.val[j.val]'(by rw [len_139]; exact j.isLt)).c_row.val < 1024
  p_pat_lt : (COPY_LINKS_24.val[j.val]'(by rw [len_139]; exact j.isLt)).p_pat.val < 16
  c_pat_lt : (COPY_LINKS_24.val[j.val]'(by rw [len_139]; exact j.isLt)).c_pat.val < 16
  p_start : patStart (COPY_LINKS_24.val[j.val]'(by rw [len_139]; exact j.isLt)).p_pat.val = (Payment.Pin3.edge j).src.start
  p_width : patWidth (COPY_LINKS_24.val[j.val]'(by rw [len_139]; exact j.isLt)).p_pat.val = (Payment.Pin3.edge j).src.width
  c_start : patStart (COPY_LINKS_24.val[j.val]'(by rw [len_139]; exact j.isLt)).c_pat.val = (Payment.Pin3.edge j).dst.start
  c_width : patWidth (COPY_LINKS_24.val[j.val]'(by rw [len_139]; exact j.isLt)).c_pat.val = (Payment.Pin3.edge j).dst.width
  kind_lt : (Payment.Pin3.edge j).kind < 5

private theorem copy_link_props (j : Link3) : LinkProps j := by
  have hc := List.all_eq_true.mp copy_links_24_all_ok j.val (List.mem_range.mpr j.isLt)
  have hl1 : j.val < COPY_LINKS_24.val.length := by rw [len_139]; exact j.isLt
  have hl2 : j.val < Payment.Pin3.edges.length := by rw [Payment.Pin3.length_edges]; exact j.isLt
  unfold checkLink24 at hc
  rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

private theorem testBit_eq_shr_and (x : U64) (l : U8) (hl : l.val < 64) :
    ((U64.wrapping_shr x (core.convert.num.FromU32U8.from l)) &&& 1#u64).val =
      if x.val.testBit l.val then 1 else 0 := by
  have hcast : (core.convert.num.FromU32U8.from l).val = l.val :=
    core.convert.num.FromU32U8.from_val_eq l
  have hshr : (U64.wrapping_shr x (core.convert.num.FromU32U8.from l)).val = x.val / 2 ^ l.val := by
    change (x.bv.ushiftRight ((core.convert.num.FromU32U8.from l).val % 64)).toNat = _
    rw [hcast, Nat.mod_eq_of_lt hl, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, U64.bv_toNat]
  rw [UScalar.val_and, hshr]
  change (x.val / 2 ^ l.val) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with h
  · exact of_decide_eq_true h
  · have hm : (x.val / 2 ^ l.val) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hne : (x.val / 2 ^ l.val) % 2 ≠ 1 := fun heq => h (decide_eq_true heq)
    omega

private theorem link_weight_24_refines (s : Statement) (idx64 : U64) (hidx : s.appendIndex = idx64.val)
    (j : Link3) :
    let lk := COPY_LINKS_24.val[j.val]'(by rw [len_139]; exact j.isLt)
    link_weight_24 lk.wk lk.wl idx64 (variant s) = Result.ok (Payment.Pin3.enabled s j) := by
  dsimp only
  have hp := copy_link_props j
  set lk := COPY_LINKS_24.val[j.val]'(by rw [len_139]; exact j.isLt)
  unfold link_weight_24 Payment.Pin3.enabled variant
  dsimp only
  rw [← hp.wk, ← hp.wl, hidx]
  have hwk : lk.wk.val < 5 := by rw [hp.wk]; exact hp.kind_lt
  interval_cases h : lk.wk.val
  · have hw0 : lk.wk = 0#u8 := UScalar.val_eq_imp _ _ h; rw [hw0]; rfl
  · have hw1 : lk.wk = 1#u8 := UScalar.val_eq_imp _ _ h; rw [hw1]; cases s.transfer <;> rfl
  · have hw2 : lk.wk = 2#u8 := UScalar.val_eq_imp _ _ h; rw [hw2]; cases s.transfer <;> rfl
  · have hw3 : lk.wk = 3#u8 := UScalar.val_eq_imp _ _ h
    rw [hw3]
    change (do
      let i ← lift (core.convert.num.FromU32U8.from lk.wl)
      let i1 ← lift (U64.wrapping_shr idx64 i)
      let i2 ← lift (i1 &&& 1#u64)
      Result.ok (decide (i2 = 0#u64))) = Result.ok (!idx64.val.testBit lk.wl.val)
    simp only [bind_lift]
    have htb := testBit_eq_shr_and idx64 lk.wl hp.wl_lt
    have h0v : (0#u64).val = 0 := rfl
    cases hbit : idx64.val.testBit lk.wl.val
    · rw [hbit] at htb
      have h0 : (U64.wrapping_shr idx64 (core.convert.num.FromU32U8.from lk.wl) &&& 1#u64) = 0#u64 :=
        UScalar.val_eq_imp _ _ htb
      simp [h0]
    · rw [hbit] at htb; simp only [↓reduceIte] at htb
      have h1 : (U64.wrapping_shr idx64 (core.convert.num.FromU32U8.from lk.wl) &&& 1#u64) ≠ 0#u64 :=
        fun heq => by have := congrArg UScalar.val heq; omega
      simp [h1]
  · have hw4 : lk.wk = 4#u8 := UScalar.val_eq_imp _ _ h
    rw [hw4]
    change (do
      let i ← lift (core.convert.num.FromU32U8.from lk.wl)
      let i1 ← lift (U64.wrapping_shr idx64 i)
      let i2 ← lift (i1 &&& 1#u64)
      Result.ok (decide (i2 = 1#u64))) = Result.ok (idx64.val.testBit lk.wl.val)
    simp only [bind_lift]
    have htb := testBit_eq_shr_and idx64 lk.wl hp.wl_lt
    have h1v : (1#u64).val = 1 := rfl
    cases hbit : idx64.val.testBit lk.wl.val
    · rw [hbit] at htb; simp only [Bool.false_eq_true, ↓reduceIte] at htb
      have h0 : (U64.wrapping_shr idx64 (core.convert.num.FromU32U8.from lk.wl) &&& 1#u64) ≠ 1#u64 :=
        fun heq => by have := congrArg UScalar.val heq; omega
      simp [h0]
    · rw [hbit] at htb
      have h1 : (U64.wrapping_shr idx64 (core.convert.num.FromU32U8.from lk.wl) &&& 1#u64) = 1#u64 :=
        UScalar.val_eq_imp _ _ htb
      simp [h1]

/-! ### Step 5: Pattern dispatch and one iteration of `build_copy_helper_f5w24_loop1.body` -/

private theorem pattern_eval_eq (b : BaseTrace) (j : Link3) (e : Endpoint) (l : F) :
    (Payment.Pin3.pattern b j e).eval l =
      Payment.Pin3.tag j +
      (∑ k ∈ Finset.range e.width, l ^ (k + 1) * Payment.cell b e.r (e.start + k)) +
      (∑ k ∈ Finset.range e.width, l ^ (k + 1) * Payment.Pin3.offset j e k) := by
  unfold Payment.Pin3.pattern
  rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, add_assoc]
  congr 1
  change l * (Polynomial.evalRingHom l) _ = _
  rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, pow_succ']
  ring

private theorem offset_sum_src (j : Link3) (l : F) :
    (∑ k ∈ Finset.range (Payment.Pin3.edge j).src.width,
      l ^ (k + 1) * Payment.Pin3.offset j (Payment.Pin3.edge j).src k) =
    if j.val = 135 then headOffsetVal l
    else if j.val = 136 then tailOffsetVal l
    else 0 := by
  by_cases h135 : j.val = 135
  · have hj : j = ⟨135, by decide⟩ := Fin.ext h135
    subst hj
    rw [ite_eq_left rfl]
    unfold headOffsetVal
    apply Finset.sum_congr rfl
    intro k _
    simp [Payment.Pin3.offset, Payment.Pin3.edge, Payment.Pin3.edges, Payment.edges]
  · rw [ite_eq_right h135]
    by_cases h136 : j.val = 136
    · have hj : j = ⟨136, by decide⟩ := Fin.ext h136
      subst hj
      rw [ite_eq_left rfl]
      unfold tailOffsetVal
      apply Finset.sum_congr rfl
      intro k _
      simp [Payment.Pin3.offset, Payment.Pin3.edge, Payment.Pin3.edges, Payment.edges]
    · rw [ite_eq_right h136]
      apply Finset.sum_eq_zero
      intro k _
      simp [Payment.Pin3.offset, h135, h136]

private theorem offset_sum_dst (j : Link3) (l : F) :
    (∑ k ∈ Finset.range (Payment.Pin3.edge j).dst.width,
      l ^ (k + 1) * Payment.Pin3.offset j (Payment.Pin3.edge j).dst k) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  have hne : (j.val = 135 → (Payment.Pin3.edge j).dst.r ≠ 492) ∧
      (j.val = 136 → (Payment.Pin3.edge j).dst.r ≠ 508) := by
    fin_cases j <;> decide
  unfold Payment.Pin3.offset
  by_cases h135 : j.val = 135
  · simp [h135, hne.1 h135]
  · by_cases h136 : j.val = 136
    · simp [h136, hne.2 h136]
    · simp [h135, h136]

private theorem pattern_dispatch_refines (trace_state : Array (alloc.vec.Vec M31) 24#usize)
    (b : BaseTrace) (hts : TraceStateRefines trace_state b)
    (powers : Array Quintic 24#usize) (l : F) (hpw : PowersSpec powers l)
    (row : Usize) (hrow : row.val < 1024) (pat : U8) (hpat : pat.val < 16) :
    ∃ res,
      (match pat with
        | 0#uscalar => build_copy_helper_f5w24.slice_sum trace_state powers row 0#usize 24#usize
        | 1#uscalar => build_copy_helper_f5w24.slice_sum trace_state powers row 0#usize 10#usize
        | 2#uscalar => build_copy_helper_f5w24.slice_sum trace_state powers row 1#usize 10#usize
        | 3#uscalar => build_copy_helper_f5w24.slice_sum trace_state powers row 2#usize 10#usize
        | 4#uscalar => build_copy_helper_f5w24.slice_sum trace_state powers row 10#usize 10#usize
        | 5#uscalar => build_copy_helper_f5w24.slice_sum trace_state powers row 10#usize 4#usize
        | 6#uscalar => build_copy_helper_f5w24.slice_sum trace_state powers row 0#usize 6#usize
        | 7#uscalar => do
            let q ← Array.index_usize powers 0#usize
            let v ← Array.index_usize trace_state 0#usize
            let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v row
            Quintic.mul_m31 q m
        | 8#uscalar => do
            let q ← Array.index_usize powers 0#usize
            let v ← Array.index_usize trace_state 1#usize
            let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v row
            Quintic.mul_m31 q m
        | 9#uscalar => do
            let q ← Array.index_usize powers 0#usize
            let v ← Array.index_usize trace_state 2#usize
            let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v row
            Quintic.mul_m31 q m
        | 10#uscalar => do
            let q ← Array.index_usize powers 0#usize
            let v ← Array.index_usize trace_state 6#usize
            let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v row
            Quintic.mul_m31 q m
        | 11#uscalar => do
            let q ← Array.index_usize powers 0#usize
            let v ← Array.index_usize trace_state 10#usize
            let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v row
            Quintic.mul_m31 q m
        | 12#uscalar => do
            let q ← Array.index_usize powers 0#usize
            let v ← Array.index_usize trace_state 12#usize
            let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v row
            Quintic.mul_m31 q m
        | 13#uscalar => build_copy_helper_f5w24.slice_sum trace_state powers row 14#usize 4#usize
        | 14#uscalar => build_copy_helper_f5w24.slice_sum trace_state powers row 18#usize 6#usize
        | 15#uscalar => do
            let q ← Array.index_usize powers 0#usize
            let v ← Array.index_usize trace_state 9#usize
            let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v row
            Quintic.mul_m31 q m
        | _ => Result.ok Quintic.ZERO) = Result.ok res ∧
      CanonF res ∧
      absF res = ∑ j ∈ Finset.range (patWidth pat.val),
        l ^ (j + 1) * Payment.cell b row.val (patStart pat.val + j) := by
  have hp_cases : ∃ n : Fin 16, pat = UScalar.ofNatCore n.val (by
      have := n.isLt; simp only [UScalarTy.numBits]; omega) :=
    ⟨⟨pat.val, hpat⟩, UScalar.eq_of_val_eq (by simp)⟩
  obtain ⟨n, hn⟩ := hp_cases
  rw [hn]
  fin_cases n
  · exact slice_sum_refines trace_state b hts powers l hpw row 0#usize 24#usize hrow (by decide)
  · exact slice_sum_refines trace_state b hts powers l hpw row 0#usize 10#usize hrow (by decide)
  · exact slice_sum_refines trace_state b hts powers l hpw row 1#usize 10#usize hrow (by decide)
  · exact slice_sum_refines trace_state b hts powers l hpw row 2#usize 10#usize hrow (by decide)
  · exact slice_sum_refines trace_state b hts powers l hpw row 10#usize 10#usize hrow (by decide)
  · exact slice_sum_refines trace_state b hts powers l hpw row 10#usize 4#usize hrow (by decide)
  · exact slice_sum_refines trace_state b hts powers l hpw row 0#usize 6#usize hrow (by decide)
  · exact single_col_refines trace_state b hts powers l hpw row 0#usize hrow (by decide)
  · exact single_col_refines trace_state b hts powers l hpw row 1#usize hrow (by decide)
  · exact single_col_refines trace_state b hts powers l hpw row 2#usize hrow (by decide)
  · exact single_col_refines trace_state b hts powers l hpw row 6#usize hrow (by decide)
  · exact single_col_refines trace_state b hts powers l hpw row 10#usize hrow (by decide)
  · exact single_col_refines trace_state b hts powers l hpw row 12#usize hrow (by decide)
  · exact slice_sum_refines trace_state b hts powers l hpw row 14#usize 4#usize hrow (by decide)
  · exact slice_sum_refines trace_state b hts powers l hpw row 18#usize 6#usize hrow (by decide)
  · exact single_col_refines trace_state b hts powers l hpw row 9#usize hrow (by decide)

private theorem traceState_of_inputs {s : Statement} {t : IOP.Witness M}
    (a : Faerie.Inputs s t) (x : V2.ZK3.V M 8246) :
    TraceStateRefines (a.trace x) (Payment.base (realTrace t x 0)) := by
  intro c
  obtain ⟨hlen, hcells⟩ := a.cells x c
  exact ⟨hlen, hcells⟩

theorem localSteps_proved {s : Statement} {t : IOP.Witness M} (a : Faerie.Inputs s t) :
    Faerie.LocalSteps a := by
  refine ⟨?_, ?_⟩
  · -- setup
    intro l
    have hlc : CanonF (a.encode l) := (canonF_iff_canonical _).mpr (a.canon l)
    obtain ⟨p, hp, _⟩ := powers_init_refines (a.encode l) hlc
    obtain ⟨dh, dt, hd, _, _, _, _⟩ := recipient_salt_offsets_24_refines (a.encode l) hlc
    exact ⟨p, (dh, dt), hp, hd⟩
  · -- step
    intro x z p d hp hd u idx hj hucanon
    have hlc : CanonF (a.encode z.1) := (canonF_iff_canonical _).mpr (a.canon z.1)
    have hcc : CanonF (a.encode z.2) := (canonF_iff_canonical _).mpr (a.canon z.2)
    have hlv : absF (a.encode z.1) = z.1 := (absF_eq_decode _).trans (a.decodes z.1)
    have hcv : absF (a.encode z.2) = z.2 := (absF_eq_decode _).trans (a.decodes z.2)
    obtain ⟨p', hp', hpw⟩ := powers_init_refines (a.encode z.1) hlc
    have hpeq : p = p' := Aeneas.Std.Result.ok_injective (hp.symm.trans hp')
    subst hpeq
    rw [hlv] at hpw
    obtain ⟨dh, dt, hd', hdh_c, hdh_v, hdt_c, hdt_v⟩ := recipient_salt_offsets_24_refines (a.encode z.1) hlc
    have hdeq : d = (dh, dt) := Aeneas.Std.Result.ok_injective (hd.symm.trans hd')
    subst hdeq
    rw [hlv] at hdh_v hdt_v
    let j : Link3 := ⟨idx.val, hj⟩
    let b := Payment.base (realTrace t x 0)
    have hts := traceState_of_inputs a x
    have hlt_cnt : idx < COPY_LINKS_24_COUNT := by
      change idx.val < COPY_LINKS_24_COUNT.val
      have hc : COPY_LINKS_24_COUNT.val = 139 := by unfold COPY_LINKS_24_COUNT; decide
      omega
    have hget_lk := array_index_get COPY_LINKS_24 idx (by
      have hc : (139#usize).val = 139 := rfl; omega)
    set lk := COPY_LINKS_24.val[idx.val]'(by rw [len_139]; exact hj)
    have hm := copy_link_props j
    have hwt := link_weight_24_refines s a.index a.indexEq j
    set idx1 := Usize.wrapping_add idx 1#usize
    have hidx1 : idx1.val = idx.val + 1 := usize_wrapping_add_lt idx 1#usize (by
      simp only [UScalar.ofNatCore_val_eq]; omega)
    by_cases hen : Payment.Pin3.enabled s j = true
    · -- Link enabled
      have htag_c : CanonM31 lk.tag := by
        unfold CanonM31; rw [hm.tag]; unfold V2.Sound.p; omega
      obtain ⟨tagQ, htag_ok, htag_canon, htag_val⟩ := f_from_m31 lk.tag htag_c
      have htag_eq : absF tagQ = Payment.Pin3.tag j := by
        rw [htag_val]; unfold absM31 Payment.Pin3.tag; rw [hm.tag]
      set prow := core.convert.num.FromUsizeU16.from lk.p_row
      set crow := core.convert.num.FromUsizeU16.from lk.c_row
      have hprow : prow.val = (Payment.Pin3.edge j).src.r := by
        rw [core.convert.num.FromUsizeU16.from_val_eq, hm.p_row]
      have hcrow : crow.val = (Payment.Pin3.edge j).dst.r := by
        rw [core.convert.num.FromUsizeU16.from_val_eq, hm.c_row]
      have hprow_lt : prow.val < 1024 := by
        rw [core.convert.num.FromUsizeU16.from_val_eq]; exact hm.p_row_lt
      have hcrow_lt : crow.val < 1024 := by
        rw [core.convert.num.FromUsizeU16.from_val_eq]; exact hm.c_row_lt
      obtain ⟨ppat, hppat_ok, hppat_c, hppat_v⟩ :=
        pattern_dispatch_refines (a.trace x) b hts p z.1 hpw prow hprow_lt lk.p_pat hm.p_pat_lt
      obtain ⟨cpat, hcpat_ok, hcpat_c, hcpat_v⟩ :=
        pattern_dispatch_refines (a.trace x) b hts p z.1 hpw crow hcrow_lt lk.c_pat hm.c_pat_lt
      have hhead_iff : lk.tag = RECIPIENT_SALT_HEAD_TAG ↔ j.val = 135 := by
        have hval : RECIPIENT_SALT_HEAD_TAG.val = 0x44000000 + 135 := by
          unfold RECIPIENT_SALT_HEAD_TAG; decide
        constructor
        · intro h; have := congrArg UScalar.val h; rw [hm.tag, hval] at this; omega
        · intro h; apply UScalar.eq_of_val_eq; rw [hm.tag, hval, h]
      have htail_iff : lk.tag = RECIPIENT_SALT_TAIL_TAG ↔ j.val = 136 := by
        have hval : RECIPIENT_SALT_TAIL_TAG.val = 0x44000000 + 136 := by
          unfold RECIPIENT_SALT_TAIL_TAG; decide
        constructor
        · intro h; have := congrArg UScalar.val h; rw [hm.tag, hval] at this; omega
        · intro h; apply UScalar.eq_of_val_eq; rw [hm.tag, hval, h]
      let p_off := if lk.tag = RECIPIENT_SALT_HEAD_TAG then dh
        else if lk.tag = RECIPIENT_SALT_TAIL_TAG then dt else Quintic.ZERO
      have hpoff_ok : (if lk.tag = RECIPIENT_SALT_HEAD_TAG then Result.ok dh
          else if lk.tag = RECIPIENT_SALT_TAIL_TAG then Result.ok dt
          else Result.ok Quintic.ZERO) = Result.ok p_off := by
        dsimp only [p_off]; split_ifs <;> rfl
      have hpoff_c : CanonF p_off := by
        dsimp only [p_off]; split_ifs; exact hdh_c; exact hdt_c; exact quintic_zero_canon
      have hpoff_v : absF p_off = ∑ k ∈ Finset.range (Payment.Pin3.edge j).src.width,
          z.1 ^ (k + 1) * Payment.Pin3.offset j (Payment.Pin3.edge j).src k := by
        rw [offset_sum_src]
        dsimp only [p_off]
        by_cases h135 : j.val = 135
        · rw [ite_eq_left (hhead_iff.mpr h135), ite_eq_left h135]; exact hdh_v
        · rw [ite_eq_right (mt hhead_iff.mp h135), ite_eq_right h135]
          by_cases h136 : j.val = 136
          · rw [ite_eq_left (htail_iff.mpr h136), ite_eq_left h136]; exact hdt_v
          · rw [ite_eq_right (mt htail_iff.mp h136), ite_eq_right h136]; exact quintic_zero_abs
      obtain ⟨qsum, hqsum_ok, hqsum_c, hqsum_v⟩ := f_add tagQ ppat htag_canon hppat_c
      obtain ⟨p_ep, hpep_ok, hpep_c, hpep_v⟩ := f_add qsum p_off hqsum_c hpoff_c
      obtain ⟨c_ep, hcep_ok, hcep_c, hcep_v⟩ := f_add tagQ cpat htag_canon hcpat_c
      have hpep_eq : absF p_ep = (Payment.Pin3.pattern b j (Payment.Pin3.edge j).src).eval z.1 := by
        rw [hpep_v, hqsum_v, htag_eq, hppat_v, hpoff_v, hprow, hm.p_start, hm.p_width, pattern_eval_eq]
      have hcep_eq : absF c_ep = (Payment.Pin3.pattern b j (Payment.Pin3.edge j).dst).eval z.1 := by
        rw [hcep_v, htag_eq, hcpat_v, hcrow, hm.c_start, hm.c_width, pattern_eval_eq,
          offset_sum_dst, add_zero]
      obtain ⟨pd, hpd_ok, hpd_c, hpd_v⟩ := f_sub (a.encode z.2) p_ep hcc hpep_c
      obtain ⟨cd, hcd_ok, hcd_c, hcd_v⟩ := f_sub (a.encode z.2) c_ep hcc hcep_c
      have hpd_eq : absF pd = z.2 - (Payment.Pin3.pattern b j (Payment.Pin3.edge j).src).eval z.1 := by
        rw [hpd_v, hcv, hpep_eq]
      have hcd_eq : absF cd = z.2 - (Payment.Pin3.pattern b j (Payment.Pin3.edge j).dst).eval z.1 := by
        rw [hcd_v, hcv, hcep_eq]
      have hb1 := f_ne_zero pd hpd_c
      have hb2 := f_ne_zero cd hcd_c
      -- Helper update 1 (source row prow)
      have hstep1 : ∃ h2 : Column,
          (if @decide (absF pd ≠ 0) (Classical.propDecidable _) then do
            let q1 ← Array.index_usize u prow
            let o ← Quintic.try_inv pd
            let q2 ← core.option.Option.unwrap o
            let q3 ← Quintic.add q1 q2
            Array.update u prow q3
          else Result.ok u) = Result.ok h2 ∧
          ∀ r : Fin 1024, canonical (atRow h2 r) ∧
            decode (atRow h2 r) = decode (atRow u r) +
              (if (Payment.Pin3.edge j).src.r = r.val then rustSkipTerm s b z j Edge.src else 0) := by
        by_cases hpd0 : absF pd = 0
        · refine ⟨u, by simp [hpd0], fun r => ⟨hucanon r, ?_⟩⟩
          split_ifs with hr
          · unfold rustSkipTerm rustSkipInv
            rw [hen, ite_eq_left rfl, ← hpd_eq, ite_eq_left hpd0, add_zero]
          · rw [add_zero]
        · have hget_u := array_index_get u prow (by simp only [UScalar.ofNatCore_val_eq]; exact hprow_lt)
          obtain ⟨ro, hro_ok, hro_map, hro_canon⟩ := f_try_inv pd hpd_c
          rw [ite_eq_right hpd0] at hro_map
          cases ro with
          | none => simp at hro_map
          | some inv_pd =>
            simp only [Option.map_some, Option.some.injEq] at hro_map
            have hinv_c := hro_canon inv_pd rfl
            have hu_c : CanonF (u.val[prow.val]'(by rw [len_1024]; exact hprow_lt)) :=
              (canonF_iff_canonical _).mpr (hucanon ⟨prow.val, hprow_lt⟩)
            obtain ⟨q3, hq3_ok, hq3_c, hq3_v⟩ := f_add _ inv_pd hu_c hinv_c
            obtain ⟨h2, hh2_ok, hh2_val⟩ := array_update_set u prow q3 (by
              simp only [UScalar.ofNatCore_val_eq]; exact hprow_lt)
            refine ⟨h2, ?_, fun r => ?_⟩
            · rw [ite_eq_left (@decide_eq_true _ (Classical.propDecidable _) hpd0)]
              simp only [hget_u, bind_ok, hro_ok, core.option.Option.unwrap, Result.ofOption, hq3_ok, hh2_ok]
            · have hat : atRow h2 r = (u.val.set prow.val q3)[r.val]'(by
                rw [← hh2_val, len_1024]; exact r.isLt) := by
                unfold atRow; simp [hh2_val]
              rw [hat]
              by_cases hr : prow.val = r.val
              · have hre : (Payment.Pin3.edge j).src.r = r.val := hprow.symm.trans hr
                have hget_self : (u.val.set prow.val q3)[r.val]'(by
                    rw [← hh2_val, len_1024]; exact r.isLt) = q3 := by
                  simp [hr]
                rw [hget_self]
                refine ⟨(canonF_iff_canonical _).mp hq3_c, ?_⟩
                rw [← absF_eq_decode, hq3_v, hro_map, ite_eq_left hre]
                unfold rustSkipTerm rustSkipInv
                rw [hen, ite_eq_left rfl, ← hpd_eq, ite_eq_right hpd0]
                have hatu : absF (u.val[prow.val]'(by rw [len_1024]; exact hprow_lt)) =
                    decode (atRow u r) := by
                  rw [absF_eq_decode]; unfold atRow; congr 1; simp [hr]
                rw [hatu]
              · have hre : (Payment.Pin3.edge j).src.r ≠ r.val := fun hc => hr (hprow.trans hc)
                rw [List.getElem_set_ne hr, ite_eq_right hre, add_zero]
                exact ⟨hucanon r, rfl⟩
      obtain ⟨h2, hh2_ok, hh2_spec⟩ := hstep1
      -- Helper update 2 (destination row crow)
      have hstep2 : ∃ h3 : Column,
          (if @decide (absF cd ≠ 0) (Classical.propDecidable _) then do
            let q1 ← Array.index_usize h2 crow
            let o ← Quintic.try_inv cd
            let q2 ← core.option.Option.unwrap o
            let q3 ← Quintic.sub q1 q2
            Array.update h2 crow q3
          else Result.ok h2) = Result.ok h3 ∧
          ∀ r : Fin 1024, canonical (atRow h3 r) ∧
            decode (atRow h3 r) = decode (atRow h2 r) -
              (if (Payment.Pin3.edge j).dst.r = r.val then rustSkipTerm s b z j Edge.dst else 0) := by
        by_cases hcd0 : absF cd = 0
        · refine ⟨h2, by simp [hcd0], fun r => ⟨(hh2_spec r).1, ?_⟩⟩
          split_ifs with hr
          · unfold rustSkipTerm rustSkipInv
            rw [hen, ite_eq_left rfl, ← hcd_eq, ite_eq_left hcd0, sub_zero]
          · rw [sub_zero]
        · have hget_h2 := array_index_get h2 crow (by simp only [UScalar.ofNatCore_val_eq]; exact hcrow_lt)
          obtain ⟨ro, hro_ok, hro_map, hro_canon⟩ := f_try_inv cd hcd_c
          rw [ite_eq_right hcd0] at hro_map
          cases ro with
          | none => simp at hro_map
          | some inv_cd =>
            simp only [Option.map_some, Option.some.injEq] at hro_map
            have hinv_c := hro_canon inv_cd rfl
            have hh2_c : CanonF (h2.val[crow.val]'(by rw [len_1024]; exact hcrow_lt)) :=
              (canonF_iff_canonical _).mpr (hh2_spec ⟨crow.val, hcrow_lt⟩).1
            obtain ⟨q3, hq3_ok, hq3_c, hq3_v⟩ := f_sub _ inv_cd hh2_c hinv_c
            obtain ⟨h3, hh3_ok, hh3_val⟩ := array_update_set h2 crow q3 (by
              simp only [UScalar.ofNatCore_val_eq]; exact hcrow_lt)
            refine ⟨h3, ?_, fun r => ?_⟩
            · rw [ite_eq_left (@decide_eq_true _ (Classical.propDecidable _) hcd0)]
              simp only [hget_h2, bind_ok, hro_ok, core.option.Option.unwrap, Result.ofOption, hq3_ok, hh3_ok]
            · have hat : atRow h3 r = (h2.val.set crow.val q3)[r.val]'(by
                rw [← hh3_val, len_1024]; exact r.isLt) := by
                unfold atRow; simp [hh3_val]
              rw [hat]
              by_cases hr : crow.val = r.val
              · have hre : (Payment.Pin3.edge j).dst.r = r.val := hcrow.symm.trans hr
                have hget_self : (h2.val.set crow.val q3)[r.val]'(by
                    rw [← hh3_val, len_1024]; exact r.isLt) = q3 := by
                  simp [hr]
                rw [hget_self]
                refine ⟨(canonF_iff_canonical _).mp hq3_c, ?_⟩
                rw [← absF_eq_decode, hq3_v, hro_map, ite_eq_left hre]
                unfold rustSkipTerm rustSkipInv
                rw [hen, ite_eq_left rfl, ← hcd_eq, ite_eq_right hcd0]
                have hath2 : absF (h2.val[crow.val]'(by rw [len_1024]; exact hcrow_lt)) =
                    decode (atRow h2 r) := by
                  rw [absF_eq_decode]; unfold atRow; congr 1; simp [hr]
                rw [hath2]
              · have hre : (Payment.Pin3.edge j).dst.r ≠ r.val := fun hc => hr (hcrow.trans hc)
                rw [List.getElem_set_ne hr, ite_eq_right hre, sub_zero]
                exact ⟨(hh2_spec r).1, rfl⟩
      obtain ⟨h3, hh3_ok, hh3_spec⟩ := hstep2
      refine ⟨h3, idx1, ?_, hidx1, fun r => ⟨(hh3_spec r).1, ?_⟩⟩
      · unfold build_copy_helper_f5w24_loop1.body
        dsimp only [prow, crow, idx1] at hppat_ok hcpat_ok hh2_ok hh3_ok ⊢
        rw [ite_eq_left hlt_cnt, hget_lk, bind_ok, hwt, bind_ok, ite_eq_left hen,
          htag_ok, bind_ok, bind_lift, bind_lift]
        have hstep_bind {α β : Type} {r : Result α} {v : α} {f : α → Result β}
            (h : r = Result.ok v) : Std.bind r f = f v := by rw [h, bind_ok]
        refine Eq.trans (hstep_bind (v := h3) ?_) (by rw [bind_lift])
        refine Eq.trans (hstep_bind (v := ppat) ?_) ?_
        · obtain ⟨np, hnp⟩ : ∃ n : Fin 16, lk.p_pat = UScalar.ofNatCore n.val (by
              have := n.isLt; simp only [UScalarTy.numBits]; omega) :=
            ⟨⟨lk.p_pat.val, hm.p_pat_lt⟩, UScalar.eq_of_val_eq (by simp)⟩
          rw [hnp] at hppat_ok ⊢
          fin_cases np <;> exact hppat_ok
        · refine Eq.trans (hstep_bind (v := cpat) ?_) ?_
          · obtain ⟨nc, hnc⟩ : ∃ n : Fin 16, lk.c_pat = UScalar.ofNatCore n.val (by
                have := n.isLt; simp only [UScalarTy.numBits]; omega) :=
              ⟨⟨lk.c_pat.val, hm.c_pat_lt⟩, UScalar.eq_of_val_eq (by simp)⟩
            rw [hnc] at hcpat_ok ⊢
            fin_cases nc <;> exact hcpat_ok
          · rw [hpoff_ok, bind_ok, hqsum_ok, bind_ok, hpep_ok, bind_ok, hcep_ok, bind_ok,
              hpd_ok, bind_ok, hcd_ok, bind_ok, hb1, bind_ok]
            refine Eq.trans (hstep_bind (v := h2) (by convert hh2_ok)) ?_
            rw [hb2, bind_ok]
            convert hh3_ok
      · rw [(hh3_spec r).2, (hh2_spec r).2]
        rfl
    · -- Link disabled
      have henF : Payment.Pin3.enabled s j = false := Bool.eq_false_iff.mpr hen
      refine ⟨u, idx1, ?_, hidx1, fun r => ⟨hucanon r, ?_⟩⟩
      · unfold build_copy_helper_f5w24_loop1.body
        rw [ite_eq_left hlt_cnt, hget_lk, bind_ok, hwt, bind_ok, henF]
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, bind_lift]
        rfl
      · change decode (atRow u r) = increment s b z j r.val (decode (atRow u r))
        unfold increment rustSkipTerm
        simp [henF]

#print axioms powers_init_refines
#print axioms recipient_salt_offsets_24_refines
#print axioms localSteps_proved
end
end V2Model.Model5.HelperRefine
