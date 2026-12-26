import Prover4Base
import Sound.Record
import P10.Prefix
import Priv3.Priv.P9.Sequence
import Priv3.Priv.P11.PublicReads
import Priv3.Priv.P12.Wire

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic
open AspisV2Prover.f5w24_verify AspisV2Prover.f5w24_format
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## Module 4a: Prover-side `Quintic.square`, `circle_point_from_param_f`,
`sample_ood_f_simul`, `TranscriptF5.sample_affine_g`, and `TranscriptF5.queries`

Reuses `ProverRefine2.ProverTranscript` (`new`, `absorb`, `block`, `scalar_f`, `scalar_g`,
`encode_record_f5`, `absorb_sample`, `sample_ood_attempt_hash_refines`,
`sample_ood_finalize_hash_refines`) and `ProverRefine3.QuinticArith`, and completes the
remaining verifier-shared transcript and sampling routines against `AspisV2Prover/Funs.lean`
(`4dced9af`), bridging directly to `Online.stops`, `Online.Wire.mixers`, and
`Online.Wire.indices`.
-/

/-! ### 1. `Quintic.square` refinement (porting `refine/Square.lean`) -/

private def SqFits (x : U64) (bound : ℕ) (a : M) : Prop :=
  x.val ≤ bound ∧ (x.val : M) = a

private def sqFold (x : U64) : U64 :=
  U64.wrapping_add (x &&& P_U64) (U64.wrapping_shr x 31#u32)

private theorem sq_fold_eq (x : U64) : fold_m31 x = Result.ok (sqFold x) := by
  simp only [fold_m31, bind_lift, sqFold]

private theorem sq_fold_val (x : U64) :
    (sqFold x).val = x.val % 2 ^ 31 + x.val / 2 ^ 31 := by
  unfold sqFold
  have h1 : (x &&& P_U64).val = x.val % 2 ^ 31 := by
    have hp : P_U64 = 2147483647#u64 := by unfold P_U64; rfl
    rw [hp]; exact u64_and_mask_p x
  have h2 : (U64.wrapping_shr x 31#u32).val = x.val / 2 ^ 31 := u64_shr_31 x
  have hlt := u64_val_lt x
  rw [u64_add_no_wrap _ _ (by rw [h1, h2]; omega), h1, h2]

private theorem sq_mersenne_res (n : ℕ) : ((n % 2 ^ 31 + n / 2 ^ 31 : ℕ) : M) = (n : M) := by
  have hp : (2147483648 : M) = 1 := by
    have : (2147483648 : M) = ((p + 1 : ℕ) : M) := rfl
    rw [this, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  conv_rhs => rw [← Nat.mod_add_div n (2 ^ 31)]
  push_cast; rw [hp, one_mul]

private theorem sq_fold_fit {x : U64} {n : ℕ} {a : M} (hx : SqFits x n a) :
    SqFits (sqFold x) (2147483647 + n / 2 ^ 31) a := by
  refine ⟨?_, ?_⟩
  · rw [sq_fold_val]
    have hmod : x.val % 2 ^ 31 ≤ 2147483647 := by omega
    have hdiv : x.val / 2 ^ 31 ≤ n / 2 ^ 31 := Nat.div_le_div_right hx.1
    omega
  · rw [sq_fold_val, sq_mersenne_res, hx.2]

private theorem sq_prod_fit {a b : U32} (ha : CanonM31 a) (hb : CanonM31 b) :
    SqFits (U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b))
      (2147483646 * 2147483646) (absM31 a * absM31 b) := by
  have ea : (UScalar.cast .U64 a).val = a.val := core.convert.num.FromU64U32.from_val_eq a
  have eb : (UScalar.cast .U64 b).val = b.val := core.convert.num.FromU64U32.from_val_eq b
  have ha' : a.val ≤ 2147483646 := Nat.le_pred_of_lt ha
  have hb' : b.val ≤ 2147483646 := Nat.le_pred_of_lt hb
  have hm : (U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)).val = a.val * b.val := by
    rw [u64_mul_no_wrap _ _ (by rw [ea, eb]; nlinarith), ea, eb]
  refine ⟨by rw [hm]; nlinarith, by rw [hm, Nat.cast_mul]; rfl⟩

private theorem sq_sum_fit {x y : U64} {n m : ℕ} {a b : M}
    (hx : SqFits x n a) (hy : SqFits y m b) (hb : n + m < 18446744073709551616) :
    SqFits (U64.wrapping_add x y) (n + m) (a + b) := by
  have h := u64_add_no_wrap x y (by have := hx.1; have := hy.1; omega)
  exact ⟨by rw [h]; have := hx.1; have := hy.1; omega,
         by rw [h, Nat.cast_add, hx.2, hy.2]⟩

private theorem sq_twice_fit {x : U64} {n : ℕ} {a : M} (hx : SqFits x n a)
    (hb : 2 * n < 18446744073709551616) :
    SqFits (U64.wrapping_mul 2#u64 x) (2 * n) (2 * a) := by
  have h := u64_mul_no_wrap 2#u64 x (by have := hx.1; change 2 * x.val < _; omega)
  change (U64.wrapping_mul 2#u64 x).val = 2 * x.val at h
  exact ⟨by rw [h]; have := hx.1; omega,
         by rw [h, Nat.cast_mul, hx.2, Nat.cast_ofNat]⟩

private theorem sq_six_fit {x : U64} {n : ℕ} {a : M} (hx : SqFits x n a)
    (hb : 6 * n < 18446744073709551616) :
    SqFits (U64.wrapping_mul 6#u64 x) (6 * n) (6 * a) := by
  have h := u64_mul_no_wrap 6#u64 x (by have := hx.1; change 6 * x.val < _; omega)
  change (U64.wrapping_mul 6#u64 x).val = 6 * x.val at h
  exact ⟨by rw [h]; have := hx.1; omega,
         by rw [h, Nat.cast_mul, hx.2, Nat.cast_ofNat]⟩

private theorem sq_red1_fit {x : U64} {n : ℕ} {a : M} (hx : SqFits x n a)
    (hb : n ≤ 4611686009837453316) :
    ∃ z : U32, red1 x = Result.ok z ∧ CanonM31 z ∧ absM31 z = a := by
  let v := sqFold x
  have h1 := sq_fold_fit hx
  have hv : v.val < 2 * p := by
    have hdiv : n / 2 ^ 31 ≤ 4611686009837453316 / 2 ^ 31 := Nat.div_le_div_right hb
    have h1' : v.val ≤ 2147483647 + n / 2 ^ 31 := h1.1
    change v.val < 2 * 2147483647; omega
  have he : (v.val : M) = a := h1.2
  have hp : P_U64.val = p := by rw [P_U64]; rfl
  by_cases hg : v ≥ P_U64
  · have hl : p ≤ v.val := hp ▸ (show P_U64.val ≤ v.val from hg)
    let w := U64.wrapping_sub v P_U64
    have hw : w.val = v.val - p := by
      rw [show w = _ from rfl, U64.wrapping_sub_val_eq, hp]
      have hlt64 : v.val < 2 ^ 64 := u64_val_lt v
      have hpval : p = 2147483647 := rfl
      rw [UScalar.size_def]; change (v.val + (2 ^ 64 - p)) % 2 ^ 64 = v.val - p
      rw [hpval] at hl ⊢; omega
    have hc : w.val < p := by omega
    have hn : w.val < 2 ^ UScalarTy.U32.numBits := by
      change w.val < 4294967296; change w.val < 2147483647 at hc; omega
    refine ⟨UScalar.cast .U32 w, ?_, ?_, ?_⟩
    · simp only [red1, sq_fold_eq, bind_ok]
      rw [ite_eq_left (show sqFold x ≥ P_U64 from hg), bind_ok]
    · rw [CanonM31, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hn]; exact hc
    · rw [absM31, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hn, hw,
        Nat.cast_sub hl, ZMod.natCast_self, sub_zero, he]
  · have hc : v.val < p := by rw [← hp]; exact lt_of_not_ge hg
    have hn : v.val < 2 ^ UScalarTy.U32.numBits := by
      change v.val < 4294967296; change v.val < 2147483647 at hc; omega
    refine ⟨UScalar.cast .U32 v, ?_, ?_, ?_⟩
    · simp only [red1, sq_fold_eq, bind_ok]
      rw [ite_eq_right (show ¬ sqFold x ≥ P_U64 from hg), bind_ok]
    · rw [CanonM31, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hn]; exact hc
    · rw [absM31, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hn, he]

private theorem sq_root5 : (AdjoinRoot.root V2.Sound.quintic) ^ 5 =
    AdjoinRoot.root V2.Sound.quintic + 6 := by
  have h : Polynomial.aeval (AdjoinRoot.root V2.Sound.quintic) V2.Sound.quintic = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  have e : ∀ t : F, Polynomial.aeval t V2.Sound.quintic = t ^ 5 - t - 6 := fun t => by
    simp only [V2.Sound.quintic, map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
  rw [e] at h; exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h)

private theorem eval5_square_eq (a b c d e : M) :
    let s := 2 * (b * e + c * d)
    let t := 2 * (c * e) + d * d
    let u := 2 * (d * e)
    let v := e * e
    eval5 (a * a + 6 * s) (2 * (a * b) + s + 6 * t) (2 * (a * c) + b * b + t + 6 * u)
      (2 * (a * d + b * c) + u + 6 * v) (2 * (a * e + b * d) + c * c + v) =
      eval5 a b c d e ^ 2 := by
  dsimp only; simp only [eval5, map_add, map_mul, map_ofNat]
  generalize hx : AdjoinRoot.root V2.Sound.quintic = x
  have eq := sq_root5; rw [hx] at eq
  let l := algebraMap M F
  linear_combination -(2 * (l b * l e + l c * l d) +
    (2 * (l c * l e) + l d * l d) * x +
    (2 * (l d * l e)) * x ^ 2 + l e * l e * x ^ 3) * eq

/-- Refinement of `Quintic.square` to `absF x ^ 2` with canonical output. -/
theorem f_square (x : Quintic) (hx : CanonF x) :
    ∃ z : Quintic, Quintic.square x = Result.ok z ∧ CanonF z ∧ absF z = absF x ^ 2 := by
  obtain ⟨a, b, c, d, e⟩ := hx
  have c0 := sq_fold_fit (sq_prod_fit a a)
  have c1 := sq_fold_fit (sq_twice_fit (sq_prod_fit a b) (by decide))
  have c2 := sq_fold_fit (sq_sum_fit (sq_twice_fit (sq_prod_fit a c) (by decide)) (sq_prod_fit b b) (by decide))
  have c3 := sq_fold_fit (sq_twice_fit (sq_sum_fit (sq_prod_fit a d) (sq_prod_fit b c) (by decide)) (by decide))
  have c4 := sq_fold_fit (sq_sum_fit (sq_fold_fit (sq_twice_fit (sq_sum_fit (sq_prod_fit a e) (sq_prod_fit b d)
    (by decide)) (by decide))) (sq_prod_fit c c) (by decide))
  have c5 := sq_fold_fit (sq_twice_fit (sq_sum_fit (sq_prod_fit b e) (sq_prod_fit c d) (by decide)) (by decide))
  have c6 := sq_fold_fit (sq_sum_fit (sq_twice_fit (sq_prod_fit c e) (by decide)) (sq_prod_fit d d) (by decide))
  have c7 := sq_fold_fit (sq_twice_fit (sq_prod_fit d e) (by decide))
  have c8 := sq_fold_fit (sq_prod_fit e e)
  obtain ⟨u, eu, hu, ru⟩ := sq_red1_fit (sq_sum_fit c0 (sq_six_fit c5 (by decide)) (by decide)) (by decide)
  obtain ⟨v, ev, hv, rv⟩ := sq_red1_fit (sq_sum_fit (sq_sum_fit c1 c5 (by decide)) (sq_six_fit c6 (by decide)) (by decide)) (by decide)
  obtain ⟨w, ew, hw, rw'⟩ := sq_red1_fit (sq_sum_fit (sq_sum_fit c2 c6 (by decide)) (sq_six_fit c7 (by decide)) (by decide)) (by decide)
  obtain ⟨y, ey, hy, ry⟩ := sq_red1_fit (sq_sum_fit (sq_sum_fit c3 c7 (by decide)) (sq_six_fit c8 (by decide)) (by decide)) (by decide)
  obtain ⟨z, ez, hz, rz⟩ := sq_red1_fit (sq_sum_fit c4 c8 (by decide)) (by decide)
  refine ⟨five u v w y z, ?_, ⟨hu, hv, hw, hy, hz⟩, ?_⟩
  · simp only [Quintic.square, idx0, idx1, idx2, idx3, idx4, bind_ok, bind_lift,
      sq_fold_eq, eu, ev, ew, ey, ez, five]
  · rw [abs_five, ru, rv, rw', ry, rz]
    exact eval5_square_eq _ _ _ _ _

/-! ### 2. `circle_point_from_param_f` refinement (porting `refine/CircleDraw.lean`) -/

def UpperZero (x : Quintic) : Prop :=
  limb x 1 = 0#u32 ∧ limb x 2 = 0#u32 ∧ limb x 3 = 0#u32 ∧ limb x 4 = 0#u32

private theorem basis_value_f {K : Type} [Field K] {f : Polynomial K} (h : f ≠ 0)
    {n : ℕ} (d : f.natDegree = n) (x : Fin n → K) :
    (Payload.basis h d).symm x =
      ∑ i : Fin n, algebraMap K (AdjoinRoot f) (x i) * (AdjoinRoot.root f) ^ i.val := by
  subst n
  let b := AdjoinRoot.powerBasis h
  have eq : b.dim = f.natDegree := AdjoinRoot.powerBasis_dim h
  let e := finCongr eq
  change b.basis.equivFun.symm (fun i => x (e i)) = _
  rw [Module.Basis.equivFun_symm_apply, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  rw [PowerBasis.basis_eq_pow, Algebra.smul_def]
  rfl

private theorem quintic_coords (x : Quintic) :
    Payload.quinticBasis (absF x) = fun i : Fin 5 => absM31 (limb x i.val) := by
  apply Payload.quinticBasis.symm.injective
  rw [Equiv.symm_apply_apply, Payload.quinticBasis, basis_value_f]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, Nat.reduceAdd,
    pow_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold absF eval5
  simp only [← add_assoc]

theorem upperZero_iff_excluded (x : Quintic) (hx : CanonF x) :
    UpperZero x ↔ absF x ∈ Record.excluded := by
  rw [Record.excluded, Finset.mem_image]
  constructor
  · rintro ⟨a, b, c, d⟩
    refine ⟨absM31 (limb x 0), Finset.mem_univ _, ?_⟩
    simp [absF, a, b, c, d, absM31, eval5]
  · rintro ⟨a, _, e⟩
    let v : Fin 5 → M := fun i => if i = 0 then a else 0
    have hcoords : Payload.quinticBasis (absF x) = v := by
      apply Payload.quinticBasis.symm.injective
      rw [Equiv.symm_apply_apply, ← e, Payload.quinticBasis, basis_value_f]
      simp [Fin.sum_univ_five, v]
    rw [quintic_coords] at hcoords
    have zero_at (i : Fin 5) (h : CanonM31 (limb x i.val)) (hi : v i = 0) : limb x i.val = 0#u32 := by
      have hf : absM31 (limb x i.val) = 0 := (congrFun hcoords i).trans hi
      apply UScalar.val_eq_imp
      have hz := congrArg ZMod.val hf
      rw [absM31, ZMod.val_natCast, Nat.mod_eq_of_lt h, ZMod.val_zero] at hz
      exact hz
    obtain ⟨_, b, c, d, f⟩ := hx
    exact ⟨zero_at 1 b rfl, zero_at 2 c rfl, zero_at 3 d rfl, zero_at 4 f rfl⟩

theorem upper_zero_or_iff (x : Quintic) :
    (((limb x 1 ||| limb x 2) ||| limb x 3) ||| limb x 4) = 0#u32 ↔ UpperZero x := by
  have eq0 (u : U32) : u = 0#u32 ↔ u.val = 0 :=
    ⟨fun h => congrArg UScalar.val h, fun h => UScalar.val_eq_imp _ _ h⟩
  have both (a b : ℕ) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro e
      constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
        have h := congrArg (fun n => Nat.testBit n i) e <;> simp at h ⊢
      · exact h.1
      · exact h.2
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [UpperZero, eq0, UScalar.val_or, both, and_assoc]

theorem f_sq_add_one_ne_zero (t : F) : t ^ 2 + 1 ≠ 0 := by
  intro e
  have sqr : IsSquare (-1 : F) := ⟨t, by rw [← sq, eq_neg_of_add_eq_zero_left e]⟩
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [card_f]; exact pow_ne_zero _ prime_p.ne_zero)
  let _ := Fintype.ofFinite F
  apply FiniteField.isSquare_neg_one_iff.mp sqr
  rw [← Nat.card_eq_fintype_card, card_f]
  exact (show p ≡ 3 [MOD 4] by decide).pow 5 |>.trans (by decide : 3 ^ 5 ≡ 3 [MOD 4])

def OnCircleF (a : F) (u : QuinticCirclePoint) : Prop :=
  CanonF u.x ∧ CanonF u.y ∧ absF u.x = (1 - a ^ 2) / (a ^ 2 + 1) ∧ absF u.y = (a + a) / (a ^ 2 + 1)

theorem circle_point_from_param_f_refines (hopt : OptionTrySpec) (x : Quintic) (hx : CanonF x) :
    ∃ r : Option QuinticCirclePoint,
      circle_point_from_param_f x = Result.ok r ∧
      (r = none ↔ absF x ∈ Record.excluded) ∧
      ∀ u, r = some u → OnCircleF (absF x) u := by
  by_cases bad : absF x ∈ Record.excluded
  · refine ⟨none, ?_, by simp [bad], by simp⟩
    simp only [circle_point_from_param_f, idx1, idx2, idx3, idx4, bind_ok, bind_lift,
      upper_zero_or_iff, upperZero_iff_excluded x hx, bad, ↓reduceIte]
  · have one_c : CanonF Quintic.ONE ∧ absF Quintic.ONE = 1 := by
      rw [Quintic.ONE]
      refine ⟨by unfold CanonF CanonM31; decide, ?_⟩
      simp [absF, limb, absM31, eval5]
    obtain ⟨s, es, cs, rs⟩ := f_square x hx
    obtain ⟨d, ed, cd, rd⟩ := f_add s Quintic.ONE cs one_c.1
    rw [rs, one_c.2] at rd
    obtain ⟨r, er, rr, cr⟩ := f_try_inv d cd
    unfold Quintic.try_inv at er
    rw [rd, ite_eq_right (f_sq_add_one_ne_zero _)] at rr
    cases r with
    | none => contradiction
    | some v =>
      have cv := cr v rfl
      have rv := Option.some.inj rr
      obtain ⟨a, ea, ca, ra⟩ := f_sub Quintic.ONE s one_c.1 cs
      obtain ⟨b, eb, cb, rb⟩ := f_add x x hx hx
      obtain ⟨u, eu, cu, ru⟩ := f_mul a v ca cv
      obtain ⟨w, ew, cw, rw'⟩ := f_mul b v cb cv
      refine ⟨some ⟨u, w⟩, ?_, by simp [bad], ?_⟩
      · simp only [circle_point_from_param_f, idx1, idx2, idx3, idx4, bind_ok, bind_lift,
          upper_zero_or_iff, upperZero_iff_excluded x hx, bad, ↓reduceIte, es, ed, er,
          hopt.1, ea, Quintic.double, eb, eu, ew]
      · intro z ez; cases ez
        exact ⟨cu, cw, by rw [ru, ra, one_c.2, rs, rv, div_eq_mul_inv],
               by rw [rw', rb, rv, div_eq_mul_inv]⟩

/-! ### 3. `sample_ood_f_simul` refinement (reusing `ProverTranscript` + porting `Simul.lean`) -/

def oodRow27Key (state : Block) (data : Slice U8) : Bytes :=
  octets (value state) ++ [0, 187] ++ bytes data.val

def oodAttemptKey (d : Block) (k : U8) (c : ℕ) : Bytes :=
  octets (value d) ++ [1, byte k, c.toUInt8]

def oodParam (O : Bytes → Block) (d : Block) (k : U8) (c : ℕ) : F :=
  RO.reduce sampleBasis (value (O (oodAttemptKey d k c)))

def oodMiss (O : Bytes → Block) (d : Block) (k : U8) (start stop : ℕ) : Prop :=
  ∀ n, start ≤ n → n < stop → oodParam O d k n ∈ Record.excluded

def oodFirst (O : Bytes → Block) (d : Block) (k : U8) (start : ℕ) (c : U8)
    (u : QuinticCirclePoint) : Prop :=
  start ≤ c.val ∧ c.val < 16 ∧ oodMiss O d k start c.val ∧
    oodParam O d k c.val ∉ Record.excluded ∧ OnCircleF (oodParam O d k c.val) u

def oodStateKey (d : Block) (a b c : U8) : Bytes :=
  octets (value d) ++ [2, byte a, byte b, byte c]

def sameCirclePt (a b : QuinticCirclePoint) : Prop :=
  a.x.val = b.x.val ∧ a.y.val = b.y.val

def distinctCirclePts (u v w : QuinticCirclePoint) : Prop :=
  ¬ sameCirclePt u v ∧ ¬ sameCirclePt u w ∧ ¬ sameCirclePt v w

private def oodBump (c : U8) : U8 := U8.wrapping_add c 1#u8
private def oodDrawIx (k : U8) : Usize := UScalar.cast .Usize k
private abbrev oodSet3 {α : Type} (x : Array α 3#usize) (k : U8) (u : α) : Array α 3#usize :=
  Aeneas.Std.Array.set x (oodDrawIx k) u
private abbrev oodTriple {α : Type} (u v w : α) : Array α 3#usize :=
  Array.make 3#usize [u, v, w]

private theorem oodDrawIx_val (k : U8) (hk : k.val < 3) : (oodDrawIx k).val = k.val := by
  unfold oodDrawIx
  exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_big k.val (by omega))

private theorem oodSet3_three {α : Type} (a : Array α 3#usize) (u v w : α) :
    oodSet3 (oodSet3 (oodSet3 a 0#u8 u) 1#u8 v) 2#u8 w = oodTriple u v w := by
  apply Aeneas.Std.Array.ext
  have len : a.val.length = 3 := a.property
  simp only [oodSet3, Aeneas.Std.Array.set_val_eq,
    oodDrawIx_val 0#u8 (by decide), oodDrawIx_val 1#u8 (by decide), oodDrawIx_val 2#u8 (by decide),
    UScalar.ofNatCore_val_eq, oodTriple, Array.make_val]
  generalize a.val = xs at len ⊢
  match xs with
  | [_, _, _] => rfl
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at len

private theorem monad_bind_ok_local {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := bind_ok x f

private theorem allM_u32_zip : ∀ (xs ys : List U32), xs.length = ys.length →
    List.allM (m := Result) (fun x : U32 × U32 => do
      let b ← liftFun2 core.cmp.impls.PartialEqU32.ne x.1 x.2
      Result.ok (decide (¬b = true))) (xs.zip ys) = Result.ok (decide (xs = ys))
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    rw [List.zip_cons_cons, List.allM_cons]
    have h1 : (do
        let b ← liftFun2 core.cmp.impls.PartialEqU32.ne x y
        Result.ok (decide (¬b = true))) = Result.ok (decide (x = y)) := by
      by_cases hxy : x = y
      · subst hxy; simp [liftFun2, core.cmp.impls.PartialEqU32.ne]
      · simp [liftFun2, core.cmp.impls.PartialEqU32.ne, hxy]
    rw [h1, monad_bind_ok_local]
    by_cases hxy : x = y
    · subst hxy
      simp only [decide_true, ↓reduceIte]
      exact (allM_u32_zip xs ys (by simpa using h)).trans (by simp)
    · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, false_and]
      rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem point_compare_refines (a b : QuinticCirclePoint) :
    ∃ z : Bool,
      QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq a b = Result.ok z ∧
      (z = true ↔ sameCirclePt a b) := by
  have hq (x y : Quintic) :
      Quintic.Insts.CoreCmpPartialEqQuintic.eq x y = Result.ok (decide (x.val = y.val)) := by
    unfold Quintic.Insts.CoreCmpPartialEqQuintic.eq core.array.equality.PartialEqArray.eq
    have len : x.val.length = y.val.length := by rw [x.property, y.property]
    simp only [len, ↓reduceIte]
    exact allM_u32_zip x.val y.val len
  by_cases hx : a.x.val = b.x.val
  · exact ⟨decide (a.y.val = b.y.val), by
      simp only [QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq,
        hq, bind_ok, decide_eq_true_eq, hx, ↓reduceIte], by simp [sameCirclePt, hx]⟩
  · exact ⟨false, by
      simp only [QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq,
        hq, bind_ok, decide_eq_true_eq, hx, ↓reduceIte], by simp [sameCirclePt, hx]⟩

private theorem ood_retry_loop_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (hopt : OptionTrySpec)
    (d : Block) (k c : U8) (buf : Array U8 36#usize) (old : Block)
    (pts : Array QuinticCirclePoint 3#usize) (ct : Array U8 3#usize)
    (hpref : buf.val.take 34 = d.val ++ [1#u8, k]) (hk : k.val < 3) (hc : c.val ≤ 16) :
    ∃ v b, v.val.take 34 = d.val ++ [1#u8, k] ∧
      ((oodMiss O d k c.val 16 ∧
        sample_ood_f_simul_loop0_loop0 inst hash buf old pts ct k c = Result.ok (v, b, pts, ct, false)) ∨
       ∃ u j, oodFirst O d k c.val j u ∧
        sample_ood_f_simul_loop0_loop0 inst hash buf old pts ct k c =
          Result.ok (v, b, oodSet3 pts k u, oodSet3 ct k j, true)) := by
  generalize hfuel : 16 - c.val = fuel
  induction fuel generalizing c buf old with
  | zero =>
    have hc16 : c.val = 16 := by omega
    have hstop : ¬ c < OOD_MAX_ATTEMPTS := by rw [OOD_MAX_ATTEMPTS]; exact Nat.not_lt.mpr hc16.ge
    refine ⟨buf, old, hpref, Or.inl ⟨fun n h1 h2 => by omega, ?_⟩⟩
    unfold sample_ood_f_simul_loop0_loop0; rw [loop]
    simp only [sample_ood_f_simul_loop0_loop0.body, hstop, ↓reduceIte, bind_ok]
  | succ fuel ih =>
    have hlt : c.val < 16 := by omega
    obtain ⟨buf1, t, hpref1, hct, habst, hbody_eq⟩ :=
      sample_ood_attempt_hash_refines inst hash O hO pts ct k c hlt buf d old hpref
    obtain ⟨o, ho_ok, ho_none, ho_some⟩ := circle_point_from_param_f_refines hopt t hct
    have hparam : absF t = oodParam O d k c.val := by
      rw [habst]; unfold oodParam oodAttemptKey; rfl
    cases o with
    | none =>
      have hbad : oodParam O d k c.val ∈ Record.excluded := hparam ▸ ho_none.mp rfl
      have hstep : sample_ood_f_simul_loop0_loop0.body inst hash pts ct k buf old c =
          Result.ok (ControlFlow.cont (buf1, O (octets (value d) ++ [1, byte k, byte c]), oodBump c)) := by
        rw [hbody_eq, ho_ok, bind_ok]; rfl
      have hbval : (oodBump c).val = c.val + 1 := by
        unfold oodBump; rw [U8.wrapping_add_val_eq, UScalar.size_def]
        exact Nat.mod_eq_of_lt (by change c.val + 1 < 256; omega)
      obtain ⟨w, b, hprefw, htail⟩ :=
        ih (oodBump c) buf1 (O (octets (value d) ++ [1, byte k, byte c])) hpref1 (by omega) (by omega)
      have hextend (l : ℕ) (hm : oodMiss O d k (oodBump c).val l) : oodMiss O d k c.val l := by
        intro n h1 h2
        by_cases heq : n = c.val
        · exact heq.symm ▸ hbad
        · exact hm n (by omega) h2
      refine ⟨w, b, hprefw, ?_⟩
      unfold sample_ood_f_simul_loop0_loop0 at htail ⊢; rw [loop]
      dsimp only; rw [hstep, bind_ok]
      rcases htail with ⟨hm, hrun⟩ | ⟨u, j, ⟨h1, h2, hm, hok, hpt⟩, hrun⟩
      · exact Or.inl ⟨hextend _ hm, hrun⟩
      · exact Or.inr ⟨u, j, ⟨by omega, h2, hextend _ hm, hok, hpt⟩, hrun⟩
    | some u =>
      have hgood : oodParam O d k c.val ∉ Record.excluded := by
        rw [← hparam]; intro hc'; cases (ho_none.mpr hc')
      have hpt : OnCircleF (oodParam O d k c.val) u := hparam ▸ ho_some u rfl
      have hix : (oodDrawIx k).val < 3 := by rw [oodDrawIx_val k hk]; exact hk
      have hup1 : Array.update pts (oodDrawIx k) u = Result.ok (oodSet3 pts k u) := by
        have hlen : (oodDrawIx k).val < pts.val.length := by rw [pts.property]; exact hix
        simp [Array.update, oodSet3, Aeneas.Std.Array.set, List.getElem?_eq_getElem hlen]
      have hup2 : Array.update ct (oodDrawIx k) c = Result.ok (oodSet3 ct k c) := by
        have hlen : (oodDrawIx k).val < ct.val.length := by rw [ct.property]; exact hix
        simp [Array.update, oodSet3, Aeneas.Std.Array.set, List.getElem?_eq_getElem hlen]
      have hstep : sample_ood_f_simul_loop0_loop0.body inst hash pts ct k buf old c =
          Result.ok (ControlFlow.done (buf1, O (octets (value d) ++ [1, byte k, byte c]),
            oodSet3 pts k u, oodSet3 ct k c, true)) := by
        rw [hbody_eq, ho_ok, bind_ok]
        simp only [oodDrawIx] at hup1 hup2
        simp only [hup1, hup2, bind_ok]
      refine ⟨buf1, O (octets (value d) ++ [1, byte k, byte c]), hpref1,
        Or.inr ⟨u, c, ⟨le_rfl, hlt, fun n h1 h2 => by omega, hgood, hpt⟩, ?_⟩⟩
      unfold sample_ood_f_simul_loop0_loop0; rw [loop]
      dsimp only; rw [hstep, bind_ok]

private theorem ood_draw_loop_step {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (hopt : OptionTrySpec)
    (d : Block) (k : U8) (buf : Array U8 36#usize) (old : Block)
    (pts : Array QuinticCirclePoint 3#usize) (ct : Array U8 3#usize)
    (hpref : buf.val.take 33 = d.val ++ [1#u8]) (hk : k.val < 3) :
    (oodMiss O d k 0 16 ∧ sample_ood_f_simul_loop0 inst hash buf old pts ct k = Result.ok none) ∨
    ∃ u j v b, oodFirst O d k 0 j u ∧ v.val.take 33 = d.val ++ [1#u8] ∧
      sample_ood_f_simul_loop0 inst hash buf old pts ct k =
        sample_ood_f_simul_loop0 inst hash v b (oodSet3 pts k u) (oodSet3 ct k j) (oodBump k) := by
  obtain ⟨w, ew, rw'⟩ := set_byte buf 33#usize k (by decide)
  have hlen36 : buf.val.length = 36 := buf.property
  have hpref_w : w.val.take 34 = d.val ++ [1#u8, k] := by
    have htake33 : w.val.take 33 = d.val ++ [1#u8] := by
      rw [rw', List.take_set_of_le (by decide), hpref]
    have h33 : w.val[33]? = some k := by
      rw [rw', show (33#usize).val = 33 from rfl, List.getElem?_set_self (by omega)]
    rw [show (34 : ℕ) = 33 + 1 from rfl, List.take_add_one, htake33, h33]
    simp [List.append_assoc]
  obtain ⟨v, b, hpref_v, hpost⟩ :=
    ood_retry_loop_refines inst hash O hO hopt d k 0#u8 w old pts ct hpref_w hk (by decide)
  have hlt : k < 3#u8 := hk
  rcases hpost with ⟨hm, hrun⟩ | ⟨u, j, hf, hrun⟩
  · refine Or.inl ⟨hm, ?_⟩
    have hbody : sample_ood_f_simul_loop0.body inst hash buf old pts ct k =
        Result.ok (ControlFlow.done none) := by
      unfold sample_ood_f_simul_loop0.body
      rw [ite_eq_left hlt, ew, bind_ok, hrun, bind_ok]; rfl
    unfold sample_ood_f_simul_loop0; rw [loop]; dsimp only
    rw [hbody, bind_ok]
  · have hpref_v33 : v.val.take 33 = d.val ++ [1#u8] := by
      have h1 := congrArg (List.take 33) hpref_v
      rw [List.take_take, Nat.min_eq_left (by decide)] at h1
      have hd32 : d.val.length = 32 := d.property
      have hsplit : d.val ++ [1#u8, k] = (d.val ++ [1#u8]) ++ [k] := by simp [List.append_assoc]
      rw [h1, hsplit, List.take_append_of_le_length (by simp [hd32]), List.take_of_length_le (by simp [hd32])]
    refine Or.inr ⟨u, j, v, b, hf, hpref_v33, ?_⟩
    have hbody : sample_ood_f_simul_loop0.body inst hash buf old pts ct k =
        Result.ok (ControlFlow.cont (v, b, oodSet3 pts k u, oodSet3 ct k j, oodBump k)) := by
      unfold sample_ood_f_simul_loop0.body
      rw [ite_eq_left hlt, ew, bind_ok, hrun, bind_ok]
      exact bind_lift (k.wrapping_add 1#u8) _
    unfold sample_ood_f_simul_loop0; rw [loop]; dsimp only
    rw [hbody, bind_ok]

private theorem ood_draw_finish {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (d : Block) (buf : Array U8 36#usize) (old : Block)
    (hpref : buf.val.take 33 = d.val ++ [1#u8])
    (u v w : QuinticCirclePoint) (a b c : U8) :
    sample_ood_f_simul_loop0 inst hash buf old (oodTriple u v w) (oodTriple a b c) 3#u8 =
      Result.ok (if distinctCirclePts u v w then some (oodTriple u v w, O (oodStateKey d a b c)) else none) := by
  obtain ⟨p, ep, rp⟩ := point_compare_refines u v
  obtain ⟨q, eq, rq⟩ := point_compare_refines u w
  obtain ⟨r, er, rr⟩ := point_compare_refines v w
  have hpref32 : buf.val.take 32 = d.val := by
    have h1 := congrArg (List.take 32) hpref
    rw [List.take_take, Nat.min_eq_left (by decide)] at h1
    have hd32 : d.val.length = 32 := d.property
    rw [h1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hnot3 : ¬ (3#u8 < 3#u8) := by decide
  have hu0 : Array.index_usize (oodTriple u v w) 0#usize = Result.ok u := rfl
  have hu1 : Array.index_usize (oodTriple u v w) 1#usize = Result.ok v := rfl
  have hu2 : Array.index_usize (oodTriple u v w) 2#usize = Result.ok w := rfl
  unfold sample_ood_f_simul_loop0; rw [loop]; dsimp only
  by_cases hd : distinctCirclePts u v w
  · have hp : p = false := by cases p <;> simp_all [distinctCirclePts]
    have hq : q = false := by cases q <;> simp_all [distinctCirclePts]
    have hr : r = false := by cases r <;> simp_all [distinctCirclePts]
    rw [hp] at ep; rw [hq] at eq; rw [hr] at er
    have hfin := sample_ood_finalize_hash_refines inst hash O hO buf d old
      (oodTriple u v w) u v w a b c hpref32 rfl rfl ep eq er
    rw [hfin, bind_ok, ite_eq_left hd]; rfl
  · rw [ite_eq_right hd]
    unfold sample_ood_f_simul_loop0.body
    simp only [hnot3, ↓reduceIte, hu0, hu1, hu2, bind_ok]
    rw [ep, bind_ok]
    cases p with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eq, bind_ok]
      cases q with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [er, bind_ok]
        cases r with
        | true => simp
        | false =>
          exfalso; apply hd
          exact ⟨fun h => Bool.false_ne_true (rp.mpr h), fun h => Bool.false_ne_true (rq.mpr h),
                 fun h => Bool.false_ne_true (rr.mpr h)⟩

/-- **Headline `sample_ood_f_simul` refinement**: matches the verifier's `Simul.simultaneous`
for any `DigestSpec inst hash O`. -/
theorem sample_ood_f_simul_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (hopt : OptionTrySpec)
    (state : Block) (r27 : Slice U8) :
    let d := O (oodRow27Key state r27)
    let r := sample_ood_f_simul inst state r27 hash
    (oodMiss O d 0#u8 0 16 ∧ r = Result.ok none) ∨
    ∃ u a, oodFirst O d 0#u8 0 a u ∧ ((oodMiss O d 1#u8 0 16 ∧ r = Result.ok none) ∨
    ∃ v b, oodFirst O d 1#u8 0 b v ∧ ((oodMiss O d 2#u8 0 16 ∧ r = Result.ok none) ∨
    ∃ w c, oodFirst O d 2#u8 0 c w ∧
      r = Result.ok (if distinctCirclePts u v w then some (oodTriple u v w, O (oodStateKey d a b c)) else none))) := by
  dsimp only
  let d := O (oodRow27Key state r27)
  -- Step 0: absorb row 27 into buf[0..32] and set buf[32] = 1
  obtain ⟨s, back, ea, ca, ra⟩ := prefix_copy (Array.repeat 34#usize 0#u8) (by decide) state
  let hdr1 := back (Array.to_slice state)
  obtain ⟨hdr2, ey, ry⟩ := set_byte hdr1 32#usize 0#u8 (by decide)
  obtain ⟨hdr3, ez, rz⟩ := set_byte hdr2 33#usize (U8.wrapping_add 160#u8 27#u8) (by decide)
  have hhdr1 : hdr1.val = state.val ++ [0#u8, 0#u8] := by
    change (back (Array.to_slice state)).val = _
    change (back (Array.to_slice state)).val = state.val ++ (Array.repeat 34#usize 0#u8).val.drop 32 at ra
    rw [ra, Array.repeat_val, List.drop_replicate]; rfl
  have hkey : keyBytes (Array.to_slice (Array.make 2#usize [Array.to_slice hdr3, r27])) = oodRow27Key state r27 := by
    have hsl : state.val.length = 32 := state.property
    rw [key_two, Array.val_to_slice, rz, ry, hhdr1]
    rw [List.set_append, ite_eq_right (by change ¬ 32 < state.val.length; omega)]
    rw [List.set_append, ite_eq_right (by change ¬ 33 < state.val.length; omega)]
    rw [show (32#usize).val - state.val.length = 0 by change 32 - state.val.length = 0; omega]
    rw [show (33#usize).val - state.val.length = 1 by change 33 - state.val.length = 1; omega]
    simp only [List.set, bytes_append, octets_value, oodRow27Key]; rfl
  have hstart : ∃ buf0 : Array U8 36#usize,
      buf0.val.take 33 = d.val ++ [1#u8] ∧
      sample_ood_f_simul inst state r27 hash =
        sample_ood_f_simul_loop0 inst hash buf0 (Array.repeat 32#usize 0#u8)
          (Array.repeat 3#usize { x := Quintic.ZERO, y := Quintic.ZERO }) (Array.repeat 3#usize 0#u8) 0#u8 := by
    have hfinal (q : Array U8 36#usize) (hq : q.val = d.val ++ [0#u8, 0#u8, 0#u8, 0#u8]) :
        ∃ v, Array.update q 32#usize 1#u8 = Result.ok v ∧ v.val.take 33 = d.val ++ [1#u8] := by
      obtain ⟨v, ev, rv⟩ := set_byte q 32#usize 1#u8 (by decide)
      have hdl : d.val.length = 32 := d.property
      have hv_val : v.val = d.val ++ [1#u8, 0#u8, 0#u8, 0#u8] := by
        rw [rv, hq, List.set_append, ite_eq_right (by change ¬ 32 < d.val.length; omega)]
        rw [show (32#usize).val - d.val.length = 0 by change 32 - d.val.length = 0; omega]; rfl
      refine ⟨v, ev, ?_⟩
      rw [hv_val, show d.val ++ [1#u8, 0#u8, 0#u8, 0#u8] = (d.val ++ [1#u8]) ++ [0#u8, 0#u8, 0#u8] by
          simp [List.append_assoc]]
      have hl : (d.val ++ [1#u8]).length = 33 := by simp [hdl]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    unfold sample_ood_f_simul
    dsimp only [hdr1] at ey
    simp only [ea, ca, ey, ez, Aeneas.Std.uncurry, bind_ok, bind_lift, hO.2, hkey]
    simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Array.to_slice, Array.from_slice,
      Slice.len, Slice.length, core.array.TryFromMutArraySlice.try_from, core.result.Result.unwrap.mut,
      Usize.ofNatCore, List.setSlice!]
    generalize hq_eq : Aeneas.Std.Array.from _ _ = q
    obtain ⟨v, ev, rv⟩ := hfinal q (by
      rw [← hq_eq, Array.from_val, List.take_of_length_le (by simp)])
    rw [ev, bind_ok]
    exact ⟨v, rv, rfl⟩
  obtain ⟨buf0, hpref0, hstart_eq⟩ := hstart
  rw [hstart_eq]
  rcases ood_draw_loop_step inst hash O hO hopt d 0#u8 buf0 _ _ _ hpref0 (by decide) with
    hfail | ⟨u, a, v0, b0, hf0, hpref1, hstep1⟩
  · exact Or.inl hfail
  refine Or.inr ⟨u, a, hf0, ?_⟩
  rw [hstep1, show oodBump 0#u8 = 1#u8 by decide]
  rcases ood_draw_loop_step inst hash O hO hopt d 1#u8 v0 b0 _ _ hpref1 (by decide) with
    hfail | ⟨v, b, v1, b1, hf1, hpref2, hstep2⟩
  · exact Or.inl hfail
  refine Or.inr ⟨v, b, hf1, ?_⟩
  rw [hstep2, show oodBump 1#u8 = 2#u8 by decide]
  rcases ood_draw_loop_step inst hash O hO hopt d 2#u8 v1 b1 _ _ hpref2 (by decide) with
    hfail | ⟨w, c, v2, b2, hf2, hpref3, hstep3⟩
  · exact Or.inl hfail
  refine Or.inr ⟨w, c, hf2, ?_⟩
  rw [hstep3, show oodBump 2#u8 = 3#u8 by decide, oodSet3_three, oodSet3_three,
      ood_draw_finish inst hash O hO d v2 b2 hpref3 u v w a b c]

/-! ### 4. `TranscriptF5.sample_affine_g` refinement (porting `AffineStep.lean` & `Affine.lean`) -/

def affineKey (d : Block) (i : ℕ) (k : UInt8) : Bytes :=
  octets (value d) ++ [1, i.toUInt8, k]

def pairedCoin (x y : Block) : G :=
  algebraMap F G (RO.reduce sampleBasis (value x)) +
    AdjoinRoot.root (quadratic F) * algebraMap F G (RO.reduce sampleBasis (value y))

def affineWeight (O : Bytes → Block) (d : Block) (i : ℕ) : G :=
  if i = 0 then 1 else pairedCoin (O (affineKey d i 0)) (O (affineKey d i 1))

def AffineBatchInv (O : Bytes → Block) (d : Block) (out : Array Decic 30#usize) (n : ℕ) : Prop :=
  ∀ i < n, ∃ z, out.val[i]? = some z ∧ CanonG z ∧ absG z = affineWeight O d i

private def affineInc (j : Usize) : Usize := Usize.wrapping_add j 1#usize

private theorem affine_batch_next {O : Bytes → Block} {d : Block}
    {out : Array Decic 30#usize} {j : Usize}
    (pre : AffineBatchInv O d out j.val) (lt : j.val < 30)
    {z : Decic} (hz : CanonG z) (he : absG z = affineWeight O d j.val) :
    ∃ out' : Array Decic 30#usize,
      Array.update out j z = Result.ok out' ∧ AffineBatchInv O d out' (j.val + 1) := by
  have hlen : j.val < out.val.length := by rw [out.property]; exact lt
  refine ⟨Aeneas.Std.Array.set out j z, by simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hlen], ?_⟩
  intro i hi
  rw [Aeneas.Std.Array.set_val_eq]
  by_cases eq : j.val = i
  · rw [← eq]; exact ⟨z, by rw [List.getElem?_set_self hlen], hz, he⟩
  · rw [List.getElem?_set_ne eq]; exact pre i (by omega)

private theorem affine_loop_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (d : Block) (buf : Array U8 35#usize) (b0 b1 : Block) (out : Array Decic 30#usize) (j : Usize)
    (hpref : buf.val.take 33 = d.val ++ [1#u8])
    (pre : AffineBatchInv O d out j.val) (lo : 0 < j.val) (le : j.val ≤ 30) :
    ∃ (v : Array U8 35#usize) (u : Array Decic 30#usize),
      TranscriptF5.sample_affine_g_loop inst hash buf b0 b1 out j = Result.ok (v, u) ∧
      v.val.take 33 = d.val ++ [1#u8] ∧
      AffineBatchInv O d u 30 := by
  generalize he : 30 - j.val = rem
  induction rem generalizing buf b0 b1 out j with
  | zero =>
    have h30 : j.val = 30 := by omega
    refine ⟨buf, out, ?_, hpref, h30 ▸ pre⟩
    unfold TranscriptF5.sample_affine_g_loop; rw [loop]; dsimp only
    unfold TranscriptF5.sample_affine_g_loop.body
    simp only [COLS, show ¬ j < 30#usize from Nat.not_lt.mpr h30.ge, ↓reduceIte, bind_ok]
  | succ rem ih =>
    have hlt : j.val < 30 := by omega
    let t := UScalar.cast .U8 j
    have hcast : t.val = j.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change j.val < 256; omega)
    obtain ⟨p, ep, rp⟩ := set_byte buf 33#usize t (by decide)
    obtain ⟨q, eq, rq⟩ := set_byte p 34#usize 0#u8 (by decide)
    obtain ⟨v, ev, rv⟩ := set_byte q 34#usize 1#u8 (by decide)
    have hblen : buf.val.length = 35 := buf.property
    have hsplit : buf.val = d.val ++ [1#u8] ++ buf.val.drop 33 := by
      rw [← hpref, List.take_append_drop]
    have hdlen : (buf.val.drop 33).length = 2 := by simp [hblen]
    obtain ⟨x0, x1, hdrop⟩ : ∃ x0 x1, buf.val.drop 33 = [x0, x1] := by
      match h : buf.val.drop 33 with
      | [x0, x1] => exact ⟨x0, x1, rfl⟩
      | [] | [_] | _ :: _ :: _ :: _ => simp [h] at hdlen
    have hbuf_eq : buf.val = d.val ++ [1#u8, x0, x1] := by
      rw [hsplit, hdrop]; simp [List.append_assoc]
    have hdl : d.val.length = 32 := d.property
    have hq_val : q.val = d.val ++ [1#u8, t, 0#u8] := by
      rw [rq, rp, hbuf_eq]
      rw [List.set_append, ite_eq_right (by change ¬ 33 < d.val.length; omega)]
      rw [List.set_append, ite_eq_right (by change ¬ 34 < d.val.length; omega)]
      rw [show (33#usize).val - d.val.length = 1 by change 33 - d.val.length = 1; omega]
      rw [show (34#usize).val - d.val.length = 2 by change 34 - d.val.length = 2; omega]; rfl
    have hv_val : v.val = d.val ++ [1#u8, t, 1#u8] := by
      rw [rv, hq_val, List.set_append, ite_eq_right (by change ¬ 34 < d.val.length; omega)]
      rw [show (34#usize).val - d.val.length = 2 by change 34 - d.val.length = 2; omega]; rfl
    have hq_bytes : bytes q.val = affineKey d j.val 0 := by
      unfold affineKey; rw [hq_val, bytes_append, ← octets_value, ← hcast]; rfl
    have hv_bytes : bytes v.val = affineKey d j.val 1 := by
      unfold affineKey; rw [hv_val, bytes_append, ← octets_value, ← hcast]; rfl
    obtain ⟨z, ez, cz, rz⟩ := ordinary_sample_g_refines (O (affineKey d j.val 0)) (O (affineKey d j.val 1))
    obtain ⟨u, eu, pu⟩ := affine_batch_next pre hlt cz (by rw [affineWeight, ite_eq_right lo.ne']; exact rz)
    have hstep : TranscriptF5.sample_affine_g_loop.body inst hash buf b0 b1 out j =
        Result.ok (ControlFlow.cont (v, O (affineKey d j.val 0), O (affineKey d j.val 1), u, affineInc j)) := by
      unfold TranscriptF5.sample_affine_g_loop.body
      dsimp only [t] at ep
      simp only [COLS, show j < 30#usize from hlt, ↓reduceIte, ep, eq, ev, bind_lift, bind_ok,
        hO.2, key_one, Array.val_to_slice, hq_bytes, hv_bytes, ez, eu, affineInc]
    have hnext : (affineInc j).val = j.val + 1 := next_val j 30#usize hlt
    have hv_pref : v.val.take 33 = d.val ++ [1#u8] := by
      rw [hv_val, show d.val ++ [1#u8, t, 1#u8] = (d.val ++ [1#u8]) ++ [t, 1#u8] by simp [List.append_assoc]]
      have hl33 : (d.val ++ [1#u8]).length = 33 := by simp [hdl]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    obtain ⟨w, out', htail, hw_pref, hout'⟩ :=
      ih v (O (affineKey d j.val 0)) (O (affineKey d j.val 1)) u (affineInc j)
        hv_pref (by rw [hnext]; exact pu) (by omega) (by omega) (by omega)
    refine ⟨w, out', ?_, hw_pref, hout'⟩
    unfold TranscriptF5.sample_affine_g_loop; rw [loop]; dsimp only
    rw [hstep, bind_ok]; exact htail

/-- **Headline `TranscriptF5.sample_affine_g` refinement**: produces 30 canonical `Decic` weights
(`w[0] = 1`, `w[i] = pairedCoin (O (affineKey d i 0)) (O (affineKey d i 1))`) and advances state
to `O (d ++ [2])`. -/
theorem transcript_sample_affine_g_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (O : Bytes → Block)
    (st : TranscriptF5 H) (hO : DigestSpec inst st.hash O)
    (row : U8) (payload : Slice U8) (hlen : payload.val.length < 2 ^ 32) :
    let d := O (transcriptAbsorbKey st.state row payload)
    ∃ out : Array Decic 30#usize,
      TranscriptF5.sample_affine_g inst st row payload =
        Result.ok (out, { st with state := O (octets (value d) ++ [2]) }) ∧
      AffineBatchInv O d out 30 := by
  dsimp only
  let d := O (transcriptAbsorbKey st.state row payload)
  obtain ⟨a, back, ea, ca, ra⟩ := prefix_copy (Array.repeat 35#usize 0#u8) (by decide) d
  obtain ⟨p, ep, rp⟩ := set_byte (back (Array.to_slice d)) 32#usize 1#u8 (by decide)
  have hdl : d.val.length = 32 := d.property
  have hp_val : p.val = d.val ++ [1#u8, 0#u8, 0#u8] := by
    rw [rp, ra, Array.repeat_val, List.drop_replicate, List.set_append,
        ite_eq_right (by change ¬ 32 < d.val.length; omega)]
    rw [show (32#usize).val - d.val.length = 0 by change 32 - d.val.length = 0; omega]; rfl
  have hp_pref : p.val.take 33 = d.val ++ [1#u8] := by
    rw [hp_val, show d.val ++ [1#u8, 0#u8, 0#u8] = (d.val ++ [1#u8]) ++ [0#u8, 0#u8] by simp [List.append_assoc]]
    have hl33 : (d.val ++ [1#u8]).length = 33 := by simp [hdl]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  let empty := Array.repeat 30#usize Decic.ZERO
  obtain ⟨u, eu, pu⟩ := affine_batch_next (O := O) (d := d) (out := empty) (j := 0#usize)
    (by simp [AffineBatchInv]) (by decide) g_one_canon (by rw [g_one_abs, affineWeight]; rfl)
  obtain ⟨v, out, hrun, hv_pref, hout⟩ :=
    affine_loop_refines inst st.hash O hO d p (Array.repeat 32#usize 0#u8) (Array.repeat 32#usize 0#u8)
      u 1#usize hp_pref pu (by decide) (by decide)
  obtain ⟨w, ew, rw'⟩ := set_byte v 32#usize 2#u8 (by decide)
  have hslice : ∃ s : Slice U8,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) w { «end» := 33#usize } = Result.ok s ∧
      s.val = w.val.take 33 := by
    simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index, Array.to_slice, Slice.length, List.slice]
  obtain ⟨s33, es33, rs33⟩ := hslice
  have hs33_bytes : bytes s33.val = octets (value d) ++ [2] := by
    have hv_split : v.val = d.val ++ [1#u8] ++ v.val.drop 33 := by
      rw [← hv_pref, List.take_append_drop]
    rw [rs33, rw', hv_split, List.append_assoc, List.set_append,
        ite_eq_right (by change ¬ 32 < d.val.length; omega)]
    rw [show (32#usize).val - d.val.length = 0 by change 32 - d.val.length = 0; omega]
    simp only [List.cons_append, List.nil_append, List.set]
    have hsplit2 : d.val ++ 2#u8 :: v.val.drop 33 = (d.val ++ [2#u8]) ++ v.val.drop 33 := by
      simp [List.append_assoc]
    rw [hsplit2]
    have hl33 : (d.val ++ [2#u8]).length = 33 := by simp [hdl]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        bytes_append, octets_value]; rfl
  refine ⟨out, ?_, hout⟩
  unfold TranscriptF5.sample_affine_g
  rw [transcript_absorb_refines inst O st hO row payload hlen, bind_ok]
  dsimp only [d, empty] at ca ep eu hrun ew es33
  simp only [ea, ca, ep, eu, hrun, ew, es33, bind_lift, bind_ok, Aeneas.Std.uncurry, hO.2,
    key_one, hs33_bytes]
  rfl

/-! ### 5. `TranscriptF5.queries` refinement (porting `Query`/`Scan`/`Words`/`Blocks`/`Queries`/`LineScan`
and bridging to `Trial.Lines.pick` / `Wire.indices`) -/

abbrev QueryKeys := Array U32 21#usize

def seenQueries (a : QueryKeys) (n : Usize) : List U32 := a.val.take n.val

def QueriesGood (a : QueryKeys) (n : Usize) : Prop :=
  n.val ≤ 21 ∧ (seenQueries a n).Nodup ∧ ∀ c ∈ seenQueries a n, c.val < 2 ^ 21

def blockByte (b : Block) (i : ℕ) : U8 := b.val.getD i 0#u8

def blockWord32 (b : Block) (k : ℕ) : U32 :=
  core.num.U32.from_le_bytes (Array.make 4#usize
    [blockByte b k, blockByte b (k + 1), blockByte b (k + 2), blockByte b (k + 3)])

def queryWord (b : Block) (i : Usize) : U32 :=
  blockWord32 b (4 * i.val) &&&
    U32.wrapping_sub (U32.wrapping_shl 1#u32 (UScalar.cast .U32 TREE_LEVELS)) 1#u32

def queryWords (b : Block) : Usize → ℕ → List U32
  | _, 0 => []
  | i, k + 1 => queryWord b i :: queryWords b (affineInc i) k

def queryAfterBlocks (O : Bytes → Block) : ℕ → Block → Block
  | 0, d => d
  | n + 1, d => queryAfterBlocks O n (O (octets (value d) ++ [2]))

def queryOutputs (O : Bytes → Block) : ℕ → Block → List U32
  | 0, _ => []
  | n + 1, d => queryWords (O (octets (value d) ++ [1])) 0#usize 8 ++
      queryOutputs O n (O (octets (value d) ++ [2]))

def queryResult (u : QueryKeys) (v : Usize) : core.result.Result QueryKeys verifier.Error :=
  if v = 21#usize then .Ok u else .Err .Transcript

/-- Pure list-based scan matching the exact order in which `TranscriptF5.queries` accepts
distinct indices into `accepted[0..accepted_len)`. -/
def scanList {α : Type} [DecidableEq α] : ℕ → List α → List α → List α
  | 0, _, acc => acc
  | _, [], acc => acc
  | n + 1, c :: rest, acc =>
      if acc.length = 21 then acc
      else scanList n rest (if c ∈ acc then acc else acc ++ [c])

private theorem scanList_full {α : Type} [DecidableEq α] (m : ℕ) (xs acc : List α)
    (h : acc.length = 21) : scanList m xs acc = acc := by
  cases m with
  | zero => rfl
  | succ m => cases xs with | nil => rfl | cons c rest => simp [scanList, h]

private theorem scanList_append {α : Type} [DecidableEq α] (k m : ℕ) (xs ys acc : List α)
    (hx : xs.length = k) :
    scanList (k + m) (xs ++ ys) acc = scanList m ys (scanList k xs acc) := by
  induction k generalizing xs acc with
  | zero =>
    cases xs with
    | nil => simp [scanList]
    | cons _ _ => simp at hx
  | succ k ih =>
    cases xs with
    | nil => simp at hx
    | cons c rest =>
      rw [show k + 1 + m = (k + m) + 1 by omega, List.cons_append, scanList, scanList]
      by_cases hfull : acc.length = 21
      · rw [ite_eq_left hfull, ite_eq_left hfull, scanList_full _ _ _ hfull]
      · rw [ite_eq_right hfull, ite_eq_right hfull]
        exact ih rest _ (by simpa using hx)

private theorem block_at_eq (b : Block) (i : Usize) (hi : i.val < 32) :
    Array.index_usize b i = Result.ok (blockByte b i.val) := by
  have h : i.val < b.val.length := by rw [b.property]; exact hi
  simp [Array.index_usize, blockByte, List.getElem?_eq_getElem h]

theorem queryWord_val (b : Block) (i : Usize) (hi : i.val < 8) :
    (queryWord b i).val = Payload.word (bytes b.val) (4 * i.val) % 2 ^ 21 := by
  have hbl : b.val.length = 32 := b.property
  have hmask : (U32.wrapping_sub (U32.wrapping_shl 1#u32 (UScalar.cast .U32 TREE_LEVELS)) 1#u32).val =
      2 ^ 21 - 1 := by
    have he : UScalar.cast .U32 TREE_LEVELS = 21#u32 := by
      apply UScalar.val_eq_imp
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [TREE_LEVELS]; decide), TREE_LEVELS]; rfl
    rw [he]; decide
  unfold queryWord blockWord32
  rw [UScalar.val_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
  rw [codec_u32_from_le_bytes]
  congr 1
  unfold Payload.word
  simp only [Array.make_val, ProverRefine2.bytes, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, byte_val]
  have hget : ∀ d : ℕ, d < 4 →
      (((ProverRefine2.bytes b.val)[4 * i.val + d]?).getD 0).toNat = (blockByte b (4 * i.val + d)).val := by
    intro d hd
    have hlt : 4 * i.val + d < 32 := by omega
    unfold blockByte
    rw [List.getElem?_eq_getElem (by simp [ProverRefine2.bytes, hbl]; omega), Option.getD_some,
        List.getD_eq_getElem _ _ (by rw [hbl]; omega)]
    simp only [ProverRefine2.bytes, List.getElem_map]
    exact byte_val _
  have h0 := hget 0 (by omega)
  have h1 := hget 1 (by omega)
  have h2 := hget 2 (by omega)
  have h3 := hget 3 (by omega)
  simp only [Nat.add_zero] at h0
  rw [← h0, ← h1, ← h2, ← h3]; unfold ProverRefine2.bytes; ring

private theorem queries_dup_refines (a : QueryKeys) (n : Usize) (c : U32) (k : Usize)
    (hn : n.val ≤ 21) :
    TranscriptF5.queries_loop0_loop0_loop0 a n c k =
      Result.ok (decide (c ∈ (seenQueries a n).drop k.val)) := by
  generalize hm : n.val - k.val = m
  have hlen : (seenQueries a n).length = n.val := by
    rw [seenQueries, List.length_take, a.property, UScalar.ofNatCore_val_eq, Nat.min_eq_left hn]
  induction m generalizing k with
  | zero =>
    have hge : ¬ k < n := Nat.not_lt.mpr (by omega)
    unfold TranscriptF5.queries_loop0_loop0_loop0; rw [loop]
    rw [List.drop_eq_nil_of_le (by omega)]
    simp only [TranscriptF5.queries_loop0_loop0_loop0.body, hge, ↓reduceIte, bind_ok]; simp
  | succ m ih =>
    have hlt : k < n := by change k.val < n.val; omega
    have hk21 : k.val < 21 := lt_of_lt_of_le hlt hn
    have hkl : k.val < a.val.length := by rw [a.property]; exact hk21
    have hks : k.val < (seenQueries a n).length := by rw [hlen]; exact hlt
    have hget_arr : Array.index_usize a k = Result.ok (a.val[k.val]'hkl) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hkl]
    have hget_seen : (seenQueries a n)[k.val]'hks = a.val[k.val]'hkl := by
      simp [seenQueries]
    have hnext : (affineInc k).val = k.val + 1 := next_val k n hlt
    have hrec := ih (affineInc k) (by omega)
    unfold TranscriptF5.queries_loop0_loop0_loop0 at hrec ⊢
    rw [loop, List.drop_eq_getElem_cons hks, hget_seen]
    by_cases he : a.val[k.val]'hkl = c
    · simp only [TranscriptF5.queries_loop0_loop0_loop0.body, hlt, ↓reduceIte,
        hget_arr, bind_ok, he, List.mem_cons, eq_self, true_or, decide_true]
    · simp only [TranscriptF5.queries_loop0_loop0_loop0.body, hlt, ↓reduceIte,
        hget_arr, bind_ok, he, bind_lift, List.mem_cons, Ne.symm he, false_or]
      unfold TranscriptF5.queries_loop0_loop0_loop0.body at hrec
      rw [hnext] at hrec; simpa only [affineInc, bind_lift] using hrec

private theorem queries_word_step (b : Block) (a : QueryKeys) (n draws i : Usize)
    (ok : QueriesGood a n) (hn : n.val < 21) (hd : draws.val < 64) (hi : i.val < 8) :
    ∃ a' n', TranscriptF5.queries_loop0_loop0.body b a n draws i =
      Result.ok (ControlFlow.cont (a', n', affineInc draws, affineInc i)) ∧
      QueriesGood a' n' ∧
      seenQueries a' n' = if queryWord b i ∈ seenQueries a n then seenQueries a n
                          else seenQueries a n ++ [queryWord b i] := by
  have hlt : i < 8#usize := hi
  have hne : n ≠ QUERIES := by rw [QUERIES]; exact ne_of_lt (show n < 21#usize from hn)
  have hnd : draws ≠ 64#usize := ne_of_lt (show draws < 64#usize from hd)
  let j := Usize.wrapping_mul 4#usize i
  have hj : j.val = 4 * i.val := by
    unfold j; rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * i.val ≤ 2 ^ 30; omega))
  have hj1 : (Usize.wrapping_add j 1#usize).val = 4 * i.val + 1 := by
    rw [Usize.wrapping_add_val_eq, UScalar.size_def, hj]
    exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * i.val + 1 ≤ 2 ^ 30; omega))
  have hj2 : (Usize.wrapping_add j 2#usize).val = 4 * i.val + 2 := by
    rw [Usize.wrapping_add_val_eq, UScalar.size_def, hj]
    exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * i.val + 2 ≤ 2 ^ 30; omega))
  have hj3 : (Usize.wrapping_add j 3#usize).val = 4 * i.val + 3 := by
    rw [Usize.wrapping_add_val_eq, UScalar.size_def, hj]
    exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * i.val + 3 ≤ 2 ^ 30; omega))
  have r0 := block_at_eq b j (by omega); rw [hj] at r0
  have r1 := block_at_eq b (Usize.wrapping_add j 1#usize) (by omega); rw [hj1] at r1
  have r2 := block_at_eq b (Usize.wrapping_add j 2#usize) (by omega); rw [hj2] at r2
  have r3 := block_at_eq b (Usize.wrapping_add j 3#usize) (by omega); rw [hj3] at r3
  have hdup := queries_dup_refines a n (queryWord b i) 0#usize ok.1
  rw [UScalar.ofNatCore_val_eq, List.drop_zero] at hdup
  have hup : Array.update a n (queryWord b i) = Result.ok (Aeneas.Std.Array.set a n (queryWord b i)) := by
    have hl : n.val < a.val.length := by rw [a.property]; exact hn
    simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hl]
  by_cases hmem : queryWord b i ∈ seenQueries a n
  · refine ⟨a, n, ?_, ok, by rw [ite_eq_left hmem]⟩
    unfold TranscriptF5.queries_loop0_loop0.body
    dsimp only [j] at r0 r1 r2 r3
    simp only [hlt, hne, hnd, ↓reduceIte, bind_lift, r0, r1, r2, r3, bind_ok]
    have hcand : (core.num.U32.from_le_bytes (Array.make 4#usize
        [blockByte b (4 * i.val), blockByte b (4 * i.val + 1), blockByte b (4 * i.val + 2), blockByte b (4 * i.val + 3)]) &&&
        U32.wrapping_sub (U32.wrapping_shl 1#u32 (UScalar.cast .U32 TREE_LEVELS)) 1#u32) = queryWord b i := rfl
    rw [hcand, hdup, bind_ok]
    simp only [hmem, decide_true, ↓reduceIte, bind_ok, affineInc]; rfl
  · have hn1 : (affineInc n).val = n.val + 1 := next_val n 21#usize hn
    let a' := Aeneas.Std.Array.set a n (queryWord b i)
    have hseen' : seenQueries a' (affineInc n) = seenQueries a n ++ [queryWord b i] := by
      have hl : n.val < a.val.length := by rw [a.property]; exact hn
      rw [seenQueries, seenQueries, hn1, Aeneas.Std.Array.set_val_eq,
          List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hl),
          List.take_set_of_le le_rfl, List.getElem_set_self]
    have hgood' : QueriesGood a' (affineInc n) := by
      refine ⟨by omega, ?_, ?_⟩
      · rw [hseen', List.nodup_append]
        exact ⟨ok.2.1, List.nodup_singleton _, fun x hx y hy heq => by
          rw [List.mem_singleton.mp hy] at heq; exact hmem (heq ▸ hx)⟩
      · intro c hc; rw [hseen', List.mem_append, List.mem_singleton] at hc
        rcases hc with h1 | rfl
        · exact ok.2.2 c h1
        · rw [queryWord_val b i hi]; exact Nat.mod_lt _ (by decide)
    refine ⟨a', affineInc n, ?_, hgood', by rw [ite_eq_right hmem]; exact hseen'⟩
    unfold TranscriptF5.queries_loop0_loop0.body
    dsimp only [j] at r0 r1 r2 r3
    simp only [hlt, hne, hnd, ↓reduceIte, bind_lift, r0, r1, r2, r3, bind_ok]
    have hcand : (core.num.U32.from_le_bytes (Array.make 4#usize
        [blockByte b (4 * i.val), blockByte b (4 * i.val + 1), blockByte b (4 * i.val + 2), blockByte b (4 * i.val + 3)]) &&&
        U32.wrapping_sub (U32.wrapping_shl 1#u32 (UScalar.cast .U32 TREE_LEVELS)) 1#u32) = queryWord b i := rfl
    rw [hcand, hdup, bind_ok]
    simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, hup, bind_ok, affineInc, a']; rfl

private theorem queries_words_loop (b : Block) (a : QueryKeys) (n draws i : Usize) (k : ℕ)
    (ok : QueriesGood a n) (hd : draws.val + k ≤ 64) (hi : i.val + k = 8) :
    ∃ u v w stop, TranscriptF5.queries_loop0_loop0 a n draws b i = Result.ok (u, v, w, stop) ∧
      QueriesGood u v ∧ (if stop then v.val = 21 else w.val = draws.val + k) ∧
      seenQueries u v = scanList k (queryWords b i k) (seenQueries a n) := by
  induction k generalizing a n draws i with
  | zero =>
    have he : i = 8#usize := UScalar.val_eq_imp _ _ (by change i.val = 8; omega)
    subst he
    refine ⟨a, n, draws, false, ?_, ok, rfl, rfl⟩
    unfold TranscriptF5.queries_loop0_loop0; rw [loop]
    simp only [TranscriptF5.queries_loop0_loop0.body, lt_self_iff_false, ↓reduceIte, bind_ok]
  | succ k ih =>
    have hlt : i.val < 8 := by omega
    by_cases hfull : n.val = 21
    · have he : n = 21#usize := UScalar.val_eq_imp _ _ hfull
      subst he
      have hlen21 : (seenQueries a 21#usize).length = 21 := by
        rw [seenQueries, List.length_take, a.property]; rfl
      refine ⟨a, 21#usize, draws, true, ?_, ok, rfl, (scanList_full _ _ _ hlen21).symm⟩
      unfold TranscriptF5.queries_loop0_loop0; rw [loop]
      simp only [TranscriptF5.queries_loop0_loop0.body, QUERIES, show i < 8#usize from hlt, ↓reduceIte, bind_ok]
    · have hn : n.val < 21 := lt_of_le_of_ne ok.1 hfull
      have hdl : draws.val < 64 := by omega
      obtain ⟨a', n', hbody, hok', hseen'⟩ := queries_word_step b a n draws i ok hn hdl hlt
      have hdd : (affineInc draws).val = draws.val + 1 := next_val draws 64#usize hdl
      have hii : (affineInc i).val = i.val + 1 := next_val i 8#usize hlt
      obtain ⟨u, v, w, stop, hrun, hg, hpost, hscan⟩ :=
        ih a' n' (affineInc draws) (affineInc i) hok' (by omega) (by omega)
      refine ⟨u, v, w, stop, ?_, hg, ?_, ?_⟩
      · unfold TranscriptF5.queries_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrun
      · rwa [hdd, show draws.val + 1 + k = draws.val + (k + 1) by omega] at hpost
      · have hlen_ne : (seenQueries a n).length ≠ 21 := by
          rw [seenQueries, List.length_take, a.property, UScalar.ofNatCore_val_eq, Nat.min_eq_left ok.1]
          exact hfull
        rw [queryWords, scanList, ite_eq_right hlen_ne]
        rw [hscan]; congr 1; rw [hseen']; split_ifs <;> rfl

private theorem queries_blocks_loop {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (a : QueryKeys) (n draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (k : ℕ) (hi : iter.val + k = 8) (hd : draws.val + 8 * k = 64) (ok : QueriesGood a n) :
    ∃ u v p,
      TranscriptF5.queries_loop0 inst hash a n draws buf old d iter =
        Result.ok (u, v, queryAfterBlocks O p d) ∧
      QueriesGood u v ∧ p ≤ k ∧ (0 < k → 0 < p) ∧ (p < k → v.val = 21) ∧
      seenQueries u v = scanList (8 * k) (queryOutputs O p d) (seenQueries a n) := by
  induction k generalizing a n draws iter buf old d with
  | zero =>
    have he : iter = 8#usize := UScalar.val_eq_imp _ _ (by change iter.val = 8; omega)
    subst he
    refine ⟨a, n, 0, ?_, ok, le_rfl, by simp, by simp, rfl⟩
    unfold TranscriptF5.queries_loop0; rw [loop]
    simp only [TranscriptF5.queries_loop0.body, lt_self_iff_false, ↓reduceIte, bind_ok, queryAfterBlocks]
  | succ k ih =>
    have hlive : iter.val < 8 := by omega
    obtain ⟨slot, back, ea, ca, ra⟩ := prefix_copy buf (by decide) d
    let x := back (Array.to_slice d)
    obtain ⟨y, ey, ry⟩ := set_byte x 32#usize 1#u8 (by decide)
    obtain ⟨z, ez, rz⟩ := set_byte y 32#usize 2#u8 (by decide)
    have hdl : d.val.length = 32 := d.property
    have hdrop1 : (buf.val.drop 32).length = 1 := by simp [buf.property]
    obtain ⟨b0, hb0⟩ : ∃ b0, buf.val.drop 32 = [b0] := by
      match h : buf.val.drop 32 with
      | [b0] => exact ⟨b0, rfl⟩
      | [] | _ :: _ :: _ => simp [h] at hdrop1
    have hx_val : x.val = d.val ++ [b0] := by
      change (back (Array.to_slice d)).val = _; rw [ra, hb0]
    have hy_bytes : bytes y.val = octets (value d) ++ [1] := by
      rw [ry, hx_val, List.set_append, ite_eq_right (by change ¬ 32 < d.val.length; omega)]
      rw [show (32#usize).val - d.val.length = 0 by change 32 - d.val.length = 0; omega]
      simp only [List.set, bytes_append, octets_value]; rfl
    have hz_bytes : bytes z.val = octets (value d) ++ [2] := by
      rw [rz, ry, List.set_set, hx_val, List.set_append, ite_eq_right (by change ¬ 32 < d.val.length; omega)]
      rw [show (32#usize).val - d.val.length = 0 by change 32 - d.val.length = 0; omega]
      simp only [List.set, bytes_append, octets_value]; rfl
    let blk1 := O (octets (value d) ++ [1])
    let st1 := O (octets (value d) ++ [2])
    obtain ⟨u, v, w, stop, hrun, hg, hpost, hscan⟩ :=
      queries_words_loop blk1 a n draws 0#usize 8 ok (by omega) (by decide)
    have hstep : TranscriptF5.queries_loop0.body inst hash a n draws buf old d iter =
        Result.ok (if stop then ControlFlow.done (u, v, st1)
                   else ControlFlow.cont (u, v, w, z, blk1, st1, affineInc iter)) := by
      unfold TranscriptF5.queries_loop0.body
      dsimp only [x] at ey
      simp only [show iter < 8#usize from hlive, ↓reduceIte, ea, ca, ey, ez,
        Aeneas.Std.uncurry, bind_ok, bind_lift, hO.2, key_one, Array.val_to_slice,
        hy_bytes, hz_bytes, hrun, blk1, st1, affineInc]
      cases stop <;> rfl
    have hqw_len : (queryWords blk1 0#usize 8).length = 8 := by rfl
    unfold TranscriptF5.queries_loop0; rw [loop]; dsimp only; rw [hstep]
    cases stop with
    | true =>
      have hv21 : v.val = 21 := hpost
      have hlen21 : (seenQueries u v).length = 21 := by
        rw [seenQueries, List.length_take, u.property, UScalar.ofNatCore_val_eq, Nat.min_eq_left hg.1, hv21]
      refine ⟨u, v, 1, ?_, hg, by omega, by omega, fun _ => hv21, ?_⟩
      · simp only [↓reduceIte, bind_ok, queryAfterBlocks]; rfl
      · rw [show 8 * (k + 1) = 8 + 8 * k by omega, queryOutputs, queryOutputs,
            scanList_append 8 (8 * k) _ _ _ hqw_len, ← hscan, scanList_full _ _ _ hlen21]
    | false =>
      have hw : w.val = draws.val + 8 := hpost
      have hnext : (affineInc iter).val = iter.val + 1 := next_val iter 8#usize hlive
      obtain ⟨a', n', p, he', hg', hle', _, hfull', hres'⟩ :=
        ih u v w (affineInc iter) z blk1 st1 (by omega) (by omega) hg
      refine ⟨a', n', p + 1, ?_, hg', by omega, by omega, fun hlt' => hfull' (by omega), ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, queryAfterBlocks]; exact he'
      · rw [show 8 * (k + 1) = 8 + 8 * k by omega, queryOutputs,
            scanList_append 8 (8 * k) _ _ _ hqw_len, ← hscan]; exact hres'

/-- **Headline `TranscriptF5.queries` refinement**: returns `Ok u` with `u.val = scanList 64 (queryOutputs O p d) []`
(exact insertion order, all 21 distinct `< 2^21`) iff 21 distinct indices are collected within 64 draws,
otherwise `Err Transcript`, advancing state to `queryAfterBlocks O p d`. -/
theorem transcript_queries_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (O : Bytes → Block)
    (st : TranscriptF5 H) (hO : DigestSpec inst st.hash O)
    (row : U8) (payload : Slice U8) (hlen : payload.val.length < 2 ^ 32) :
    let d := O (transcriptAbsorbKey st.state row payload)
    ∃ (u : QueryKeys) (v : Usize) (last : Fin 8),
      let p := last.val + 1
      TranscriptF5.queries inst st row payload =
        Result.ok (queryResult u v, { st with state := queryAfterBlocks O p d }) ∧
      QueriesGood u v ∧ (v.val < 21 → p = 8) ∧
      seenQueries u v = scanList 64 (queryOutputs O p d) [] ∧
      seenQueries u v = scanList 64 (queryOutputs O 8 d) [] := by
  dsimp only
  let d := O (transcriptAbsorbKey st.state row payload)
  let a0 := Array.repeat 21#usize 0#u32
  have hok0 : QueriesGood a0 0#usize := by simp [QueriesGood, seenQueries]
  obtain ⟨u, v, p, hrun, hg, hle, hpos, hfull, hscan⟩ :=
    queries_blocks_loop inst st.hash O hO a0 0#usize 0#usize 0#usize
      (Array.repeat 33#usize 0#u8) (Array.repeat 32#usize 0#u8) d 8 (by decide) (by decide) hok0
  cases p with
  | zero => exact (Nat.lt_irrefl 0 (hpos (by decide))).elim
  | succ p =>
    have hseen0 : seenQueries a0 0#usize = [] := rfl
    rw [hseen0] at hscan
    have hscan8 : seenQueries u v = scanList 64 (queryOutputs O 8 d) [] := by
      by_cases hp8 : p + 1 = 8
      · rw [← hp8]; exact hscan
      · have hv21 : v.val = 21 := hfull (by omega)
        have hlen21 : (seenQueries u v).length = 21 := by
          rw [seenQueries, List.length_take, u.property, UScalar.ofNatCore_val_eq, Nat.min_eq_left hg.1, hv21]
        have hsplit : ∀ (m q : ℕ) (x : Block),
            queryOutputs O (m + q) x = queryOutputs O m x ++ queryOutputs O q (queryAfterBlocks O m x) := by
          intro m; induction m with
          | zero => intro q x; simp [queryOutputs, queryAfterBlocks]
          | succ m ihm =>
            intro q x; rw [Nat.succ_add, queryOutputs, queryOutputs, queryAfterBlocks, ihm, List.append_assoc]
        have hlen_out : ∀ (m : ℕ) (x : Block), (queryOutputs O m x).length = 8 * m := by
          intro m; induction m with
          | zero => intro x; rfl
          | succ m ihm =>
            intro x; rw [queryOutputs, List.length_append, ihm]
            have : (queryWords (O (octets (value x) ++ [1])) 0#usize 8).length = 8 := rfl
            omega
        have h8eq : 8 = (p + 1) + (7 - p) := by omega
        have h64eq : 64 = 8 * (p + 1) + 8 * (7 - p) := by omega
        rw [h8eq, hsplit (p + 1) (7 - p) d, h64eq,
            scanList_append (8 * (p + 1)) (8 * (7 - p)) _ _ _ (hlen_out (p + 1) d)]
        have hprefix : scanList (8 * (p + 1)) (queryOutputs O (p + 1) d) [] = seenQueries u v := by
          -- scanList 64 on a list of length 8*(p+1) equals scanList (8*(p+1)) on that list
          have hshort : ∀ (a b : ℕ) (xs acc : List U32), xs.length = a →
              scanList (a + b) xs acc = scanList a xs acc := by
            intro a; induction a with
            | zero =>
              intro b xs acc hx; cases xs with | nil => cases b <;> rfl | cons _ _ => simp at hx
            | succ a iha =>
              intro b xs acc hx
              cases xs with
              | nil => simp at hx
              | cons c rest =>
                rw [show a + 1 + b = (a + b) + 1 by omega, scanList, scanList]
                by_cases hf : acc.length = 21
                · rw [ite_eq_left hf, ite_eq_left hf]
                · rw [ite_eq_right hf, ite_eq_right hf]; exact iha b rest _ (by simpa using hx)
          change seenQueries u v = scanList 64 (queryOutputs O (p + 1) d) [] at hscan
          rw [hscan, h64eq]; exact (hshort (8 * (p + 1)) (8 * (7 - p)) _ [] (hlen_out (p + 1) d)).symm
        rw [hprefix, scanList_full _ _ _ hlen21]
    refine ⟨u, v, ⟨p, hle⟩, ?_, hg, fun hv => le_antisymm hle (le_of_not_gt (fun h => hv.ne (hfull h))),
            hscan, hscan8⟩
    unfold TranscriptF5.queries
    rw [transcript_absorb_refines inst O st hO row payload hlen, bind_ok]
    dsimp only [a0, d] at hrun
    simp only [hrun, bind_ok, QUERIES, queryResult]
    by_cases hv : v = 21#usize <;> simp [hv]

/-- Exact bridge from `scanList` to `V2.ZK3.Honest.Trial.Lines.pick` / `Online.Wire.indices`:
if `f : Fin 64 → Line₁` collects 21 distinct lines, then scanning `List.ofFn f` in order yields
the exact reversed `pick 64 21 ∅ f` list (`fun j : Fin 21 => pick 64 21 ∅ f j.rev`). -/
theorem scanList_eq_pick_rev {I : Type} [DecidableEq I] [Inhabited I]
    (n k : ℕ) (acc : List I) (hnodup : acc.Nodup) (f : Fin n → I)
    (hsize : acc.length + k = 21)
    (hok : (V2.Sound.RO.collect n f acc.toFinset).card = 21) :
    scanList n (List.ofFn f) acc =
      acc ++ List.ofFn (fun j : Fin k => V2.ZK3.Honest.Trial.Lines.pick n k acc.toFinset f j.rev) := by
  induction n generalizing k acc with
  | zero =>
    have hcard : acc.toFinset.card = acc.length := List.toFinset_card_of_nodup hnodup
    have hk0 : k = 0 := by simp [V2.Sound.RO.collect] at hok; omega
    subst hk0; simp [scanList]
  | succ n ih =>
    cases k with
    | zero =>
      have hlen21 : acc.length = 21 := by omega
      rw [scanList_full _ _ _ hlen21]; simp
    | succ k =>
      have hlen_ne : acc.length ≠ 21 := by omega
      have hcard : acc.toFinset.card = acc.length := List.toFinset_card_of_nodup hnodup
      have hcard_ne : acc.toFinset.card ≠ 21 := by omega
      rw [V2.Sound.RO.collect, ite_eq_right hcard_ne] at hok
      rw [List.ofFn_succ, scanList, ite_eq_right hlen_ne]
      by_cases hmem : f 0 ∈ acc
      · have hmem_fs : f 0 ∈ acc.toFinset := List.mem_toFinset.mpr hmem
        have hins : (@insert I (Finset I) (@Finset.instInsert I (fun a b => Classical.propDecidable (a = b)))
            (f 0) acc.toFinset) = acc.toFinset := by
          ext x; simp [hmem_fs]
        rw [hins] at hok
        have hsp := V2.ZK3.Honest.Trial.Lines.space n (Fin.tail f) acc.toFinset
        have hnk : n ≠ k := by omega
        rw [ite_eq_left hmem]
        change scanList n (List.ofFn (Fin.tail f)) acc = _
        rw [ih (k + 1) acc hnodup (Fin.tail f) hsize hok]
        congr 1; apply List.ext_getElem (by simp)
        intro i hi1 hi2; simp only [List.getElem_ofFn]
        conv_rhs => unfold V2.ZK3.Honest.Trial.Lines.pick
        rw [ite_eq_left ⟨hnk, hmem_fs⟩]
      · have hmem_fs : f 0 ∉ acc.toFinset := by simpa using hmem
        rw [ite_eq_right hmem]
        have hnodup' : (acc ++ [f 0]).Nodup := by
          rw [List.nodup_append]; exact ⟨hnodup, List.nodup_singleton _, fun x hx y hy heq => by
            rw [List.mem_singleton.mp hy] at heq; exact hmem (heq ▸ hx)⟩
        have hfs' : (acc ++ [f 0]).toFinset =
            (@insert I (Finset I) (@Finset.instInsert I (fun a b => Classical.propDecidable (a = b)))
              (f 0) acc.toFinset) := by
          ext x; simp [or_comm]
        have hrec := ih k (acc ++ [f 0]) hnodup' (Fin.tail f) (by simp; omega) (by rw [hfs']; exact hok)
        change scanList n (List.ofFn (Fin.tail f)) (acc ++ [f 0]) = _
        rw [hrec, List.append_assoc]
        congr 1
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        have hi_lt : i < k + 1 := by simpa using hi2
        rw [List.getElem_ofFn]
        conv_rhs => unfold V2.ZK3.Honest.Trial.Lines.pick
        rw [ite_eq_right (fun h => hmem_fs h.2)]
        cases i with
        | zero =>
          simp only [List.singleton_append, List.getElem_cons_zero]
          have hrev0 : (⟨0, hi_lt⟩ : Fin (k + 1)).rev = Fin.last k := by apply Fin.ext; simp [Fin.rev]
          rw [hrev0, Fin.snoc_last]
        | succ i =>
          simp only [List.singleton_append, List.getElem_cons_succ, List.getElem_ofFn]
          have hrev_s : (⟨i + 1, hi_lt⟩ : Fin (k + 1)).rev = (⟨i, by omega⟩ : Fin k).rev.castSucc := by
            apply Fin.ext; simp [Fin.rev]
          rw [hrev_s, Fin.snoc_castSucc]
          exact congrArg (fun s => V2.ZK3.Honest.Trial.Lines.pick n k s (Fin.tail f) _) hfs'

/-- Embedding `Line₁ ↪ U32` (matches `refine/Line.lean:32`). -/
def lineIndex : Line₁ ↪ U32 where
  toFun j := UScalar.ofNatCore (V2.Sound.RO.Exchange.line j).val
    (by have := (V2.Sound.RO.Exchange.line j).isLt; change _ < 2 ^ 32; omega)
  inj' := fun _ _ h => V2.Sound.RO.Exchange.line.injective (Fin.ext (congrArg UScalar.val h))

private theorem scanList_map {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (n : ℕ) (xs acc : List α) :
    scanList n (xs.map e) (acc.map e) = (scanList n xs acc).map e := by
  induction n generalizing xs acc with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons c rest =>
      rw [List.map_cons, scanList, scanList, List.length_map]
      by_cases hfull : acc.length = 21
      · rw [ite_eq_left hfull, ite_eq_left hfull]
      · rw [ite_eq_right hfull, ite_eq_right hfull]
        by_cases hm : c ∈ acc
        · have hm' : e c ∈ acc.map e := List.mem_map_of_mem hm
          rw [ite_eq_left hm, ite_eq_left hm']; exact ih rest acc
        · have hm' : e c ∉ acc.map e := by
            intro hc; rcases List.mem_map.mp hc with ⟨x, hx, heq⟩; exact hm (e.injective heq ▸ hx)
          rw [ite_eq_right hm, ite_eq_right hm', ← List.map_singleton, ← List.map_append]
          exact ih rest (acc ++ [c])

/-- Exact alignment between `queryWord b j` and `lineIndex` of the `j`-th 32-bit word of `value b`
(`refine/Line.lean:42`). -/
theorem queryWord_eq_lineIndex (b : Block) (j : Fin 8) (i : Usize) (hi : i.val = j.val) :
    queryWord b i =
      lineIndex (V2.Sound.RO.Exchange.word.symm
        ((finFunctionFinEquiv (m := 2 ^ 32) (n := 8)).symm ⟨(value b).val, (value b).isLt⟩ j)).1 := by
  apply UScalar.val_eq_imp
  rw [queryWord_val b i (by omega), hi]
  let raw32 : Fin 8 → Fin (2 ^ 32) := fun k =>
    ⟨Payload.word (bytes b.val) (4 * k.val), by
      unfold Payload.word
      have h0 := UInt8.toNat_lt ((bytes b.val)[4 * k.val]?.getD 0)
      have h1 := UInt8.toNat_lt ((bytes b.val)[4 * k.val + 1]?.getD 0)
      have h2 := UInt8.toNat_lt ((bytes b.val)[4 * k.val + 2]?.getD 0)
      have h3 := UInt8.toNat_lt ((bytes b.val)[4 * k.val + 3]?.getD 0)
      omega⟩
  have hdig : (finFunctionFinEquiv (m := 2 ^ 32) (n := 8)).symm ⟨(value b).val, (value b).isLt⟩ = raw32 := by
    have hval : (value b).val = ∑ k : Fin 8, (Payload.word (bytes b.val) (4 * k.val)) * (2 ^ 32) ^ k.val := by
      have hv : (value b).val = ∑ k : Fin 32, ((bytes b.val)[k.val]?.getD 0).toNat * 256 ^ k.val := by
        simp only [value, digest, finFunctionFinEquiv_apply, Nat.zero_add]
      rw [hv]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
        Payload.word, add_zero]
      ring
    have heq : (finFunctionFinEquiv (m := 2 ^ 32) (n := 8) raw32) = ⟨(value b).val, (value b).isLt⟩ := by
      apply Fin.ext
      rw [finFunctionFinEquiv_apply]
      exact hval.symm
    rw [← heq]
    exact Equiv.symm_apply_apply (finFunctionFinEquiv (m := 2 ^ 32) (n := 8)) raw32
  rw [hdig]
  have hlow : ∀ v : Line₁ × Fin 2048, (V2.Sound.RO.Exchange.word v).val % 2 ^ 21 =
      (V2.Sound.RO.Exchange.line v.1).val := fun v => by
    change ((V2.Sound.RO.Exchange.line v.1).val + 2 ^ 21 * v.2.val) % 2 ^ 21 = _
    simp
  change Payload.word (bytes b.val) (4 * j.val) % 2 ^ 21 =
    (V2.Sound.RO.Exchange.line (V2.Sound.RO.Exchange.word.symm (raw32 j)).1).val
  rw [← hlow, Equiv.apply_symm_apply]

attribute [local irreducible] V2.Sound.RO.collect V2.ZK3.Honest.Trial.Lines.pick

/-- When `chooseSet f = some s` (where `f : Fin 64 → Line₁` extracts the 64 candidate lines
from the 8 squeeze blocks of `d`), `TranscriptF5.queries` returns `Ok u` whose 21 entries equal
`fun j : Fin 21 => lineIndex (Trial.Lines.pick 64 21 ∅ f j.rev)` in exact order. -/
theorem queries_eq_wire_indices {H : Type}
    (inst : aspis_core.digest.Digest32 H) (O : Bytes → Block)
    (st : TranscriptF5 H) (hO : DigestSpec inst st.hash O)
    (row : U8) (payload : Slice U8) (hlen : payload.val.length < 2 ^ 32)
    (f : Fin 64 → Line₁)
    (hf : ∀ (b : Fin 8) (w : Fin 8),
      f (finProdFinEquiv (m := 8) (n := 8) (b, w)) =
        (V2.Sound.RO.Exchange.word.symm
          ((finFunctionFinEquiv (m := 2 ^ 32) (n := 8)).symm
            ⟨(value (O (octets (value (queryAfterBlocks O b.val
              (O (transcriptAbsorbKey st.state row payload)))) ++ [1]))).val,
             (value _).isLt⟩ w)).1)
    (s : V2.Sound.RO.Picked Line₁)
    (hs : V2.Sound.RO.chooseSet f = some s) :
    let d := O (transcriptAbsorbKey st.state row payload)
    ∃ (u : QueryKeys) (last : Fin 8),
      TranscriptF5.queries inst st row payload =
        Result.ok (core.result.Result.Ok u, { st with state := queryAfterBlocks O (last.val + 1) d }) ∧
      u.val = List.ofFn (fun j : Fin 21 => lineIndex (V2.ZK3.Honest.Trial.Lines.pick 64 21 ∅ f j.rev)) := by
  dsimp only
  let d := O (transcriptAbsorbKey st.state row payload)
  obtain ⟨u, v, last, hrun, hg, _, _, hscan8⟩ := transcript_queries_refines inst O st hO row payload hlen
  have hmap_out : queryOutputs O 8 d = (List.ofFn f).map lineIndex := by
    have hlen1 : (queryOutputs O 8 d).length = 64 := by
      have hlen_out : ∀ (m : ℕ) (x : Block), (queryOutputs O m x).length = 8 * m := by
        intro m; induction m with
        | zero => intro x; rfl
        | succ m ihm =>
          intro x; rw [queryOutputs, List.length_append, ihm]
          have : (queryWords (O (octets (value x) ++ [1])) 0#usize 8).length = 8 := rfl; omega
      exact hlen_out 8 d
    apply List.ext_getElem (by rw [hlen1]; simp)
    intro idx h1 h2
    have hidx : idx < 64 := by rw [hlen1] at h1; exact h1
    let b : Fin 8 := ⟨idx / 8, by omega⟩
    let w : Fin 8 := ⟨idx % 8, by omega⟩
    have hidx_eq : idx = (finProdFinEquiv (m := 8) (n := 8) (b, w)).val := by
      simp [finProdFinEquiv, b, w]; omega
    rw [List.getElem_map, List.getElem_ofFn]
    have hf_eq : f ⟨idx, hidx⟩ = f (finProdFinEquiv (m := 8) (n := 8) (b, w)) := by
      congr 1; exact Fin.ext hidx_eq
    rw [hf_eq, hf b w]
    -- Show (queryOutputs O 8 d)[8*b + w] = queryWord (O (afterBlocks b d ++ [1])) w
    have hout_at : ∀ (m : ℕ) (x : Block) (bi wi : ℕ) (hbi : bi < m) (hwi : wi < 8),
        (queryOutputs O m x)[8 * bi + wi]? =
          some (queryWord (O (octets (value (queryAfterBlocks O bi x)) ++ [1]))
            (UScalar.ofNatCore wi (usize_lt_pow_big wi (by omega)))) := by
      intro m; induction m with
      | zero => intro _ _ _ h; omega
      | succ m ihm =>
        intro x bi wi hbi hwi
        rw [queryOutputs]
        have hqw_len : (queryWords (O (octets (value x) ++ [1])) 0#usize 8).length = 8 := rfl
        cases bi with
        | zero =>
          rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by omega), queryAfterBlocks]
          have hqw_at : ∀ (k : ℕ) (st_i : Usize) (t : ℕ) (ht : t < k) (hle8 : st_i.val + k ≤ 8),
              (queryWords (O (octets (value x) ++ [1])) st_i k)[t]? =
                some (queryWord (O (octets (value x) ++ [1]))
                  (UScalar.ofNatCore (st_i.val + t) (usize_lt_pow_big _ (by omega)))) := by
            intro k; induction k with
            | zero => intro _ _ h; omega
            | succ k ihk =>
              intro st_i t ht hle8
              rw [queryWords]
              cases t with
              | zero =>
                simp only [List.getElem?_cons_zero, Nat.add_zero]
                congr 2
              | succ t =>
                rw [List.getElem?_cons_succ]
                have hinc : (affineInc st_i).val = st_i.val + 1 :=
                  next_val st_i 8#usize (by change st_i.val < 8; omega)
                have hrec := ihk (affineInc st_i) t (by omega) (by omega)
                rw [hrec]; congr 2; apply UScalar.val_eq_imp
                simp only [UScalar.ofNatCore_val_eq, hinc]; omega
          have h0 := hqw_at 8 0#usize wi hwi (by decide)
          simpa using h0
        | succ bi =>
          rw [show 8 * (bi + 1) + wi = 8 + (8 * bi + wi) by omega,
              List.getElem?_append_right (by omega), hqw_len, Nat.add_sub_cancel_left]
          exact ihm _ bi wi (by omega) hwi
    have hq := hout_at 8 d b.val w.val b.isLt w.isLt
    rw [show 8 * b.val + w.val = idx by dsimp [b, w]; omega, List.getElem?_eq_getElem h1] at hq
    have hq' := Option.some.inj hq
    rw [hq']
    exact queryWord_eq_lineIndex _ w _ rfl
  have hcol : (V2.Sound.RO.collect 64 f ∅).card = 21 := by
    unfold V2.Sound.RO.chooseSet at hs
    dsimp only at hs
    split at hs
    · assumption
    · cases hs
  have hpick := scanList_eq_pick_rev 64 21 ([] : List Line₁) List.nodup_nil f (by simp)
    (by rw [List.toFinset_nil]; exact hcol)
  rw [List.nil_append, List.toFinset_nil] at hpick
  have hseen_eq : seenQueries u v =
      List.ofFn (fun j : Fin 21 => lineIndex (V2.ZK3.Honest.Trial.Lines.pick 64 21 ∅ f j.rev)) := by
    rw [hscan8, hmap_out, show ([] : List U32) = ([] : List Line₁).map lineIndex from rfl,
        scanList_map, hpick, List.map_ofFn]; rfl
  have hv21 : v.val = 21 := by
    have hlen_s : (seenQueries u v).length = v.val := by
      rw [seenQueries, List.length_take, u.property, UScalar.ofNatCore_val_eq, Nat.min_eq_left hg.1]
    rw [← hlen_s, hseen_eq, List.length_ofFn]
  have hv_eq : v = 21#usize := UScalar.val_eq_imp _ _ hv21
  have hu_eq : u.val = seenQueries u v := by
    rw [seenQueries, hv21, List.take_of_length_le (by rw [u.property]; decide)]
  refine ⟨u, last, ?_, hu_eq.trans hseen_eq⟩
  rw [hrun, queryResult, ite_eq_left hv_eq]

#print axioms f_square
#print axioms circle_point_from_param_f_refines
#print axioms sample_ood_f_simul_refines
#print axioms transcript_sample_affine_g_refines
#print axioms transcript_queries_refines
#print axioms queries_eq_wire_indices

end
end V2.ProverRefine4
