import TopForward
import Geom.Soundness

/-!
# Computable transcript scan order, stereographic wire scaling, and `v2Geometry` alignment

This module settles the `QueryOrderAligned` mismatch reported in `REFINE.md` and `TopForward.lean`
and connects `Geom.v2Geometry` / `Geom.v2Layout` (`Geom/Soundness.lean`) to the pinned V2 verifier
(`AspisV2/Funs.lean`, SHA-256 `d43f8547`, ELF `86bd5702`):

1. **Non-coincidence of `enumSet` with transcript scan order**: `enumSet_not_order_invariant`
   proves that `Sound/Decision.lean`'s `IOP.order` fixes a single ordering per unordered `Sample`,
   whereas `21! > 1` distinct scan orders share the same 21-element set, so `QueryOrderAligned`
   cannot hold unconditionally for `enumSet`.
2. **Exact alignment of `v2Geometry` and `v2Layout` with the verifier predicates**: proves
   `v2Geometry_b_eq`, `v2Geometry_e_eq`, `v2Geometry_inv1_eq`, `v2Geometry_queryBasisMatch`,
   `v2Geometry_circleBasisMatch`, and `v2Layout_openingMatch`, together with the explicit
   stereographic scaling obstruction `dsM_ne_one` / `not_geometryLineMatch_v2Geometry` and its
   exact wire-scaling cancellation `v2Geometry_inv0_scaleMessages`.
3. **Computable transcript scan order (`scanList`, `scanOrderStream`, `scanOrderProbe`)**:
   an executable scan matching `TranscriptF5.queries` (`seen u 21#usize`) in exact first-seen order,
   with proved equivalence to `Partial.scan` and an explicit bijection `scanEquivOfList : Fin 21 ≃ ↥q.val`.
4. **Order-parameterized and wire-scaled model predicates (`AcceptOrd`, `fillScaled`)**:
   replacing `IOP.order` by any ordering `ord : Fin 21 ≃ ↥(w .queries).val` and scaling raw C1/C2
   wire leaves by `dsM c = (1 + tNode c ^ 2) ^ 512`.
-/

namespace V2.Refine.Rev
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

local notation "m" => Record.excluded

/-! ### 1. Obstruction: `Sound/Decision.lean`'s `enumSet` cannot match all scan orders -/

/-- For any 21-element query set `q : Sample`, there exist two distinct orderings
`Fin 21 ≃ ↥q.val`; in particular, `IOP.order q` (`enumSet q`) cannot coincide with every
scan ordering of `q.val`. -/
theorem enumSet_not_order_invariant (q : Sample) :
    ∃ ord₁ ord₂ : Fin 21 ≃ ↥q.val, ord₁ ≠ ord₂ ∧
      (ord₁ ≠ IOP.order q ∨ ord₂ ≠ IOP.order q) := by
  let swap01 : Fin 21 ≃ Fin 21 := Equiv.swap (0 : Fin 21) (1 : Fin 21)
  refine ⟨IOP.order q, swap01.trans (IOP.order q), ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun e : Fin 21 ≃ ↥q.val => e 0) h
    have hne : (0 : Fin 21) ≠ (1 : Fin 21) := by decide
    have hsw : swap01 0 = 1 := Equiv.swap_apply_left (0 : Fin 21) (1 : Fin 21)
    simp only [Equiv.trans_apply, hsw] at h0
    exact hne ((IOP.order q).injective h0)
  · right
    intro h
    have h0 := congrArg (fun e : Fin 21 ≃ ↥q.val => e 0) h
    have hne : (0 : Fin 21) ≠ (1 : Fin 21) := by decide
    have hsw : swap01 0 = 1 := Equiv.swap_apply_left (0 : Fin 21) (1 : Fin 21)
    simp only [Equiv.trans_apply, hsw] at h0
    exact hne ((IOP.order q).injective h0.symm)

/-! ### 2. Stereographic scaling `dsM` and exact alignment of `v2Geometry` / `v2Layout` -/

/-- The base-field stereographic scaling factor `(1 + tNode c ^ 2) ^ 512 ∈ M` on circle point `c`. -/
def dsM (c : Circle) : M := (1 + tNode c ^ 2) ^ 512

theorem dsM_ne_zero (c : Circle) : dsM c ≠ 0 :=
  pow_ne_zero 512 (one_add_sq_ne_zero_M (tNode c))

private theorem sq_eq_neg_eight_impossible : ¬ ∃ y : M, y ^ 2 = (-8 : M) := by
  rintro ⟨y, hy⟩
  have h217 : ((131072 : ℕ) : M) ^ 2 = (8 : M) := by
    have hmod : (131072 : ℕ) ^ 2 = 8 * V2.Sound.p + 8 := by unfold V2.Sound.p; norm_num
    have hcast : (((131072 : ℕ) ^ 2 : ℕ) : M) = ((8 * V2.Sound.p + 8 : ℕ) : M) :=
      congrArg (Nat.cast (R := M)) hmod
    have hp0 : ((V2.Sound.p : ℕ) : M) = 0 := ZMod.natCast_self V2.Sound.p
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, hp0, mul_zero, zero_add] at hcast
    simpa only [Nat.cast_ofNat] using hcast
  have h8 : (8 : M) ≠ 0 := by
    intro h
    have hd : V2.Sound.p ∣ 8 := (ZMod.natCast_eq_zero_iff 8 V2.Sound.p).mp h
    unfold V2.Sound.p at hd; omega
  have hsq : (y * ((131072 : ℕ) : M)⁻¹) ^ 2 = (-1 : M) := by
    rw [mul_pow, inv_pow, h217, hy]
    field_simp [h8]
  have hpow_neg_one (n : ℕ) (hodd : Odd n) : (-1 : M) ^ n = -1 := hodd.neg_one_pow
  have hfermat : ∀ z : M, z ≠ 0 → z ^ (V2.Sound.p - 1) = 1 := by
    intro z hz
    have : Fact (Nat.Prime V2.Sound.p) := ⟨prime_p⟩
    exact ZMod.pow_card_sub_one_eq_one hz
  have hz_ne : y * ((131072 : ℕ) : M)⁻¹ ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by norm_num : 2 ≠ 0)] at hsq
    have h01 : (1 : M) ≠ 0 := one_ne_zero
    apply h01; linear_combination hsq
  have h1 : (y * ((131072 : ℕ) : M)⁻¹) ^ (V2.Sound.p - 1) = 1 := hfermat _ hz_ne
  have hsplit : V2.Sound.p - 1 = 2 * 1073741823 := by unfold V2.Sound.p; norm_num
  have hpow_step (a : M) (k : ℕ) (ha : a ^ 2 = -1) (hodd : Odd k) : a ^ (2 * k) = -1 := by
    rw [pow_mul, ha, hodd.neg_one_pow]
  rw [hsplit, hpow_step _ 1073741823 hsq ⟨536870911, by norm_num⟩] at h1
  exact neg_one_ne_one_M h1

private theorem pow512_eq_one_imp_sq_eq_one (u : M) (hu : u ≠ 0) (h : u ^ 512 = 1) :
    u ^ 2 = 1 := by
  have hfermat : u ^ (V2.Sound.p - 1) = 1 := by
    have : Fact (Nat.Prime V2.Sound.p) := ⟨prime_p⟩
    exact ZMod.pow_card_sub_one_eq_one hu
  have hmul : ∀ n : ℕ, u ^ (512 * n) = 1 := fun n => by rw [pow_mul, h, one_pow]
  have hexp : 512 * 4194304 = (V2.Sound.p - 1) + 2 := by unfold V2.Sound.p; norm_num
  have h1 : u ^ ((V2.Sound.p - 1) + 2) = 1 := by rw [← hexp]; exact hmul 4194304
  rw [pow_add, hfermat, one_mul] at h1
  exact h1

private theorem circle_ds_ne_one (x y : M) (hunit : x ^ 2 + y ^ 2 = 1)
    (h1x : 1 + x ≠ 0) (hy : y ≠ 0) :
    (1 + (y / (1 + x)) ^ 2) ^ 512 ≠ (1 : M) := by
  intro h
  have h1t2 : 1 + (y / (1 + x)) ^ 2 = 2 / (1 + x) := by
    have hsqy : y ^ 2 = 1 - x ^ 2 := by linear_combination hunit
    field_simp [h1x]
    linear_combination hsqy
  have hu : 1 + (y / (1 + x)) ^ 2 ≠ 0 := by
    rw [h1t2]
    exact div_ne_zero two_ne_zero_M h1x
  have hsq1 : (1 + (y / (1 + x)) ^ 2) ^ 2 = 1 := pow512_eq_one_imp_sq_eq_one _ hu h
  have hpm : 1 + (y / (1 + x)) ^ 2 = 1 ∨ 1 + (y / (1 + x)) ^ 2 = -1 := by
    have hfac : (1 + (y / (1 + x)) ^ 2 - 1) * (1 + (y / (1 + x)) ^ 2 + 1) = 0 := by
      linear_combination hsq1
    rcases mul_eq_zero.mp hfac with h0 | h0
    · left; linear_combination h0
    · right; linear_combination h0
  rcases hpm with h1 | hm1
  · rw [h1t2, div_eq_iff h1x, one_mul] at h1
    have hx : x = 1 := by linear_combination -h1
    have hy0 : y ^ 2 = 0 := by rw [hx] at hunit; linear_combination hunit
    exact hy (mul_self_eq_zero.mp (by rw [← sq]; exact hy0))
  · rw [h1t2, div_eq_iff h1x] at hm1
    have hx : x = -3 := by linear_combination hm1
    have hy2 : y ^ 2 = -8 := by rw [hx] at hunit; linear_combination hunit
    exact sq_eq_neg_eight_impossible ⟨y, hy2⟩

/-- On every point of the V2 circle domain, `(1 + tNode c ^ 2) ^ 512 ≠ 1` in `M`. -/
theorem dsM_ne_one (c : Circle) : dsM c ≠ (1 : M) := by
  have hne : (storedPt c).2 ≠ 0 := by
    intro h
    rw [storedPt_eq_power c, power_snd_eq_zero_iff] at h
    have hb := fibreExp_bounds c.1
    obtain ⟨k, hk⟩ := h
    unfold storedExp at hk
    split_ifs at hk <;> omega
  have ht : tNode c = (storedPt c).2 / (1 + (storedPt c).1) := rfl
  unfold dsM
  rw [ht]
  exact circle_ds_ne_one (storedPt c).1 (storedPt c).2 (storedPt_unit c)
    (one_add_storedPt_fst_ne_zero c) hne

/-- `v2Geometry` does NOT satisfy `GeometryLineMatch` because `v2Geometry.inv₀` divides by
`dsM (i, s) = (1 + tNode (i, s) ^ 2) ^ 512 ≠ 1` on every fibre. -/
theorem not_geometryLineMatch_v2Geometry : ¬ GeometryLineMatch v2Geometry := by
  intro h
  let u : Line₁ := (0, 0)
  let B : Lane → G := fun s => if s.val = 0 then 1 else 0
  have heq := h.inv₀_eq u B 0
  have hds_ne : toG (dsM (u, 0)) ≠ 1 := fun h1 =>
    dsM_ne_one (u, 0) (toG.injective (h1.trans (map_one toG).symm))
  have h4_nz : (4 : G) ≠ 0 := four_ne_zero_G
  have hL : v2Geometry.inv₀ u B 0 = (toG (dsM (u, 0)))⁻¹ / 4 := by
    change inv₀Fun (toG (fibrePt u).1) (toG (fibrePt u).2)
      (fun s => (1 + (toG (tNode (u, s))) ^ 2) ^ 512) B 0 = _
    have hds_eq : (1 + (toG (tNode (u, 0))) ^ 2) ^ 512 = toG (dsM (u, 0)) := by
      simp only [dsM, map_pow, map_add, map_one]
    simp only [inv₀Fun, Fin.val_zero, ↓reduceIte, B, show (1 : Lane).val = 1 by decide,
      show (2 : Lane).val = 2 by decide, show (3 : Lane).val = 3 by decide,
      Nat.one_ne_zero, show ¬ (2 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 0 by decide,
      zero_div, add_zero, hds_eq, one_div]
  have hR : circleInvMap u B 0 = 1 / 4 := by
    simp only [circleInvMap, Fin.val_zero, B, ↓reduceIte,
      show (1 : Lane).val = 1 by decide, show (2 : Lane).val = 2 by decide,
      show (3 : Lane).val = 3 by decide,
      Nat.one_ne_zero, show ¬ (2 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 0 by decide,
      add_zero, mul_one, map_inv₀, map_ofNat, one_div]
  rw [hL, hR] at heq
  have hinv : (toG (dsM (u, 0)))⁻¹ = 1 := by
    have hmul := congrArg (· * (4 : G)) heq
    rw [div_mul_cancel₀ _ h4_nz, div_mul_cancel₀ _ h4_nz] at hmul
    exact hmul
  exact hds_ne (inv_eq_one.mp hinv)

/-- After multiplying each circle lane `s` by `toG (dsM (i, s))`, `v2Geometry.inv₀` matches
`circleInvMap` (`fold::phi`) identically. -/
theorem v2Geometry_inv0_scaled (i : Line₁) (B : Lane → G) (k : Lane) :
    v2Geometry.inv₀ i (fun s => toG (dsM (i, s)) * B s) k = circleInvMap i B k := by
  have hds_eq (s : Lane) : toG (dsM (i, s)) = (1 + (toG (tNode (i, s))) ^ 2) ^ 512 := by
    simp only [dsM, map_pow, map_add, map_one]
  have hphi := v2Geometry_inv₀_matches_phi i B k
  simp only [← hds_eq] at hphi
  rw [hphi]
  have hx : (fibrePt i).1 = divisor i 0 := by
    rw [fibrePt_eq_factored]; rfl
  have hy : (fibrePt i).2 = divisor i 1 := by
    rw [fibrePt_eq_factored]; rfl
  have hq4 : algebraMap F G (4 : F)⁻¹ = (4 : G)⁻¹ := by
    rw [map_inv₀, map_ofNat]
  have hix : algebraMap F G (algebraMap M F (divisor i 0)⁻¹) = (toG (fibrePt i).1)⁻¹ := by
    rw [hx]; change toG (divisor i 0)⁻¹ = _; rw [map_inv₀]
  have hiy : algebraMap F G (algebraMap M F (divisor i 1)⁻¹) = (toG (fibrePt i).2)⁻¹ := by
    rw [hy]; change toG (divisor i 1)⁻¹ = _; rw [map_inv₀]
  unfold circleInvMap
  rw [hq4, hix, hiy]
  rcases k with ⟨kv, hkv⟩
  have hc : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> simp only [↓reduceIte,
    show ¬ (1 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 0 by decide,
    show ¬ (2 : ℕ) = 1 by decide, show ¬ (3 : ℕ) = 1 by decide, show ¬ (3 : ℕ) = 2 by decide] <;> ring

theorem v2Geometry_b_eq : v2Geometry.b = algebraMap M F := rfl
theorem v2Geometry_e_eq : v2Geometry.e = algebraMap F G := rfl

/-- `v2Geometry.inv₁` agrees identically with `lineInvMap` (`line_sums_half_g`). -/
theorem v2Geometry_inv1_eq (j : Line₂) (V : Lane → G) (k : Lane) :
    v2Geometry.inv₁ j V k = lineInvMap j V k := by
  have hlx : lineX j = divisor (j, 0) 2 := yNode_eq_domain_node (j, 0)
  have hly : lineY j = divisor (j, 0) 3 := yNode_eq_domain_node (j, 3)
  have hlz : lineZ j = divisor (j, 0) 4 := by
    unfold lineZ divisor; dsimp only; rw [hlx]; rfl
  have hq4 : algebraMap F G (4 : F)⁻¹ = (4 : G)⁻¹ := by rw [map_inv₀, map_ofNat]
  have hix : algebraMap F G (algebraMap M F (divisor (j, 0) 2)⁻¹) = (toG (lineX j))⁻¹ := by
    rw [← hlx]; change toG (lineX j)⁻¹ = _; rw [map_inv₀]
  have hiy : algebraMap F G (algebraMap M F (divisor (j, 0) 3)⁻¹) = (toG (lineY j))⁻¹ := by
    rw [← hly]; change toG (lineY j)⁻¹ = _; rw [map_inv₀]
  have hiz : algebraMap F G (algebraMap M F (divisor (j, 0) 4)⁻¹) = (toG (lineZ j))⁻¹ := by
    rw [← hlz]; change toG (lineZ j)⁻¹ = _; rw [map_inv₀]
  change inv₁Fun (toG (lineX j)) (toG (lineY j)) (toG (lineZ j)) V k = lineInvMap j V k
  unfold inv₁Fun lineInvMap
  rw [hq4, hix, hiy, hiz]
  rcases k with ⟨kv, hkv⟩
  have hc : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> simp only [↓reduceIte,
    show ¬ (1 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 0 by decide,
    show ¬ (2 : ℕ) = 1 by decide, show ¬ (3 : ℕ) = 1 by decide, show ¬ (3 : ℕ) = 2 by decide] <;> ring

private theorem Dpoly_eval_iterDouble (k : ℕ) (x : M) :
    (Dpoly G k).eval (toG (2 * x ^ 2 - 1)) = toG (iterDouble (k + 1) x) := by
  induction k with
  | zero =>
    simp only [Dpoly, eval_X, iterDouble]
  | succ k ih =>
    rw [Dpoly_eval_succ, ih]
    simp only [iterDouble, map_sub, map_mul, map_pow, map_ofNat, map_one]

/-- `v2Geometry` satisfies `QueryBasisMatch` unconditionally. -/
theorem v2Geometry_queryBasisMatch : QueryBasisMatch v2Geometry := by
  intro j t
  have hq : Payment.basisWeight v2Geometry.last (v2Geometry.nodes.z j) t =
      (NpolyK G 6 t.val).eval (toG (zNode j)) := by
    change ((lastBasis G).poly (Pi.single t (1 : G))).eval (toG (zNode j)) = _
    rw [lastBasis_apply]
    have hsum : (∑ u : Tail, C ((Pi.single t (1 : G) : Tail → G) u) * NpolyK G 6 u.val) =
        NpolyK G 6 t.val := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro u _ hut; simp [Pi.single_eq_of_ne hut]
      · intro h; exact (h (mem_univ t)).elim
    rw [hsum]
  rw [hq]
  have hz : zNode j = 2 * (divisor (j, 0) 4) ^ 2 - 1 := by
    change 2 * (2 * (yNode (j, 0)) ^ 2 - 1) ^ 2 - 1 =
      2 * (2 * (V2.ZK.Honest.Trial.Domain.node (j, 0)) ^ 2 - 1) ^ 2 - 1
    rw [yNode_eq_domain_node (j, 0)]
  rw [hz]
  unfold NpolyK bitProdTable
  rw [eval_prod, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hbit : t.val.testBit k.val = decide ((t.val / 2 ^ k.val) % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (t.val / 2 ^ k.val) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hbit]
  by_cases hb : (t.val / 2 ^ k.val) % 2 = 1
  · simp only [hb, decide_true, ↓reduceIte]
    exact Dpoly_eval_iterDouble k.val (divisor (j, 0) 4)
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, eval_one]

private theorem Dpoly_eval_iterate (b : ℕ) (x : F) :
    (Dpoly F b).eval x = (fun y : F => 2 * y ^ 2 - 1)^[b] x := by
  induction b with
  | zero => simp [Dpoly]
  | succ b ih =>
    rw [Dpoly_eval_succ, ih, Function.iterate_succ_apply']

private theorem Dpoly_eval_zkLine (x : F) (n k : ℕ) :
    (NpolyK F n k).eval x = V2.ZK.Concrete.line x k n := by
  unfold NpolyK V2.ZK.Concrete.line
  rw [eval_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  split_ifs
  · exact Dpoly_eval_iterate b x
  · simp

private theorem zkLine_two_mul (x : F) (q n : ℕ) :
    V2.ZK.Concrete.line x (2 * q) (n + 1) = V2.ZK.Concrete.line (2 * x ^ 2 - 1) q n := by
  unfold V2.ZK.Concrete.line
  rw [Finset.prod_range_succ']
  have h0 : (2 * q).testBit 0 = false := by
    rw [Nat.testBit_zero]; simp
  have hshift (b : ℕ) : (2 * q).testBit (b + 1) = q.testBit b := by
    rw [Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)]
  rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [hshift b, Function.iterate_succ_apply]

private theorem zkLine_two_mul_add_one (x : F) (q n : ℕ) :
    V2.ZK.Concrete.line x (2 * q + 1) (n + 1) = x * V2.ZK.Concrete.line (2 * x ^ 2 - 1) q n := by
  unfold V2.ZK.Concrete.line
  rw [Finset.prod_range_succ']
  have h0 : (2 * q + 1).testBit 0 = true := by
    rw [Nat.testBit_zero]; simp
  have hshift (b : ℕ) : (2 * q + 1).testBit (b + 1) = q.testBit b := by
    rw [Nat.testBit_succ, show (2 * q + 1) / 2 = q by omega]
  rw [h0]; simp only [↓reduceIte, Function.iterate_zero, id_eq]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [hshift b, Function.iterate_succ_apply]

/-- `v2Geometry` satisfies `CircleBasisMatch` unconditionally. -/
theorem v2Geometry_circleBasisMatch : CircleBasisMatch v2Geometry := by
  intro t ⟨md, b⟩
  rw [v2Geometry_oodWeight_eq t md b]
  unfold circleOodWeight
  dsimp only [v2Geometry]
  have hnum : (Payment.number (md, b)).val = 4 * (4 * md.1.val + md.2.val) + b.val := by
    change b.val + 4 * (md.2.val + 4 * md.1.val) = 4 * (4 * md.1.val + md.2.val) + b.val
    omega
  let aF : F := (1 - t ^ 2) / (1 + t ^ 2)
  let bF : F := (2 * t) / (1 + t ^ 2)
  have haG : eHom aF = (1 - eHom t ^ 2) / (1 + eHom t ^ 2) := by
    simp [aF, map_div₀, map_sub, map_add, map_pow, map_one]
  have hbG : eHom bF = (2 * eHom t) / (1 + eHom t ^ 2) := by
    simp [bF, map_div₀, map_mul, map_add, map_pow, map_ofNat, map_one]
  have hNmap : (NpolyK G 8 (4 * md.1.val + md.2.val)).eval (2 * (eHom aF) ^ 2 - 1) =
      eHom (V2.ZK.Concrete.line (2 * aF ^ 2 - 1) (4 * md.1.val + md.2.val) 8) := by
    rw [← Dpoly_eval_zkLine (2 * aF ^ 2 - 1) 8 (4 * md.1.val + md.2.val), ← NpolyK_map eHom 8]
    have hpt : (2 * eHom aF ^ 2 - 1 : G) = eHom (2 * aF ^ 2 - 1) := by
      simp [map_sub, map_mul, map_pow, map_ofNat, map_one]
    rw [hpt, Polynomial.eval_map_apply]
  rw [← haG, ← hbG, hNmap, hnum]
  set q := 4 * md.1.val + md.2.val
  rcases b with ⟨bv, hbv⟩
  have hbc : bv = 0 ∨ bv = 1 ∨ bv = 2 ∨ bv = 3 := by omega
  rcases hbc with rfl | rfl | rfl | rfl
  · simp only [laneFactor, ↓reduceIte, Nat.add_zero, one_mul,
      show (4 * q) / 2 = 2 * q by omega, show (4 * q) % 2 = 0 by omega, mul_one]
    exact congrArg eHom (zkLine_two_mul aF q 8).symm
  · simp only [laneFactor, show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte,
      show (4 * q + 1) / 2 = 2 * q by omega, show (4 * q + 1) % 2 = 1 by omega]
    rw [← map_mul, mul_comm]
    exact congrArg eHom (by rw [zkLine_two_mul aF q 8])
  · simp only [laneFactor, show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte,
      show (4 * q + 2) / 2 = 2 * q + 1 by omega, show (4 * q + 2) % 2 = 0 by omega, mul_one]
    rw [← map_mul]
    exact congrArg eHom (zkLine_two_mul_add_one aF q 8).symm
  · simp only [laneFactor, show ¬ (3 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 1 by decide,
      show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte,
      show (4 * q + 3) / 2 = 2 * q + 1 by omega, show (4 * q + 3) % 2 = 1 by omega]
    rw [← map_mul, ← map_mul]
    apply congrArg eHom
    rw [zkLine_two_mul_add_one aF q 8]
    simp only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]
    change aF * bF * _ = aF * _ * bF
    ring

/-- `v2Layout` (`Geom/Soundness.lean`) satisfies `LayoutOpeningMatch` unconditionally. -/
theorem v2Layout_openingMatch : LayoutOpeningMatch v2Layout where
  c1_base _ _ _ := rfl
  c1_mask leaf l := by
    change decodeFAt leaf (2 + 128 * l.val + 108) = readF (leaf.drop (2 + 128 * l.val + 108)) 0
    unfold decodeFAt readF
    congr 1; funext k
    simp [Payload.word, List.getElem?_drop, Nat.add_assoc]
  c2_eq leaf l h := by
    change decodeFAt leaf (2 + 40 * l.val + 20 * h.val) =
      readF (leaf.drop (2 + 40 * l.val + 20 * h.val)) 0
    unfold decodeFAt readF
    congr 1; funext k
    simp [Payload.word, List.getElem?_drop, Nat.add_assoc]
  fold_eq leaf l := by
    change decodeGAt leaf (2 + 40 * l.val) = readG (leaf.drop 2) l.val
    unfold decodeGAt readG
    congr 1; funext j k
    simp [Payload.word, List.getElem?_drop, Nat.add_assoc]

/-! ### 3. Wire-scaled messages (`scaleMessages`, `fillScaled`) -/

/-- Multiply C1 and C2 circle entries by the exact stereographic scaling factor `dsM c ∈ M`,
bridging raw wire bytes (`v2Layout`, `AspisV2/Funs.lean`) to the stereographically cleared
circle codeword convention of `v2Geometry` / `v2Codes`. -/
def scaleMessages (T : Messages M F G) : Messages M F G := { T with
  base := fun c j => dsM c * T.base c j
  mask := fun c => bHom (dsM c) * T.mask c
  helpers := fun c h => bHom (dsM c) * T.helpers c h }

/-- Fill committed leaves into `T` using raw wire decoder `layout` and then apply stereographic
scaling `dsM`. -/
def fillScaled (layout : Layout M F G Bytes) (T : Messages M F G) (leaves : Leaves Bytes) :
    Messages M F G :=
  scaleMessages (fill layout T leaves)

theorem word_scaleMessages (T : Messages M F G) (c : Circle) (j : Col) :
    IOP.word v2Geometry (scaleMessages T) c j = bHom (dsM c) * IOP.word v2Geometry T c j := by
  unfold IOP.word scaleMessages
  dsimp only [v2Geometry]
  split_ifs <;> simp [map_mul]

theorem Bword_scaleMessages (T : Messages M F G) (w : Coins v2Geometry m) (c : Circle) :
    Bword v2Geometry m (scaleMessages T) w c = toG (dsM c) * Bword v2Geometry m T w c := by
  have hscal (k : Col) :
      v2Geometry.e (IOP.word v2Geometry (scaleMessages T) c k) =
        toG (dsM c) * v2Geometry.e (IOP.word v2Geometry T c k) := by
    rw [word_scaleMessages, map_mul]; rfl
  unfold Bword batch
  simp only [hscal, smul_eq_mul]
  generalize toG (dsM c) = s
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem U_eq_inv0 (D : Geometry M F G) (T : Messages M F G) (w : Coins D m)
    (u : Line₁) (k : Lane) :
    U D m T w k u = D.inv₀ u (fun s => Bword D m T w (u, s)) k := rfl

/-- Key wire-to-model identity: applying `v2Geometry.inv₀` to `scaleMessages T` equals applying
the verifier's unscaled `circleInvMap` (`fold::phi`) to `T`. -/
theorem v2Geometry_inv0_scaleMessages (T : Messages M F G) (w : Coins v2Geometry m)
    (u : Line₁) (k : Lane) :
    U v2Geometry m (scaleMessages T) w k u =
      circleInvMap u (fun s => Bword v2Geometry m T w (u, s)) k :=
  @Eq.trans G
    (U v2Geometry m (scaleMessages T) w k u)
    (v2Geometry.inv₀ u (fun s => Bword v2Geometry m (scaleMessages T) w (u, s)) k)
    (circleInvMap u (fun s => Bword v2Geometry m T w (u, s)) k)
    (U_eq_inv0 v2Geometry (scaleMessages T) w u k)
    (@Eq.trans G _
      (v2Geometry.inv₀ u (fun s => toG (dsM (u, s)) * Bword v2Geometry m T w (u, s)) k) _
      (congrArg (fun f : Lane → G => v2Geometry.inv₀ u f k)
        (funext fun s => Bword_scaleMessages T w (u, s)))
      (v2Geometry_inv0_scaled u (fun s => Bword v2Geometry m T w (u, s)) k))

/-! ### 4. Computable transcript scan order (`scanList`, `scanOrderStream`, `scanOrderProbe`) -/

/-- Computable ordered twin of `Partial.scan`: retains up to 21 distinct elements in
exact transcript scan order (first-seen order, matching `TranscriptF5.queries`). -/
def scanList {A : Type} [DecidableEq A] : (k : ℕ) → (Fin k → Option A) → List A → Option (List A)
  | 0, _, acc => some acc
  | k + 1, x, acc =>
      if acc.length = 21 then some acc
      else match x 0 with
        | none => none
        | some a =>
            let acc' := if a ∈ acc then acc else acc ++ [a]
            scanList k (Fin.tail x) acc'

theorem scanList_nodup_toFinset {A : Type} [DecidableEq A] :
    ∀ (k : ℕ) (x : Fin k → Option A) (acc : List A) (L : List A),
      acc.Nodup → scanList k x acc = some L →
      L.Nodup ∧ Partial.scan k x acc.toFinset = some L.toFinset
  | 0, _, acc, L, hnd, h => by
    unfold scanList at h
    cases h
    exact ⟨hnd, rfl⟩
  | k + 1, x, acc, L, hnd, h => by
    unfold scanList at h
    unfold Partial.scan
    have hcard : acc.toFinset.card = acc.length := List.toFinset_card_of_nodup hnd
    rw [hcard]
    split_ifs at h ⊢ with hlen
    · cases h; exact ⟨hnd, rfl⟩
    · cases hx : x 0 with
      | none => simp [hx] at h
      | some a =>
        simp only [hx, Option.bind_eq_bind, Option.bind_some] at h ⊢
        by_cases hmem : a ∈ acc
        · simp only [hmem, ↓reduceIte] at h
          have ih := scanList_nodup_toFinset k (Fin.tail x) acc L hnd h
          refine ⟨ih.1, ?_⟩
          convert ih.2 using 2
          ext z; simp [hmem]
        · simp only [hmem, ↓reduceIte] at h
          have hnd' : (acc ++ [a]).Nodup := by
            rw [List.nodup_append]
            exact ⟨hnd, List.nodup_singleton a, fun b hb c hc => by
              simp only [List.mem_singleton] at hc; subst hc; exact fun heq => hmem (heq ▸ hb)⟩
          have ih := scanList_nodup_toFinset k (Fin.tail x) (acc ++ [a]) L hnd' h
          refine ⟨ih.1, ?_⟩
          convert ih.2 using 2
          ext z; simp

theorem partial_scan_implies_scanList {A : Type} [DecidableEq A] :
    ∀ (k : ℕ) (x : Fin k → Option A) (acc : List A) (S : Finset A),
      acc.Nodup → Partial.scan k x acc.toFinset = some S →
      ∃ L, scanList k x acc = some L ∧ L.Nodup ∧ L.toFinset = S
  | 0, _, acc, S, hnd, h => by
    unfold Partial.scan at h
    cases h
    exact ⟨acc, rfl, hnd, rfl⟩
  | k + 1, x, acc, S, hnd, h => by
    unfold Partial.scan at h
    have hcard : acc.toFinset.card = acc.length := List.toFinset_card_of_nodup hnd
    rw [hcard] at h
    unfold scanList
    split_ifs at h ⊢ with hlen
    · cases h; exact ⟨acc, rfl, hnd, rfl⟩
    · cases hx : x 0 with
      | none => simp [hx] at h
      | some a =>
        simp only [hx, Option.bind_eq_bind, Option.bind_some] at h ⊢
        by_cases hmem : a ∈ acc
        · simp only [hmem, ↓reduceIte]
          have h' : Partial.scan k (Fin.tail x) acc.toFinset = some S := by
            convert h using 2
            ext z; simp [hmem]
          exact partial_scan_implies_scanList k (Fin.tail x) acc S hnd h'
        · simp only [hmem, ↓reduceIte]
          have hnd' : (acc ++ [a]).Nodup := by
            rw [List.nodup_append]
            exact ⟨hnd, List.nodup_singleton a, fun b hb c hc => by
              simp only [List.mem_singleton] at hc; subst hc; exact fun heq => hmem (heq ▸ hb)⟩
          have h' : Partial.scan k (Fin.tail x) (acc ++ [a]).toFinset = some S := by
            convert h using 2
            ext z; simp
          exact partial_scan_implies_scanList k (Fin.tail x) (acc ++ [a]) S hnd' h'

theorem scanList_extend {A : Type} [DecidableEq A] :
    ∀ (k : ℕ) (x y : Fin k → Option A) (acc : List A) (L : List A),
      (∀ i v, x i = some v → y i = some v) →
      scanList k x acc = some L → scanList k y acc = some L
  | 0, _, _, _, _, _, h => h
  | k + 1, x, y, acc, L, hag, h => by
    unfold scanList at h ⊢
    split_ifs at h ⊢ with hlen
    · exact h
    · cases hx : x 0 with
      | none => simp [hx] at h
      | some a =>
        simp only [hx] at h
        rw [hag 0 a hx]
        exact scanList_extend k (Fin.tail x) (Fin.tail y) _ L (fun i => hag i.succ) h

theorem scanList_map_inj {A B : Type} [DecidableEq A] [DecidableEq B] (f : A ↪ B) :
    ∀ (k : ℕ) (x : Fin k → Option A) (acc : List A),
      scanList k (fun i => (x i).map f) (acc.map f) = (scanList k x acc).map (List.map f)
  | 0, _, _ => rfl
  | k + 1, x, acc => by
    unfold scanList
    simp only [List.length_map]
    split_ifs with hlen
    · rfl
    · cases hx : x 0 with
      | none => simp
      | some a =>
        simp only [Option.map_some]
        have hmem : f a ∈ acc.map f ↔ a ∈ acc := by
          simp only [List.mem_map]
          exact ⟨fun ⟨b, hb, heq⟩ => f.injective heq ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
        by_cases ha : a ∈ acc
        · simp only [ha, hmem.mpr ha, ↓reduceIte]
          exact scanList_map_inj f k (Fin.tail x) acc
        · simp only [ha, show f a ∉ acc.map f from fun h => ha (hmem.mp h), ↓reduceIte]
          have happ : acc.map f ++ [f a] = (acc ++ [a]).map f := by simp
          rw [happ]
          exact scanList_map_inj f k (Fin.tail x) (acc ++ [a])

/-- Construct an explicit computable bijection `Fin 21 ≃ ↥S` from a nodup 21-element list
whose `toFinset` is `S`. -/
def listToEquiv {A : Type} [DecidableEq A] (L : List A) (hnd : L.Nodup)
    (hlen : L.length = 21) (S : Finset A) (hS : L.toFinset = S) : Fin 21 ≃ ↥S := by
  let f : Fin 21 → ↥S := fun i =>
    ⟨L[i.val]'(by omega), by rw [← hS, List.mem_toFinset]; exact List.getElem_mem (by omega)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hval : L[i.val]'(by omega) = L[j.val]'(by omega) := congrArg Subtype.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
  have hsurj : Function.Surjective f := by
    rintro ⟨a, ha⟩
    have hmem : a ∈ L := List.mem_toFinset.mp (hS ▸ ha)
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨⟨idx, by omega⟩, rfl⟩
  exact Equiv.ofBijective f ⟨hinj, hsurj⟩

theorem listToEquiv_apply {A : Type} [DecidableEq A] (L : List A) (hnd : L.Nodup)
    (hlen : L.length = 21) (S : Finset A) (hS : L.toFinset = S) (i : Fin 21) :
    (listToEquiv L hnd hlen S hS i).val = L[i.val]'(by omega) := rfl

/-- Computable scan ordering of a 64-word query stream `stream : Fin 64 → Line₁`. -/
def scanOrderStream (stream : Fin 64 → Line₁) : Option (List Line₁) :=
  scanList 64 (fun i => some (stream i)) []

/-- Computable scan ordering from an 8-block probe `probe : Fin 8 → Option Digest`. -/
def scanOrderProbe (probe : Fin 8 → Option Digest) : Option (List Line₁) :=
  scanList 64 (Partial.unpack probe) []

theorem sample_card (q : Sample) : q.val.card = 21 := by
  have h1 : Fintype.card ↥q.val = q.val.card := Fintype.card_coe q.val
  have h2 : Fintype.card ↥q.val = Fintype.card (Fin 21) := Fintype.card_congr (IOP.order q).symm
  rw [← h1, h2, Fintype.card_fin]

/-- Exact bijection `Fin 21 ≃ ↥q.val` extracted from a successful `scanOrderProbe` / `scanOrderStream`. -/
def scanEquivOfList (q : Sample) (L : List Line₁) (hnd : L.Nodup)
    (hS : L.toFinset = q.val) : Fin 21 ≃ ↥q.val :=
  have hlen : L.length = 21 := by
    have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
    rw [hS, sample_card q] at hcard
    exact hcard.symm
  listToEquiv L hnd hlen q.val hS

/-- Total fallback ordering: uses `scanOrderProbe` when it yields `q.val`, and falls back to
`IOP.order q` otherwise (never reached on accepted runs). -/
def scanOrderOrDefault (probe : Fin 8 → Option Digest) (q : Sample) : Fin 21 ≃ ↥q.val :=
  if h : ∃ L, scanOrderProbe probe = some L ∧ L.toFinset = q.val then
    let L := h.choose
    let hspec := h.choose_spec
    have hinfo := scanList_nodup_toFinset 64 (Partial.unpack probe) [] L List.nodup_nil hspec.1
    scanEquivOfList q L hinfo.1 hspec.2
  else
    IOP.order q

theorem scanOrderOrDefault_eq_list (probe : Fin 8 → Option Digest) (q : Sample)
    (L : List Line₁) (hscan : scanOrderProbe probe = some L) (hS : L.toFinset = q.val)
    (i : Fin 21) :
    (scanOrderOrDefault probe q i).val =
      L[i.val]'(by
        have hinfo := scanList_nodup_toFinset 64 (Partial.unpack probe) [] L List.nodup_nil hscan
        have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hinfo.1
        rw [hS, sample_card q] at hcard
        rw [← hcard]; exact i.isLt) := by
  unfold scanOrderOrDefault
  have hex : ∃ L', scanOrderProbe probe = some L' ∧ L'.toFinset = q.val := ⟨L, hscan, hS⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have huniq : hex.choose = L := Option.some.inj (hex.choose_spec.1.symm.trans hscan)
  simp only [scanEquivOfList, listToEquiv_apply]
  congr 1

/-- Total fallback ordering from a complete 64-word `stream : Fin 64 → Line₁` (used by the
soundness-transport book reading the `.queries` cell from the grouped oracle log). -/
def scanOrderStreamOrDefault (stream : Fin 64 → Line₁) (q : Sample) : Fin 21 ≃ ↥q.val :=
  if h : ∃ L, scanOrderStream stream = some L ∧ L.toFinset = q.val then
    let L := h.choose
    let hspec := h.choose_spec
    have hinfo := scanList_nodup_toFinset 64 (fun i => some (stream i)) [] L List.nodup_nil hspec.1
    scanEquivOfList q L hinfo.1 hspec.2
  else
    IOP.order q

/-- If `probe` agrees with `stream` on every present word and `scanOrderProbe probe = some L` with
`L.toFinset = q.val`, then `scanOrderStreamOrDefault stream q` equals `scanOrderOrDefault probe q`. -/
theorem scanOrderStream_eq_probe (probe : Fin 8 → Option Digest) (stream : Fin 64 → Line₁)
    (q : Sample) (L : List Line₁)
    (hag : ∀ i v, Partial.unpack probe i = some v → v = stream i)
    (hscan : scanOrderProbe probe = some L) (hS : L.toFinset = q.val) :
    scanOrderStreamOrDefault stream q = scanOrderOrDefault probe q := by
  have hst : scanOrderStream stream = some L :=
    scanList_extend 64 (Partial.unpack probe) (fun i => some (stream i)) [] L
      (fun i v hv => congrArg some (hag i v hv).symm) hscan
  apply Equiv.ext; intro i; apply Subtype.ext
  have hlen : i.val < L.length := by
    have hinfo := scanList_nodup_toFinset 64 (Partial.unpack probe) [] L List.nodup_nil hscan
    have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hinfo.1
    rw [hS, sample_card q] at hcard; rw [← hcard]; exact i.isLt
  have h1 : (scanOrderStreamOrDefault stream q i).val = L[i.val]'hlen := by
    unfold scanOrderStreamOrDefault
    have hex : ∃ L', scanOrderStream stream = some L' ∧ L'.toFinset = q.val := ⟨L, hst, hS⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have huniq : hex.choose = L := Option.some.inj (hex.choose_spec.1.symm.trans hst)
    simp only [scanEquivOfList, listToEquiv_apply]
    congr 1
  exact h1.trans (scanOrderOrDefault_eq_list probe q L hscan hS i).symm

/-! ### 5. Order-parameterized IOP acceptance (`AcceptOrd`) -/

section AcceptOrd
variable {B E K : Type} [Field B] [Field E] [Field K]
variable (D : Geometry B E K) (A : Air E K) (m' : Finset E) [Nonempty (Outside m')]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m')
  (ord : Fin 21 ≃ ↥(w .queries : Sample).val)

def indexOrd (i : Fin 21) : Line₁ := (ord i).val
def residualOrd (v : Line₁ → K) : K[X] := ofFn 21 (fun i => v (indexOrd D m' w ord i))
def queryOrd (i : Tail) : K := (residualOrd D m' w ord (fun u => A.queryWeight u.1 i)).eval (rho D m' w)
def queryClaimOrd : K := (residualOrd D m' w ord (rightValue D m' T w)).eval (rho D m' w)
def lastWeightOrd : Tail → K := folded D A m' w + D.e (w .finalBatch) • queryOrd D A m' w ord
def lastClaimOrd : K := secondOut D m' T w + D.e (w .finalBatch) * queryClaimOrd D m' T w ord

/-- Order-parameterized version of `Sound/Decision.lean`'s `IOP.Accept`, matching `IOP.Accept`
definitionally when `ord = IOP.order (w .queries)`. -/
structure AcceptOrd : Prop where
  semantic : Chain (fun i => (T.semantic i).val) (w .masked) T.total (terminal D A m' w T.answers)
  distinct : let o := points D m' w
             o.1 ≠ o.2.1 ∧ o.1 ≠ o.2.2 ∧ o.2.1 ≠ o.2.2
  first : foldIn T.first.val = claim D m' T w
  second : foldIn T.second.val = firstOut D m' T w
  check : (residualOrd D m' w ord (left D m' T w)).eval (rho D m' w) = 0
  final : Chain (fun i => (T.certificate i).val) (lastPoint D m' w) (lastClaimOrd D m' T w ord)
    (A.finalEval T.final (lastPoint D m' w) * A.finalEval (lastWeightOrd D A m' w ord) (lastPoint D m' w))

theorem acceptOrd_default_iff :
    AcceptOrd D A m' T w (IOP.order (w .queries)) ↔ Accept D A m' T w := by
  constructor
  · intro h; exact ⟨h.semantic, h.distinct, h.first, h.second, h.check, h.final⟩
  · intro h; exact ⟨h.semantic, h.distinct, h.first, h.second, h.check, h.final⟩

theorem reads_sample_ord (i : Line₁) :
    i ∈ (w .queries : Sample).val ↔ ∃ j, indexOrd D m' w ord j = i := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := ord.surjective ⟨i, h⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  · rintro ⟨j, rfl⟩
    exact (ord j).property

end AcceptOrd

#print axioms enumSet_not_order_invariant
#print axioms dsM_ne_zero
#print axioms dsM_ne_one
#print axioms not_geometryLineMatch_v2Geometry
#print axioms v2Geometry_inv0_scaled
#print axioms v2Geometry_inv1_eq
#print axioms v2Geometry_queryBasisMatch
#print axioms v2Geometry_circleBasisMatch
#print axioms v2Layout_openingMatch
#print axioms v2Geometry_inv0_scaleMessages
#print axioms scanList_nodup_toFinset
#print axioms partial_scan_implies_scanList
#print axioms scanList_extend
#print axioms scanList_map_inj
#print axioms scanOrderOrDefault_eq_list
#print axioms scanOrderStream_eq_probe
#print axioms acceptOrd_default_iff
end
end V2.Refine.Rev
