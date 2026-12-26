import model5.ReplayBase

/-!
# Pure-Math Geometry & Cube Evaluation Helpers (`V2Model.Model5.Replay`)

Self-contained pure-mathematics lemmas decoupling the PIN-3 frozen withdrawal replay from any
PIN-2 `AspisV2` / `HeaderShape` modules:

1. `fastPoint` / `fastPoint_spec`: repeated-squaring circle domain evaluator matching
   `V2.ZK.Honest.Trial.Domain.factored`.
2. `lineInvMap`, `circleOodWeight`, `iterDouble`, `bitProdTable`, and multilinear evaluation
   identities (`cube_evaluate_add`, `cube_evaluate_smul`, `cube_evaluate_zero`,
   `cube_evaluate_sum`, `cube_evaluate_bitProd`).
3. `v2Geometry_e_eq`, `v2Geometry_inv1_eq`, `v2Geometry_queryBasisMatch`,
   `v2Geometry_circleBasisMatch`.

Zero `sorry`, zero `native_decide`, zero PIN-2 verifier imports, standard axioms only.
-/

noncomputable section
namespace V2Model.Model5.Replay

open Polynomial Finset
open V2 V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.ZK.Honest.Trial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ### 1. Fast circle-domain evaluation (`fastPoint`, `fastPoint_spec`) -/

abbrev PNat := ℕ × ℕ

private def pNatG : ℕ := 2147483647

def mulNat (a b : PNat) : PNat :=
  let re := (a.1 * b.1 + (pNatG - a.2 % pNatG) * b.2) % pNatG
  let im := (a.1 * b.2 + a.2 * b.1) % pNatG
  (re, im)

def toPoint (a : PNat) : Domain.Point := ((a.1 : M), (a.2 : M))

theorem mulNat_sound (a b : PNat) :
    toPoint (mulNat a b) = Domain.mul (toPoint a) (toPoint b) := by
  have hp : (pNatG : M) = 0 := by
    change ((p : ℕ) : ZMod p) = 0
    exact ZMod.natCast_self p
  have hmod : ∀ n : ℕ, ((n % pNatG : ℕ) : M) = (n : M) := by
    intro n
    exact ZMod.natCast_mod n p
  have hsub : ((pNatG - a.2 % pNatG : ℕ) : M) = -(a.2 : M) := by
    have hle : a.2 % pNatG ≤ pNatG := le_of_lt (Nat.mod_lt _ (by decide))
    rw [Nat.cast_sub hle, hp, zero_sub, hmod]
  unfold toPoint mulNat Domain.mul
  ext
  · dsimp only
    rw [hmod]
    push_cast
    rw [hsub]
    ring
  · dsimp only
    rw [hmod]
    push_cast
    ring

def pow2Nat : ℕ → PNat
  | 0 => (2, 1268011823)
  | k + 1 => mulNat (pow2Nat k) (pow2Nat k)

theorem pow2Nat_sound (k : ℕ) : toPoint (pow2Nat k) = Domain.power (2 ^ k) := by
  induction k with
  | zero =>
    change toPoint (2, 1268011823) = Domain.mul (1, 0) Domain.g
    simp [toPoint, Domain.mul, Domain.g]
  | succ k ih =>
    rw [pow2Nat, mulNat_sound, ih, pow_succ, mul_two, Domain.powerAdd]

def powNatAux : ℕ → ℕ → PNat → PNat
  | 0, _, _ => (1, 0)
  | fuel + 1, n, base =>
    if n = 0 then (1, 0)
    else
      let half := powNatAux fuel (n / 2) (mulNat base base)
      if n % 2 = 1 then mulNat base half else half

theorem powNatAux_sound (fuel n k : ℕ) (h : n < 2 ^ fuel) :
    toPoint (powNatAux fuel n (pow2Nat k)) = Domain.power (n * 2 ^ k) := by
  induction fuel generalizing n k with
  | zero =>
    have hn : n = 0 := by simp at h; exact h
    subst hn
    simp [powNatAux, toPoint, Domain.power]
  | succ fuel ih =>
    unfold powNatAux
    by_cases hn : n = 0
    · subst hn
      simp [toPoint, Domain.power]
    · simp only [hn, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ fuel := by
        rw [pow_succ'] at h
        omega
      have step := ih (n / 2) (k + 1) hhalf
      rw [pow2Nat] at step
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [mulNat_sound, pow2Nat_sound, step, ← Domain.powerAdd]
        congr 1
        rw [pow_succ']
        have hdiv : n = 2 * (n / 2) + 1 := by omega
        conv_rhs => rw [hdiv]
        ring
      · simp only [hodd, ↓reduceIte]
        rw [step]
        congr 1
        rw [pow_succ']
        have hdiv : n = 2 * (n / 2) := by omega
        conv_rhs => rw [hdiv]
        ring

def powNat (n : ℕ) : PNat := powNatAux 32 n (pow2Nat 0)

theorem powNat_sound (n : ℕ) (hn : n < 2 ^ 32) : toPoint (powNat n) = Domain.power n := by
  simpa [powNat] using powNatAux_sound 32 n 0 hn

def revNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, u => u % 2 * 2 ^ n + revNat n (u / 2)

theorem revNat_eq (n u : ℕ) : revNat n u = Domain.rev n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    unfold revNat Domain.rev
    rw [ih]

theorem revNat_lt (n u : ℕ) : revNat n u < 2 ^ n := by
  induction n generalizing u with
  | zero => simp [revNat]
  | succ n ih =>
    unfold revNat
    have h1 : u % 2 ≤ 1 := by omega
    have h2 : revNat n (u / 2) < 2 ^ n := ih (u / 2)
    rw [pow_succ']
    nlinarith

def fastPoint (n : ℕ) : PNat := powNat (128 + 512 * revNat 21 n)

section FastPointSpec
attribute [local irreducible] Domain.power Domain.rev powNat revNat

private theorem exponent_small (n : ℕ) (h : n < 2 ^ 21) : 128 + 512 * n < 2 ^ 32 := by omega

theorem fastPoint_spec (n : ℕ) : toPoint (fastPoint n) = Domain.factored n := by
  unfold fastPoint
  refine (powNat_sound _ (exponent_small _ (revNat_lt 21 n))).trans ?_
  rw [revNat_eq, Domain.tables, Domain.direct]
end FastPointSpec

/-! ### 2. Concrete circle/line weights and `Cube.evaluate` linearity -/

def iterDouble : ℕ → M → M
  | 0, x => x
  | k + 1, x => 2 * (iterDouble k x) ^ 2 - 1

def circleInvMap (i : Line₁) (B : Lane → G) : Lane → G :=
  let ix : G := algebraMap F G (algebraMap M F (divisor i 0)⁻¹)
  let iy : G := algebraMap F G (algebraMap M F (divisor i 1)⁻¹)
  let q4 : G := algebraMap F G (4 : F)⁻¹
  fun k => match k.val with
    | 0 => q4 * (B 0 + B 1 + B 2 + B 3)
    | 1 => q4 * iy * (B 0 - B 1 - B 2 + B 3)
    | 2 => q4 * ix * (B 0 + B 1 - B 2 - B 3)
    | _ => q4 * (ix * iy) * (B 0 - B 1 + B 2 - B 3)

def lineInvMap (j : Line₂) (V : Lane → G) : Lane → G :=
  let lx : G := algebraMap F G (algebraMap M F (divisor (j, 0) 2)⁻¹)
  let ly : G := algebraMap F G (algebraMap M F (divisor (j, 0) 3)⁻¹)
  let iz : G := algebraMap F G (algebraMap M F (divisor (j, 0) 4)⁻¹)
  let q4 : G := algebraMap F G (4 : F)⁻¹
  fun k => match k.val with
    | 0 => q4 * (V 0 + V 1 + V 2 + V 3)
    | 1 => q4 * ((V 0 - V 1) * lx + (V 3 - V 2) * ly)
    | 2 => q4 * iz * (V 0 + V 1 - V 2 - V 3)
    | _ => q4 * iz * ((V 0 - V 1) * lx - (V 3 - V 2) * ly)

def circleOodWeight (t : F) (j : ℕ) : F :=
  let a := (1 - t ^ 2) / (1 + t ^ 2)
  let b := (2 * t) / (1 + t ^ 2)
  V2.ZK.Concrete.line a (j / 2) 9 * (if j % 2 = 0 then 1 else b)

theorem cube_lower_add {n : ℕ} (u v : Cube.Vector G (n + 1)) (r : G) :
    Cube.lower (u + v) r = Cube.lower u r + Cube.lower v r := by
  funext j
  have h0 : (u + v) (finProdFinEquiv (j, (0 : Fin 2))) =
      u (finProdFinEquiv (j, (0 : Fin 2))) + v (finProdFinEquiv (j, (0 : Fin 2))) := rfl
  have h1 : (u + v) (finProdFinEquiv (j, (1 : Fin 2))) =
      u (finProdFinEquiv (j, (1 : Fin 2))) + v (finProdFinEquiv (j, (1 : Fin 2))) := rfl
  simp only [Cube.lower, Cube.sectionAt, Pi.add_apply, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, h0, h1]
  ring

theorem cube_lower_smul {n : ℕ} (c : G) (u : Cube.Vector G (n + 1)) (r : G) :
    Cube.lower (c • u) r = c • Cube.lower u r := by
  funext j
  have h0 : (c • u) (finProdFinEquiv (j, (0 : Fin 2))) = c * u (finProdFinEquiv (j, (0 : Fin 2))) := rfl
  have h1 : (c • u) (finProdFinEquiv (j, (1 : Fin 2))) = c * u (finProdFinEquiv (j, (1 : Fin 2))) := rfl
  simp only [Cube.lower, Cube.sectionAt, Pi.smul_apply, smul_eq_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, h0, h1]
  ring

theorem cube_evaluate_add : ∀ (n : ℕ) (u v : Cube.Vector G n) (r : Fin n → G),
    Cube.evaluate n (u + v) r = Cube.evaluate n u r + Cube.evaluate n v r
  | 0, _, _, _ => rfl
  | n + 1, _, _, _ => by
    simp only [Cube.evaluate, cube_lower_add]
    exact cube_evaluate_add n _ _ _

theorem cube_evaluate_smul : ∀ (n : ℕ) (c : G) (u : Cube.Vector G n) (r : Fin n → G),
    Cube.evaluate n (c • u) r = c * Cube.evaluate n u r
  | 0, _, _, _ => rfl
  | n + 1, c, _, _ => by
    simp only [Cube.evaluate, cube_lower_smul]
    exact cube_evaluate_smul n c _ _

theorem cube_evaluate_zero : ∀ (n : ℕ) (r : Fin n → G),
    Cube.evaluate n (0 : Cube.Vector G n) r = 0
  | 0, _ => rfl
  | n + 1, r => by
    have h0 : Cube.lower (0 : Cube.Vector G (n + 1)) (r 0) = 0 := by
      funext j
      simp only [Cube.lower, Cube.sectionAt, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      change (0 : G) + ((0 : G) - 0) * r 0 = 0
      ring
    simp only [Cube.evaluate, h0]
    exact cube_evaluate_zero n _

theorem cube_evaluate_sum {ι : Type} (s : Finset ι) (n : ℕ) (f : ι → Cube.Vector G n) (r : Fin n → G) :
    Cube.evaluate n (∑ i ∈ s, f i) r = ∑ i ∈ s, Cube.evaluate n (f i) r := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, cube_evaluate_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, cube_evaluate_add, ih]

def bitProdTable (n : ℕ) (f : Fin n → G) (t : Fin (2 ^ n)) : G :=
  ∏ k : Fin n, if (t.val / 2 ^ k.val) % 2 = 1 then f k else 1

theorem cube_evaluate_bitProd : ∀ (n : ℕ) (f : Fin n → G) (r : Fin n → G),
    Cube.evaluate n (bitProdTable n f) r = ∏ k : Fin n, (1 + r k * (f k - 1))
  | 0, _, _ => by
    simp [Cube.evaluate, bitProdTable]
  | n + 1, f, r => by
    have hlow : Cube.lower (bitProdTable (n + 1) f) (r 0) =
        (1 + r 0 * (f 0 - 1)) • bitProdTable n (Fin.tail f) := by
      funext j
      have h0 : (finProdFinEquiv (j, (0 : Fin 2))).val = 2 * j.val := by
        simp [finProdFinEquiv]
      have h1 : (finProdFinEquiv (j, (1 : Fin 2))).val = 2 * j.val + 1 := by
        simp [finProdFinEquiv]; omega
      have hbit0 : bitProdTable (n + 1) f (finProdFinEquiv (j, (0 : Fin 2))) =
          bitProdTable n (Fin.tail f) j := by
        unfold bitProdTable
        rw [Fin.prod_univ_succ]
        simp only [h0, Fin.val_zero, pow_zero, Nat.div_one, Nat.mul_mod_right,
          show ¬ (0 : ℕ) = 1 by decide, ↓reduceIte, one_mul]
        apply Finset.prod_congr rfl; intro k _
        simp only [Fin.val_succ, pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2), Fin.tail]
      have hbit1 : bitProdTable (n + 1) f (finProdFinEquiv (j, (1 : Fin 2))) =
          f 0 * bitProdTable n (Fin.tail f) j := by
        unfold bitProdTable
        rw [Fin.prod_univ_succ]
        simp only [h1, Fin.val_zero, pow_zero, Nat.div_one, Nat.mul_add_mod,
          show (1 : ℕ) % 2 = 1 by decide, ↓reduceIte]
        apply congrArg (f 0 * ·)
        apply Finset.prod_congr rfl; intro k _
        have hdiv : (2 * j.val + 1) / (2 * 2 ^ k.val) = j.val / 2 ^ k.val := by
          rw [← Nat.div_div_eq_div_mul, show (2 * j.val + 1) / 2 = j.val by omega]
        simp only [Fin.val_succ, pow_succ', hdiv, Fin.tail]
      simp only [Cube.lower, Cube.sectionAt, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul, hbit0, hbit1]
      ring
    rw [Cube.evaluate, hlow, cube_evaluate_smul, cube_evaluate_bitProd n (Fin.tail f) (Fin.tail r),
      Fin.prod_univ_succ]
    rfl

/-! ### 3. Concrete `v2Geometry` basis and inverse-transform identities -/

theorem v2Geometry_e_eq : v2Geometry.e = algebraMap F G := rfl

private theorem dpoly_eval_toG_iterDouble (k : ℕ) (x : M) :
    (Dpoly G k).eval (toG x) = toG (iterDouble k x) := by
  induction k with
  | zero => simp [Dpoly, iterDouble]
  | succ k ih =>
    rw [Dpoly_eval_succ, ih, iterDouble]
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]

private theorem iterDouble_succ_eq_zNode (j : Line₂) (k : ℕ) :
    iterDouble (k + 1) (divisor (j, 0) 4) = iterDouble k (zNode j) := by
  have hdiv : divisor (j, 0) 4 = lineZ j := by
    simp only [divisor, show (4 : Fin 5).val = 4 from rfl, lineZ, lineX, yNode_eq_domain_node]
  rw [hdiv]
  induction k with
  | zero => simp [iterDouble, zNode]
  | succ k ih =>
    change iterDouble (k + 2) (lineZ j) = iterDouble (k + 1) (zNode j)
    rw [iterDouble, ih, iterDouble]

theorem v2Geometry_queryBasisMatch (j : Line₂) (t : Tail) :
    Payment.basisWeight v2Geometry.last (v2Geometry.nodes.z j) t =
      bitProdTable 6 (fun k => algebraMap F G (algebraMap M F (iterDouble (k.val + 1) (divisor (j, 0) 4)))) t := by
  have hq : Payment.basisWeight v2Geometry.last (v2Geometry.nodes.z j) t =
      (NpolyK G 6 t.val).eval (toG (zNode j)) := by
    have h := v2Geometry_queryWeight_eq (Payment.Statement.mk false 0 0 0 0 0 0 0 0 0 0 0) j t
    simpa [Payment.completeAir] using h
  rw [hq, NpolyK, eval_prod, bitProdTable]
  rw [← Fin.prod_univ_eq_prod_range
    (fun k => eval (toG (zNode j)) (if t.val.testBit k then Dpoly G k else 1)) 6]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hbit : t.val.testBit k.val = true ↔ (t.val / 2 ^ k.val) % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]; simp
  by_cases h : (t.val / 2 ^ k.val) % 2 = 1
  · have ht : t.val.testBit k.val = true := hbit.mpr h
    simp only [ht, h, ↓reduceIte]
    rw [dpoly_eval_toG_iterDouble, ← iterDouble_succ_eq_zNode]
    rfl
  · have ht : t.val.testBit k.val = false := by
      cases hc : t.val.testBit k.val with
      | false => rfl
      | true => exact (h (hbit.mp hc)).elim
    simp only [ht, h, ↓reduceIte, Bool.false_eq_true, eval_one]

private theorem dpoly_eval_iterate {K : Type} [Field K] (k : ℕ) (x : K) :
    (Dpoly K k).eval x = (fun y : K => 2 * y ^ 2 - 1)^[k] x := by
  induction k with
  | zero => simp [Dpoly]
  | succ k ih => rw [Dpoly_eval_succ, ih, Function.iterate_succ_apply']

theorem v2Geometry_circleBasisMatch (t : F) (i : IOP.Row) :
    Payment.oodWeight v2Geometry t i = v2Geometry.e (circleOodWeight t (Payment.number i).val) := by
  rcases i with ⟨m_idx, b⟩
  have hood := v2Geometry_oodWeight_eq t m_idx b
  dsimp only at hood
  rw [hood]
  unfold circleOodWeight
  have hnum : (Payment.number (m_idx, b)).val = 4 * (4 * m_idx.1.val + m_idx.2.val) + b.val := by
    simp [Payment.number, finProdFinEquiv]; omega
  set k := 4 * m_idx.1.val + m_idx.2.val
  set xF : F := (1 - t ^ 2) / (1 + t ^ 2)
  set yF : F := (2 * t) / (1 + t ^ 2)
  have hxG : eHom xF = (1 - eHom t ^ 2) / (1 + eHom t ^ 2) := by
    simp only [xF, map_div₀, map_sub, map_add, map_one, map_pow]
  have hyG : eHom yF = (2 * eHom t) / (1 + eHom t ^ 2) := by
    simp only [yF, map_div₀, map_mul, map_ofNat, map_add, map_one, map_pow]
  rw [← hxG, ← hyG]
  change laneFactor (eHom xF) (eHom yF) b *
      (NpolyK G 8 k).eval (2 * (eHom xF) ^ 2 - 1) =
    eHom (V2.ZK.Concrete.line xF ((Payment.number (m_idx, b)).val / 2) 9 *
      (if (Payment.number (m_idx, b)).val % 2 = 0 then 1 else yF))
  rw [map_mul, hnum]
  have hdiv2 : (4 * k + b.val) / 2 = 2 * k + b.val / 2 := by omega
  have hmod2 : (4 * k + b.val) % 2 = b.val % 2 := by omega
  rw [hdiv2, hmod2]
  have hline_split : V2.ZK.Concrete.line xF (2 * k + b.val / 2) 9 =
      (if (b.val / 2) % 2 = 1 then xF else 1) *
      V2.ZK.Concrete.line (2 * xF ^ 2 - 1) k 8 := by
    unfold V2.ZK.Concrete.line
    rw [Finset.prod_range_succ']
    simp only [Function.iterate_zero, id_eq]
    have hbit0 : (2 * k + b.val / 2).testBit 0 = decide ((b.val / 2) % 2 = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp [show (2 * k + b.val / 2) % 2 = (b.val / 2) % 2 by omega]
    rw [hbit0, mul_comm]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hbitj : (2 * k + b.val / 2).testBit (j + 1) = k.testBit j := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          pow_succ', ← Nat.div_div_eq_div_mul]
        have hb2 : b.val / 2 < 2 := by have := b.isLt; omega
        have hq : (2 * k + b.val / 2) / 2 = k := by omega
        rw [hq]
      rw [hbitj, Function.iterate_succ_apply]
  rw [hline_split, map_mul]
  have hlineG : eHom (V2.ZK.Concrete.line (2 * xF ^ 2 - 1) k 8) =
      (NpolyK G 8 k).eval (2 * (eHom xF) ^ 2 - 1) := by
    unfold V2.ZK.Concrete.line NpolyK
    rw [map_prod, eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hb : k.testBit j = true
    · simp only [hb, ↓reduceIte]
      rw [dpoly_eval_iterate]
      have hmap_iter : ∀ n (z : F),
          eHom ((fun y : F => 2 * y ^ 2 - 1)^[n] z) =
            (fun y : G => 2 * y ^ 2 - 1)^[n] (eHom z) := by
        intro n z
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
          simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]
      rw [hmap_iter]
      simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]
    · simp [hb]
  rw [hlineG]
  rcases b with ⟨v, hv⟩
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp [laneFactor] <;> ring

theorem v2Geometry_inv1_eq (j : Line₂) (V : Lane → G) (k : Lane) :
    v2Geometry.inv₁ j V k = lineInvMap j V k := by
  change inv₁Fun (toG (lineX j)) (toG (lineY j)) (toG (lineZ j)) V k = lineInvMap j V k
  have hlx : lineX j = divisor (j, 0) 2 := by
    simp only [divisor, show (2 : Fin 5).val = 2 from rfl, lineX, yNode_eq_domain_node]
  have hly : lineY j = divisor (j, 0) 3 := by
    simp only [divisor, show (3 : Fin 5).val = 3 from rfl, lineY, yNode_eq_domain_node]
  have hlz : lineZ j = divisor (j, 0) 4 := by
    simp only [divisor, show (4 : Fin 5).val = 4 from rfl, lineZ, lineX, yNode_eq_domain_node]
  have h4 : algebraMap F G (4 : F)⁻¹ = (4 : G)⁻¹ := by
    rw [map_inv₀, map_ofNat (algebraMap F G) 4]
  have hx : algebraMap F G (algebraMap M F (divisor (j, 0) 2)⁻¹) = (toG (lineX j))⁻¹ := by
    rw [hlx, map_inv₀, map_inv₀]; rfl
  have hy : algebraMap F G (algebraMap M F (divisor (j, 0) 3)⁻¹) = (toG (lineY j))⁻¹ := by
    rw [hly, map_inv₀, map_inv₀]; rfl
  have hz : algebraMap F G (algebraMap M F (divisor (j, 0) 4)⁻¹) = (toG (lineZ j))⁻¹ := by
    rw [hlz, map_inv₀, map_inv₀]; rfl
  rcases k with ⟨v, hv⟩
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp only [inv₁Fun, lineInvMap, h4, hx, hy, hz, div_eq_mul_inv, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide] <;> ring

theorem rawFoldPhi_eq_circleInvMap (u : Line₁) (B : Lane → G) (k : Lane) :
    rawFoldPhi u B k = circleInvMap u B k := by
  have hfx : (fibrePt u).1 = divisor u 0 := by
    simp only [divisor, Fin.val_zero, fibrePt_eq_factored]
  have hfy : (fibrePt u).2 = divisor u 1 := by
    simp only [divisor, Fin.val_one, fibrePt_eq_factored]
  have h4 : algebraMap F G (4 : F)⁻¹ = (4 : G)⁻¹ := by
    rw [map_inv₀, map_ofNat (algebraMap F G) 4]
  have hix : algebraMap F G (algebraMap M F (divisor u 0)⁻¹) = (toG (fibrePt u).1)⁻¹ := by
    rw [hfx, map_inv₀, map_inv₀]; rfl
  have hiy : algebraMap F G (algebraMap M F (divisor u 1)⁻¹) = (toG (fibrePt u).2)⁻¹ := by
    rw [hfy, map_inv₀, map_inv₀]; rfl
  rcases k with ⟨v, hv⟩
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp only [rawFoldPhi, circleInvMap, h4, hix, hiy, div_eq_mul_inv, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide] <;> ring

theorem v2ScaledLayout_U_eq_circleInvMap (T : Messages M F G) (leaves : Leaves Bytes)
    (w : Coins v2Geometry Record.excluded) (k : Lane) (u : Line₁) :
    IOP.U v2Geometry Record.excluded (scaledFill v2ScaledLayout T leaves) w k u =
      circleInvMap u (fun s => rawBword leaves w (u, s)) k :=
  (v2ScaledLayout_U_eq_raw_phi T leaves w k u).trans (rawFoldPhi_eq_circleInvMap u _ k)

/-! ### 4. Multilinear equality product `eqProd` and `cube_evaluate_eq_sum` -/

def eqProd {K : Type} [CommRing K] (r : ℕ → K) : ℕ → ℕ → K
  | 0, _ => 1
  | n + 1, i => eqProd r n i * (if i.testBit n then r n else 1 - r n)

theorem eqProd_map {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L)
    (r : ℕ → K) (n i : ℕ) :
    φ (eqProd r n i) = eqProd (fun k => φ (r k)) n i := by
  induction n with
  | zero => simp [eqProd]
  | succ n ih =>
    simp only [eqProd, map_mul, ih]
    split_ifs <;> simp

theorem eqProd_congr {K : Type} [CommRing K] {r₁ r₂ : ℕ → K} {n i₁ i₂ : ℕ}
    (hr : ∀ k < n, r₁ k = r₂ k) (hb : ∀ k < n, i₁.testBit k = i₂.testBit k) :
    eqProd r₁ n i₁ = eqProd r₂ n i₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [eqProd]
    rw [ih (fun k hk => hr k (by omega)) (fun k hk => hb k (by omega)),
        hb n (by omega), hr n (by omega)]

theorem eqProd_shift {K : Type} [CommRing K] (r : ℕ → K) (n j : ℕ) (b : Fin 2) :
    eqProd r (n + 1) (2 * j + b.val) =
      (if b.val = 1 then r 0 else 1 - r 0) * eqProd (fun k => r (k + 1)) n j := by
  induction n with
  | zero =>
    fin_cases b
    · simp [eqProd]
    · simp [eqProd]
  | succ n ih =>
    change eqProd r (n + 1) (2 * j + b.val) *
        (if (2 * j + b.val).testBit (n + 1) then r (n + 1) else 1 - r (n + 1)) = _
    rw [ih]
    have hbit : (2 * j + b.val).testBit (n + 1) = j.testBit n := by
      rw [Nat.testBit_succ, show (2 * j + b.val) / 2 = j by omega]
    rw [hbit]
    simp only [eqProd]
    ring

theorem cube_evaluate_eq_sum {K : Type} [Field K] :
    ∀ (n : ℕ) (u : Cube.Vector K n) (r : Fin n → K),
      Cube.evaluate n u r =
        ∑ i : Fin (2 ^ n), u i * eqProd (fun k => if h : k < n then r ⟨k, h⟩ else 0) n i.val
  | 0, u, r => by
    simp [Cube.evaluate, eqProd]
  | n + 1, u, r => by
    rw [Cube.evaluate, cube_evaluate_eq_sum n (Cube.lower u (r 0)) (Fin.tail r)]
    let e : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) := finProdFinEquiv
    rw [← Equiv.sum_comp e (fun i : Fin (2 ^ (n + 1)) =>
      u i * eqProd (fun k => if h : k < n + 1 then r ⟨k, h⟩ else 0) (n + 1) i.val),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.sum_univ_two]
    have hval0 : (e (j, (0 : Fin 2))).val = 2 * j.val + 0 := by
      change (0 : Fin 2).val + 2 * j.val = 2 * j.val + 0
      simp only [Fin.val_zero]; omega
    have hval1 : (e (j, (1 : Fin 2))).val = 2 * j.val + 1 := by
      change (1 : Fin 2).val + 2 * j.val = 2 * j.val + 1
      simp only [Fin.val_one]; omega
    have hshift0 := eqProd_shift (fun k => if h : k < n + 1 then r ⟨k, h⟩ else 0) n j.val 0
    have hshift1 := eqProd_shift (fun k => if h : k < n + 1 then r ⟨k, h⟩ else 0) n j.val 1
    simp only [Fin.val_zero, Fin.val_one] at hshift0 hshift1
    have htail : eqProd (fun k => if h : k + 1 < n + 1 then r ⟨k + 1, h⟩ else 0) n j.val =
        eqProd (fun k => if h : k < n then Fin.tail r ⟨k, h⟩ else 0) n j.val := by
      apply eqProd_congr
      · intro k hk
        simp only [hk, Nat.add_lt_add_iff_right, ↓reduceDIte, Fin.tail, Fin.succ]
      · intro _ _; rfl
    have hu0 : u (e (j, (0 : Fin 2))) = u (finProdFinEquiv (j, (0 : Fin 2))) := rfl
    have hu1 : u (e (j, (1 : Fin 2))) = u (finProdFinEquiv (j, (1 : Fin 2))) := rfl
    rw [hval0, hval1, hshift0, hshift1, htail, hu0, hu1]
    have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
    simp only [Cube.lower, Cube.sectionAt, Nat.zero_lt_succ, ↓reduceDIte, h0,
      show ¬(0 : ℕ) = 1 by decide, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring

theorem number_val_eq (t : Tail) (v u : Lane) :
    (Payment.number ((t, v), u)).val = 16 * t.val + 4 * v.val + u.val := by
  change u.val + 4 * (v.val + 4 * t.val) = 16 * t.val + 4 * v.val + u.val
  omega

end V2Model.Model5.Replay
