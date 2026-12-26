import iff.Pin5ParseNodes
import iff.Pin5AlgebraData

/-!
# Algebraic Bridge Core (`evalF`/`evalG`, Coins, Claims, `left = 0`, and `final_poly_ne_zero`)

Bridges the pure computable `FNat`/`GNat` arithmetic in `iff.Pin5AlgebraData` to the
abstract finite fields `(M, F, G)`, pins all Fiat-Shamir coins of `fixtureAttempt.w`
and message payloads of `fixtureClaim`/`fixtureScaled`, and proves:
- `fixture_distinct` (the 3 OOD points are pairwise distinct)
- `fixture_first`, `fixture_second` (fold polynomial boundary checks)
- `fixture_readG_claims_0` (`readG frozenClaimsBytes 0 = secondOut`)
- `fixture_check` (`left = 0` at all 21 queried fibres)
- `fixture_readG_claims_1` (`readG frozenClaimsBytes 1 = queryClaimOrd`)
- `final_poly_ne_zero` (the final polynomial of `ae8c6915` has no root in `M`, via the
  degree-62 `M[X]` Bézout witness `(bezoutU, bezoutV)`)
-/

namespace V2.Refine.Iff.Accepting
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff.Fixture
open Polynomial Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

local notation "mEx" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry
local notation "tM" => Pin3Wire.mapTrace frozenTrace
local notation "xM" => Pin3Wire.swapMagic proofBytes37

/-! ### 1. `evalF`, `evalG`, and ring homomorphism lemmas -/

def evalF (a : FNat) : F :=
  eval5 (a.1 : M) (a.2.1 : M) (a.2.2.1 : M) (a.2.2.2.1 : M) (a.2.2.2.2 : M)

def evalG (a : GNat) : G :=
  algebraMap F G (evalF a.1) + AdjoinRoot.root (quadratic F) * algebraMap F G (evalF a.2)

theorem pNat_eq_p : pNat = p := by unfold pNat p; decide

theorem cast_mod_pNat (n : ℕ) : ((n % pNat : ℕ) : M) = (n : M) := by
  rw [pNat_eq_p, ZMod.natCast_mod]

theorem cast_sub_pNat (a b : ℕ) : (((a + pNat - b % pNat) % pNat : ℕ) : M) = (a : M) - (b : M) := by
  have hb : b % pNat < pNat := Nat.mod_lt b (by unfold pNat; decide)
  have h1 : (((a + pNat - b % pNat : ℕ) : M)) + ((b % pNat : ℕ) : M) = (a : M) + (pNat : M) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), Nat.cast_add]
  have hp0 : (pNat : M) = 0 := by rw [pNat_eq_p]; exact ZMod.natCast_self p
  rw [cast_mod_pNat] at h1
  rw [cast_mod_pNat]
  rw [hp0, add_zero] at h1
  linear_combination h1

theorem evalF_fZero : evalF fZero = 0 := by
  simp [evalF, fZero, eval5]

theorem evalF_fOne : evalF fOne = 1 := by
  simp [evalF, fOne, eval5]

theorem evalF_fRoot : evalF fRoot = AdjoinRoot.root V2.Sound.quintic := by
  simp [evalF, fRoot, eval5]

theorem evalF_fOfM (x : ℕ) : evalF (fOfM x) = algebraMap M F (x : M) := by
  simp [evalF, fOfM, eval5, cast_mod_pNat]

theorem evalF_fAdd (a b : FNat) : evalF (fAdd a b) = evalF a + evalF b := by
  simp only [evalF, fAdd, cast_mod_pNat, Nat.cast_add]
  exact eval5_add _ _ _ _ _ _ _ _ _ _

theorem evalF_fSub (a b : FNat) : evalF (fSub a b) = evalF a - evalF b := by
  simp only [evalF, fSub, cast_sub_pNat]
  exact eval5_sub _ _ _ _ _ _ _ _ _ _

theorem evalF_fSmulM (s : ℕ) (a : FNat) : evalF (fSmulM s a) = algebraMap M F (s : M) * evalF a := by
  simp only [evalF, fSmulM, cast_mod_pNat, Nat.cast_mul, eval5, map_mul]
  ring

theorem evalF_fMul (a b : FNat) : evalF (fMul a b) = evalF a * evalF b := by
  rcases a with ⟨a0, a1, a2, a3, a4⟩
  rcases b with ⟨b0, b1, b2, b3, b4⟩
  have h5 : (AdjoinRoot.root V2.Sound.quintic) ^ 5 = AdjoinRoot.root V2.Sound.quintic + 6 := root5
  simp only [evalF, fMul, eval5, cast_mod_pNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    map_add, map_mul, map_ofNat]
  linear_combination
    (algebraMap M F a1 * algebraMap M F b4 + algebraMap M F a2 * algebraMap M F b3 +
      algebraMap M F a3 * algebraMap M F b2 + algebraMap M F a4 * algebraMap M F b1 +
      (algebraMap M F a2 * algebraMap M F b4 + algebraMap M F a3 * algebraMap M F b3 +
        algebraMap M F a4 * algebraMap M F b2) * AdjoinRoot.root V2.Sound.quintic +
      (algebraMap M F a3 * algebraMap M F b4 + algebraMap M F a4 * algebraMap M F b3) *
        (AdjoinRoot.root V2.Sound.quintic) ^ 2 +
      (algebraMap M F a4 * algebraMap M F b4) * (AdjoinRoot.root V2.Sound.quintic) ^ 3) * (-h5)

theorem evalF_fPow5 (a : FNat) : evalF (fPow5 a) = (evalF a) ^ 5 := by
  simp only [fPow5, evalF_fMul]; ring

theorem evalF_fPow (a : FNat) (n : ℕ) : evalF (fPow a n) = (evalF a) ^ n := by
  induction n with
  | zero => exact evalF_fOne
  | succ n ih => simp only [fPow, evalF_fMul, ih, pow_succ]

theorem evalG_gZero : evalG gZero = 0 := by
  simp [evalG, gZero, evalF_fZero]

theorem evalG_gOne : evalG gOne = 1 := by
  simp [evalG, gOne, evalF_fOne, evalF_fZero]

theorem evalG_gOfF (a : FNat) : evalG (gOfF a) = algebraMap F G (evalF a) := by
  simp [evalG, gOfF, evalF_fZero]

theorem evalG_gOfM (x : ℕ) : evalG (gOfM x) = toG (x : M) := by
  simp only [evalG, gOfM, evalF_fOfM, evalF_fZero, map_zero, mul_zero, add_zero]; rfl

theorem evalG_gAdd (a b : GNat) : evalG (gAdd a b) = evalG a + evalG b := by
  simp only [evalG, gAdd, evalF_fAdd, map_add]; ring

theorem evalG_gSub (a b : GNat) : evalG (gSub a b) = evalG a - evalG b := by
  simp only [evalG, gSub, evalF_fSub, map_sub]; ring

theorem evalG_gSmulM (s : ℕ) (a : GNat) : evalG (gSmulM s a) = toG (s : M) * evalG a := by
  simp only [evalG, gSmulM, evalF_fSmulM, map_mul]
  change toG (s : M) * algebraMap F G (evalF a.1) +
      AdjoinRoot.root (quadratic F) * (toG (s : M) * algebraMap F G (evalF a.2)) = _
  ring

theorem evalG_gMul (a b : GNat) : evalG (gMul a b) = evalG a * evalG b := by
  have h2 : (AdjoinRoot.root (quadratic F)) ^ 2 = -1 := root2
  simp only [evalG, gMul, evalF_fSub, evalF_fAdd, evalF_fMul, map_sub, map_add, map_mul]
  linear_combination (algebraMap F G (evalF a.2) * algebraMap F G (evalF b.2)) * (-h2)

theorem evalG_gMulF (s : FNat) (a : GNat) : evalG (gMulF s a) = algebraMap F G (evalF s) * evalG a := by
  simp only [evalG, gMulF, evalF_fMul, map_mul]; ring

theorem inv4Nat_cast_M : (inv4Nat : M) = (4 : M)⁻¹ := by
  have h4 : (4 : M) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero] at hv
    have : (4 : M).val = 4 := by unfold M p; decide
    omega
  apply mul_right_cancel₀ h4
  rw [inv_mul_cancel₀ h4]
  have hm : ((inv4Nat * 4) % p : ℕ) = 1 := by unfold inv4Nat p; decide
  rw [← Nat.cast_ofNat, ← Nat.cast_mul, ← ZMod.natCast_mod, hm, Nat.cast_one]

theorem evalG_gSmulM_inv4 (a : GNat) : evalG (gSmulM inv4Nat a) = evalG a / 4 := by
  rw [evalG_gSmulM, inv4Nat_cast_M, map_inv₀, map_ofNat, div_eq_inv_mul]

theorem evalF_evalPolyFNat_cons (c : FNat) (cs : List FNat) (x : FNat) :
    evalF (evalPolyFNat (c :: cs) x) = evalF c + evalF (evalPolyFNat cs x) * evalF x := by
  simp only [evalPolyFNat, List.foldr_cons, evalF_fAdd, evalF_fMul]; ring

theorem evalG_evalPolyGNat_cons (c : GNat) (cs : List GNat) (x : GNat) :
    evalG (evalPolyGNat (c :: cs) x) = evalG c + evalG (evalPolyGNat cs x) * evalG x := by
  simp only [evalPolyGNat, List.foldr_cons, evalG_gAdd, evalG_gMul]; ring

theorem evalF_evalPolyFNat (cs : List FNat) (x : FNat) :
    evalF (evalPolyFNat cs x) = ∑ i : Fin cs.length, evalF (cs.getD i.val fZero) * (evalF x) ^ i.val := by
  induction cs with
  | nil => simp [evalPolyFNat, evalF_fZero]
  | cons c cs ih =>
    rw [evalF_evalPolyFNat_cons, ih, List.length_cons, Fin.sum_univ_succ]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one,
      pow_succ, Finset.sum_mul, mul_assoc]

theorem evalG_evalPolyGNat (cs : List GNat) (x : GNat) :
    evalG (evalPolyGNat cs x) = ∑ i : Fin cs.length, evalG (cs.getD i.val gZero) * (evalG x) ^ i.val := by
  induction cs with
  | nil => simp [evalPolyGNat, evalG_gZero]
  | cons c cs ih =>
    rw [evalG_evalPolyGNat_cons, ih, List.length_cons, Fin.sum_univ_succ]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one,
      pow_succ, Finset.sum_mul, mul_assoc]

theorem evalF_ofFn_eq (n : ℕ) (f : Fin n → FNat) (x : FNat) :
    (ofFn n (fun i => evalF (f i))).eval (evalF x) =
      evalF (evalPolyFNat (List.ofFn f) x) := by
  rw [evalF_evalPolyFNat, ofFn_eq_sum_monomial, eval_finsetSum,
    Fin.sum_univ_eq_sum_range (fun i => evalF ((List.ofFn f).getD i fZero) * (evalF x) ^ i) (List.ofFn f).length,
    List.length_ofFn]
  have h1 : (∑ i : Fin n, eval (evalF x) (monomial i.val (evalF (f i)))) =
      ∑ i ∈ Finset.range n, if h : i < n then eval (evalF x) (monomial i (evalF (f ⟨i, h⟩))) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  rw [h1]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < n := Finset.mem_range.mp hi
  simp only [dif_pos hlt, eval_monomial, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt,
    ↓reduceDIte, Option.getD_some]

theorem evalG_ofFn_eq (n : ℕ) (f : Fin n → GNat) (x : GNat) :
    (ofFn n (fun i => evalG (f i))).eval (evalG x) =
      evalG (evalPolyGNat (List.ofFn f) x) := by
  rw [evalG_evalPolyGNat, ofFn_eq_sum_monomial, eval_finsetSum,
    Fin.sum_univ_eq_sum_range (fun i => evalG ((List.ofFn f).getD i gZero) * (evalG x) ^ i) (List.ofFn f).length,
    List.length_ofFn]
  have h1 : (∑ i : Fin n, eval (evalG x) (monomial i.val (evalG (f i)))) =
      ∑ i ∈ Finset.range n, if h : i < n then eval (evalG x) (monomial i (evalG (f ⟨i, h⟩))) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  rw [h1]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < n := Finset.mem_range.mp hi
  simp only [dif_pos hlt, eval_monomial, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt,
    ↓reduceDIte, Option.getD_some]

theorem list_ofFn_eq_map_range {α : Type} (n : ℕ) (f : ℕ → α) :
    List.ofFn (fun i : Fin n => f i.val) = (List.range n).map f := by
  apply List.ext_getElem
  · simp
  · intro i hi _; simp

theorem evalF_quinticBasis_symm (a : FNat) :
    Payload.quinticBasis.symm (fun k : Fin 5 => match k.val with
      | 0 => (a.1 : M) | 1 => (a.2.1 : M) | 2 => (a.2.2.1 : M)
      | 3 => (a.2.2.2.1 : M) | _ => (a.2.2.2.2 : M)) = evalF a := by
  rw [basis5]; rfl

theorem evalF_inj_of_lt {a b : FNat}
    (ha : a.1 < pNat ∧ a.2.1 < pNat ∧ a.2.2.1 < pNat ∧ a.2.2.2.1 < pNat ∧ a.2.2.2.2 < pNat)
    (hb : b.1 < pNat ∧ b.2.1 < pNat ∧ b.2.2.1 < pNat ∧ b.2.2.2.1 < pNat ∧ b.2.2.2.2 < pNat)
    (heq : evalF a = evalF b) : a = b := by
  rw [← evalF_quinticBasis_symm a, ← evalF_quinticBasis_symm b] at heq
  have hf := Payload.quinticBasis.symm.injective heq
  have hcast : ∀ x y : ℕ, x < pNat → y < pNat → (x : M) = (y : M) → x = y := by
    intro x y hx hy h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (pNat_eq_p ▸ hx),
      Nat.mod_eq_of_lt (pNat_eq_p ▸ hy)] at hv
    exact hv
  have h0 := hcast _ _ ha.1 hb.1 (congrFun hf 0)
  have h1 := hcast _ _ ha.2.1 hb.2.1 (congrFun hf 1)
  have h2 := hcast _ _ ha.2.2.1 hb.2.2.1 (congrFun hf 2)
  have h3 := hcast _ _ ha.2.2.2.1 hb.2.2.2.1 (congrFun hf 3)
  have h4 := hcast _ _ ha.2.2.2.2 hb.2.2.2.2 (congrFun hf 4)
  rcases a with ⟨a0, a1, a2, a3, a4⟩; rcases b with ⟨b0, b1, b2, b3, b4⟩
  dsimp only at h0 h1 h2 h3 h4; subst h0 h1 h2 h3 h4; rfl

theorem evalF_reduceFNat (d : Digest) : RO.reduce bF d = evalF (reduceFNat d.val) := by
  rw [reduce_basis]; unfold RO.reduce sampleBasis
  simp only [Equiv.trans_apply]
  have hp : p = pNat := pNat_eq_p.symm
  let digs : Fin 5 → Fin p := fun k =>
    ⟨(d.val / p ^ k.val) % p, Nat.mod_lt _ (by unfold p; decide)⟩
  have hdig : finFunctionFinEquiv.symm ⟨d.val % p ^ 5, Nat.mod_lt _ (by unfold p; decide)⟩ = digs := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    rw [finFunctionFinEquiv_apply, Fin.sum_univ_five]
    simp only [digs, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, Nat.div_one, mul_one, pow_one]
    change d.val % p ^ 5 =
      d.val % p + (d.val / p) % p * p + (d.val / p ^ 2) % p * p ^ 2 +
      (d.val / p ^ 3) % p * p ^ 3 + (d.val / p ^ 4) % p * p ^ 4
    have hstep (n k : ℕ) : n % p ^ (k + 1) = n % p ^ k + (n / p ^ k) % p * p ^ k := by
      have h1 := Nat.div_add_mod (n % p ^ (k + 1)) (p ^ k)
      have h2 : n % p ^ (k + 1) % p ^ k = n % p ^ k := by
        rw [pow_succ, Nat.mod_mul_right_mod]
      have h3 : n % p ^ (k + 1) / p ^ k = (n / p ^ k) % p := by
        rw [pow_succ, Nat.mod_mul_right_div_self]
      rw [h2, h3] at h1
      calc n % p ^ (k + 1) = p ^ k * (n / p ^ k % p) + n % p ^ k := h1.symm
        _ = n % p ^ k + (n / p ^ k % p) * p ^ k := by rw [add_comm, mul_comm]
    rw [hstep d.val 4, hstep d.val 3, hstep d.val 2, hstep d.val 1, pow_one]
  rw [hdig, basis5]
  have hfin (k : Fin 5) : (ZMod.finEquiv p) (digs k) = (((d.val / pNat ^ k.val) % pNat : ℕ) : M) := by
    apply ZMod.val_injective
    have hlt : d.val / p ^ k.val % p < p := (digs k).isLt
    change (digs k).val = ZMod.val _
    rw [← hp, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hd0 : d.val / pNat ^ (0 : Fin 5).val = d.val := by simp
  have hd1 : d.val / pNat ^ (1 : Fin 5).val = d.val / pNat := by simp
  have hd2 : d.val / pNat ^ (2 : Fin 5).val = d.val / pNat / pNat := by
    change d.val / pNat ^ 2 = _; rw [show pNat ^ 2 = pNat * pNat by ring, ← Nat.div_div_eq_div_mul]
  have hd3 : d.val / pNat ^ (3 : Fin 5).val = d.val / pNat / pNat / pNat := by
    change d.val / pNat ^ 3 = _
    rw [show pNat ^ 3 = pNat * pNat * pNat by ring, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have hd4 : d.val / pNat ^ (4 : Fin 5).val = d.val / pNat / pNat / pNat / pNat := by
    change d.val / pNat ^ 4 = _
    rw [show pNat ^ 4 = pNat * pNat * pNat * pNat by ring,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  change eval5 ((ZMod.finEquiv p) (digs 0)) ((ZMod.finEquiv p) (digs 1))
    ((ZMod.finEquiv p) (digs 2)) ((ZMod.finEquiv p) (digs 3)) ((ZMod.finEquiv p) (digs 4)) =
    eval5 (((d.val % pNat : ℕ) : M)) (((d.val / pNat % pNat : ℕ) : M))
      (((d.val / pNat / pNat % pNat : ℕ) : M)) (((d.val / pNat / pNat / pNat % pNat : ℕ) : M))
      (((d.val / pNat / pNat / pNat / pNat % pNat : ℕ) : M))
  rw [hfin 0, hfin 1, hfin 2, hfin 3, hfin 4, hd0, hd1, hd2, hd3, hd4]

theorem evalG_batchGNat (aff : Fin 29 → GNat) (vals : Fin 30 → GNat) :
    batch (fun j : Fin 29 => evalG (aff j)) (fun c : Fin 30 => evalG (vals c)) =
      evalG (batchGNat (List.ofFn aff) (List.ofFn vals)) := by
  have htail : List.ofFn vals = vals 0 :: List.ofFn (fun j : Fin 29 => vals j.succ) := by
    rw [List.ofFn_succ]
  rw [htail, batchGNat]
  have hfold : ∀ (l : List (GNat × GNat)) (acc : GNat),
      evalG (l.foldl (fun a p => gAdd a (gMul p.1 p.2)) acc) =
        evalG acc + (l.map (fun p => evalG p.1 * evalG p.2)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p l ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalG_gAdd, evalG_gMul]
      ring
  rw [hfold]
  have hzip : ((List.ofFn aff).zip (List.ofFn (fun j : Fin 29 => vals j.succ))).map
      (fun p => evalG p.1 * evalG p.2) =
      List.ofFn (fun j : Fin 29 => evalG (aff j) * evalG (vals j.succ)) := by
    apply List.ext_getElem
    · simp
    · intro i hi _; simp
  rw [hzip, List.sum_ofFn, batch]
  simp only [smul_eq_mul]

/-! ### 2. `encoded` word/field decoding lemmas -/

theorem word_encoded (n : ℕ) (f : ℕ → ℕ) (k : ℕ) (hk : 4 * k + 3 < n) :
    Payload.word (encoded n f) (4 * k) = f k % pNat := by
  unfold Payload.word encoded
  have h0 : 4 * k < n := by omega
  have h1 : 4 * k + 1 < n := by omega
  have h2 : 4 * k + 2 < n := by omega
  have h3 : 4 * k + 3 < n := by omega
  simp only [List.getElem?_ofFn, dif_pos h0, dif_pos h1, dif_pos h2, dif_pos h3, Option.getD_some]
  have hd0 : (4 * k) / 4 = k := by omega
  have hm0 : (4 * k) % 4 = 0 := by omega
  have hd1 : (4 * k + 1) / 4 = k := by omega
  have hm1 : (4 * k + 1) % 4 = 1 := by omega
  have hd2 : (4 * k + 2) / 4 = k := by omega
  have hm2 : (4 * k + 2) % 4 = 2 := by omega
  have hd3 : (4 * k + 3) / 4 = k := by omega
  have hm3 : (4 * k + 3) % 4 = 3 := by omega
  simp only [hd0, hm0, hd1, hm1, hd2, hm2, hd3, hm3]
  set v := f k % pNat
  have hv : v < 4294967296 := lt_trans (Nat.mod_lt _ (by unfold pNat; decide)) (by unfold pNat; decide)
  have htoNat : ∀ x : ℕ, x.toUInt8.toNat = x % 256 := fun x => by simp [Nat.toUInt8]
  simp only [htoNat, Nat.shiftRight_eq_div_pow]
  omega

theorem readF_encoded (n : ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : 20 * i + 19 < n) :
    readF (encoded n f) i = evalF (readFNat f i) := by
  unfold readF
  rw [basis5]
  unfold evalF readFNat
  have hw (k : Fin 5) : Payload.word (encoded n f) (20 * i + 4 * k.val) = f (5 * i + k.val) % pNat := by
    rw [show 20 * i + 4 * k.val = 4 * (5 * i + k.val) by omega]
    exact word_encoded n f (5 * i + k.val) (by omega)
  rw [hw 0, hw 1, hw 2, hw 3, hw 4]; rfl

theorem readG_encoded (n : ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : 40 * i + 39 < n) :
    readG (encoded n f) i = evalG (readGNat f i) := by
  unfold readG
  rw [basis2, basis5, basis5]
  unfold evalG readGNat evalF readFNat
  have hw (j : Fin 2) (k : Fin 5) :
      Payload.word (encoded n f) (40 * i + 20 * j.val + 4 * k.val) = f (10 * i + 5 * j.val + k.val) % pNat := by
    rw [show 40 * i + 20 * j.val + 4 * k.val = 4 * (10 * i + 5 * j.val + k.val) by omega]
    exact word_encoded n f (10 * i + 5 * j.val + k.val) (by omega)
  rw [hw 0 0, hw 0 1, hw 0 2, hw 0 3, hw 0 4, hw 1 0, hw 1 1, hw 1 2, hw 1 3, hw 1 4]
  have h10 : 5 * (2 * i) = 10 * i := by omega
  have h10b : 5 * (2 * i + 1) = 10 * i + 5 := by omega
  simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.add_zero, Nat.mul_one, h10, h10b]; rfl

theorem frozenClaimsBytes_eq_encoded :
    frozenClaimsBytes = encoded 80 claimsWordAt := by
  unfold frozenClaimsBytes encoded claimsWordAt
  rfl

theorem readG_claims_0_val : readG frozenClaimsBytes 0 = evalG claim0Nat := by
  rw [frozenClaimsBytes_eq_encoded, readG_encoded 80 claimsWordAt 0 (by decide), claims_match_bytes.1]

theorem readG_claims_1_val : readG frozenClaimsBytes 1 = evalG claim1Nat := by
  rw [frozenClaimsBytes_eq_encoded, readG_encoded 80 claimsWordAt 1 (by decide), claims_match_bytes.2]

/-! ### 3. Pinning every Fiat-Shamir coin of `fixtureAttempt.w` -/

private theorem lookup_tag2' (i : Fin 1263) (ht : specTag i.val = 2) :
    (tM).lookup (octets (frozenDigest (specA i.val)) ++ [1]) = some (frozenDigest i.val) := by
  have h := mapTrace_lookup_eq i
  rwa [mappedKey, keyOfSpec_2 ht] at h

private theorem lookup_tag3' (i : Fin 1263) (ht : specTag i.val = 3) :
    (tM).lookup (octets (frozenDigest (specA i.val)) ++ [1, (specB i.val).toUInt8]) = some (frozenDigest i.val) := by
  have h := mapTrace_lookup_eq i
  rwa [mappedKey, keyOfSpec_3 ht] at h

private theorem lookup_tag4' (i : Fin 1263) (ht : specTag i.val = 4) :
    (tM).lookup (octets (frozenDigest (specA i.val)) ++ [1, (specB i.val).toUInt8, (specC i.val).toUInt8]) =
      some (frozenDigest i.val) := by
  have h := mapTrace_lookup_eq i
  rwa [mappedKey, keyOfSpec_4 ht] at h

private theorem absorbed_row' {r : ℕ} (hr : r ∈ parseRowIds) :
    absorbed tM (script txRecorded) r = frozenDigest (rowPosNat r) := by
  unfold absorbed absorbPos
  obtain ⟨hpos, _, hlt⟩ := script_row hr
  rw [hpos, output_tM]
  dsimp only
  rw [Nat.mod_eq_of_lt hlt]

private theorem sq1_rows_ok :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
      17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 31, 35, 49, 50, 51, 52, 53, 54, 55] : List ℕ).all
      (fun r => decide (rowPosNat r + 1 < 1263 ∧ specTag (rowPosNat r + 1) = 2 ∧
        specA (rowPosNat r + 1) = rowPosNat r)) = true := by decide

private theorem probe_sq1_row {r : ℕ}
    (hr : r ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
      17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 31, 35, 49, 50, 51, 52, 53, 54, 55] : List ℕ))
    (hr_mem : r ∈ parseRowIds)
    {i : Test} (k : Fin (v2 bF i).count) (j : Fin (width i))
    (hstage : (stageOf r).1 = i) (hpos : position r [1] 0 = some (k.val, j.val)) :
    probe bF tM (startPos (script txRecorded) r) i k j = some (frozenDigest (rowPosNat r + 1)) := by
  obtain ⟨hlt, htag, hA⟩ := of_decide_eq_true (List.all_eq_true.mp sq1_rows_ok r hr)
  have hmem_rows : r ∈ Sequential.rows := hr_mem
  obtain ⟨ho, _⟩ := row_origin frozenTrace_ordered txRecorded fixture_parseProof_some hmem_rows
  rw [absorbed_row' hr_mem] at ho
  have hlu := lookup_tag2' ⟨rowPosNat r + 1, hlt⟩ htag
  rw [hA] at hlu
  exact OnlineProof.read_at frozenTrace_ordered frozenTrace_uncontested (at_first ho) (by decide)
    (tail := []) (by decide) (addr_eq bF k j hstage hpos) hlu

private theorem evalF_sq1Nat {r : ℕ} (hlt : rowPosNat r + 1 < 1263) :
    RO.reduce bF (frozenDigest (rowPosNat r + 1)) = evalF (sq1Nat r) := by
  rw [evalF_reduceFNat, frozenDigest_val ⟨rowPosNat r + 1, hlt⟩]; rfl

private theorem startPos_eq_script0 {r : ℕ} (h : r ≤ 3 ∨ (5 ≤ r ∧ r ≤ 14) ∨ r ∈ [4, 15, 16, 27, 30, 31, 32, 33, 34, 35, 49]) :
    startPos (script txRecorded) r = (script txRecorded (stageOf r).1 0).pos := by
  unfold startPos
  rcases h with h1 | h2 | h3
  · rw [ite_eq_left h1]
    have hs : (stageOf r).1 = .copy := by interval_cases r <;> rfl
    rw [hs]
  · rw [ite_eq_right (by omega), ite_eq_left h2]
    have hs : (stageOf r).1 = .equality := by
      have : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hs]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem w_copy_eq :
    (fixtureAttempt.w .copy : (F × F) × (F × F)) =
      ((evalF wCopy00, evalF wCopy01), (evalF wCopy10, evalF wCopy11)) := by
  have hexec := Online.execution bF v2Geometry pack₀ tM txRecorded fixture_success fixtureLeaves
  have hst := hexec.groups .copy (by decide) (by decide)
  change ∀ k : Fin 4, ∃ y, probe bF tM (script txRecorded .copy 0).pos .copy k (0 : Fin 1) = some y ∧
      RO.reduce bF y = (OnlineProof.copyEquiv.symm (fixtureAttempt.w .copy)) k at hst
  have hget : ∀ (k : Fin 4), (OnlineProof.copyEquiv.symm (fixtureAttempt.w .copy)) k = evalF (sq1Nat k.val) := by
    intro k
    obtain ⟨y, hy, hred⟩ := hst k
    have hpr : probe bF tM (script txRecorded .copy 0).pos .copy k (0 : Fin 1) = some (frozenDigest (rowPosNat k.val + 1)) := by
      have hsp : startPos (script txRecorded) k.val = (script txRecorded .copy 0).pos := by
        fin_cases k <;> rfl
      rw [← hsp]
      exact probe_sq1_row (by fin_cases k <;> decide) (by fin_cases k <;> decide) (i := .copy) k (0 : Fin 1)
        (by fin_cases k <;> rfl) (by fin_cases k <;> rfl)
    rw [hpr, Option.some.injEq] at hy; subst hy
    rw [← hred]
    exact evalF_sq1Nat (by fin_cases k <;> decide)
  have heq : (fixtureAttempt.w .copy : (F × F) × F × F) =
      ((OnlineProof.copyEquiv.symm (fixtureAttempt.w .copy) 0,
        OnlineProof.copyEquiv.symm (fixtureAttempt.w .copy) 1),
       OnlineProof.copyEquiv.symm (fixtureAttempt.w .copy) 2,
       OnlineProof.copyEquiv.symm (fixtureAttempt.w .copy) 3) :=
    (OnlineProof.copyEquiv.apply_symm_apply (fixtureAttempt.w .copy)).symm
  rw [heq, hget 0, hget 1, hget 2, hget 3, wCoins_scalar_match_trace.1, wCoins_scalar_match_trace.2.1,
    wCoins_scalar_match_trace.2.2.1, wCoins_scalar_match_trace.2.2.2.1]; rfl

theorem w_theta_eq : (fixtureAttempt.w .theta : F) = evalF wThetaNat := by
  have hexec := Online.execution bF v2Geometry pack₀ tM txRecorded fixture_success fixtureLeaves
  have hst := hexec.groups .theta (by decide) (by decide)
  obtain ⟨y, hy, hred⟩ := hst (0 : Fin 1)
  dsimp only [Online.attempt] at hy
  have hpr := probe_sq1_row (r := 4) (by decide) (by decide) (i := .theta) (0 : Fin 1) (0 : Fin 1) rfl rfl
  change probe bF tM (script txRecorded .theta 0).pos .theta (0 : Fin 1) (0 : Fin 1) = _ at hpr
  rw [hpr, Option.some.injEq] at hy; subst hy
  rw [wCoins_scalar_match_trace.2.2.2.2.1, ← evalF_sq1Nat (r := 4) (by decide)]; exact hred.symm

theorem w_eq_eq (j : Fin 10) : (fixtureAttempt.w .equality : Fin 10 → F) j = evalF (wEqNat j.val) := by
  have hexec := Online.execution bF v2Geometry pack₀ tM txRecorded fixture_success fixtureLeaves
  have hst := hexec.groups .equality (by decide) (by decide)
  obtain ⟨y, hy, hred⟩ := hst j
  dsimp only [Online.attempt] at hy
  have hpr := probe_sq1_row (r := 5 + j.val) (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    (i := .equality) j (0 : Fin 1) (by fin_cases j <;> rfl) (by fin_cases j <;> rfl)
  have hsp : startPos (script txRecorded) (5 + j.val) = (script txRecorded .equality 0).pos := by
    fin_cases j <;> rfl
  rw [hsp] at hpr
  rw [hpr, Option.some.injEq] at hy; subst hy
  have hm := of_decide_eq_true (List.all_eq_true.mp wCoins_scalar_match_trace.2.2.2.2.2.1 j.val (List.mem_range.mpr j.isLt))
  rw [hm, ← evalF_sq1Nat (r := 5 + j.val) (by fin_cases j <;> decide)]; exact hred.symm

theorem w_mu_eq : (fixtureAttempt.w .mu : F) = evalF wMuNat := by
  have hexec := Online.execution bF v2Geometry pack₀ tM txRecorded fixture_success fixtureLeaves
  have hst := hexec.groups .mu (by decide) (by decide)
  obtain ⟨y, hy, hred⟩ := hst (0 : Fin 1)
  dsimp only [Online.attempt] at hy
  have hpr := probe_sq1_row (r := 15) (by decide) (by decide) (i := .mu) (0 : Fin 1) (0 : Fin 1) rfl rfl
  change probe bF tM (script txRecorded .mu 0).pos .mu (0 : Fin 1) (0 : Fin 1) = _ at hpr
  rw [hpr, Option.some.injEq] at hy; subst hy
  rw [wCoins_scalar_match_trace.2.2.2.2.2.2.1, ← evalF_sq1Nat (r := 15) (by decide)]; exact hred.symm

theorem w_eta_eq : (fixtureAttempt.w .eta : F) = evalF wEtaNat := by
  have hexec := Online.execution bF v2Geometry pack₀ tM txRecorded fixture_success fixtureLeaves
  have hst := hexec.groups .eta (by decide) (by decide)
  obtain ⟨y, hy, hred⟩ := hst (0 : Fin 1)
  dsimp only [Online.attempt] at hy
  have hpr := probe_sq1_row (r := 16) (by decide) (by decide) (i := .eta) (0 : Fin 1) (0 : Fin 1) rfl rfl
  change probe bF tM (script txRecorded .eta 0).pos .eta (0 : Fin 1) (0 : Fin 1) = _ at hpr
  rw [hpr, Option.some.injEq] at hy; subst hy
  rw [wCoins_scalar_match_trace.2.2.2.2.2.2.2.1, ← evalF_sq1Nat (r := 16) (by decide)]; exact hred.symm

theorem w_masked_eq (j : Fin 10) : (fixtureAttempt.w .masked : Fin 10 → F) j = evalF (wMaskedNat j.val) := by
  have hexec := Online.execution bF v2Geometry pack₀ tM txRecorded fixture_success fixtureLeaves
  obtain ⟨y, hy, hred⟩ := hexec.semanticWords j
  dsimp only [Online.attempt] at hy
  have hpr := probe_sq1_row (r := 17 + j.val) (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    (i := .masked) j (0 : Fin 1) (by fin_cases j <;> rfl) (by fin_cases j <;> rfl)
  have hsp : startPos (script txRecorded) (17 + j.val) = (script txRecorded .masked j.val).pos := by
    fin_cases j <;> rfl
  rw [hsp] at hpr
  rw [hpr, Option.some.injEq] at hy; subst hy
  have hm := of_decide_eq_true (List.all_eq_true.mp wCoins_scalar_match_trace.2.2.2.2.2.2.2.2.1 j.val (List.mem_range.mpr j.isLt))
  rw [hm, ← evalF_sq1Nat (r := 17 + j.val) (by fin_cases j <;> decide)]; exact hred.symm

private theorem outside_step {X Y : Type} (s : Finset Y) (g : X → Y) (n : ℕ)
    (f : Fin (n + 1) → Option X) (u : X) (a : Outside s)
    (hf0 : f 0 = some u) (hno : g u ∉ s) (hok : Partial.outside s g (n + 1) f = some a) :
    a.val = g u := by
  unfold Partial.outside at hok
  simp only [hf0, bind, Option.bind_some, hno, ↓reduceDIte, Option.some.injEq] at hok
  exact congrArg Subtype.val hok.symm

theorem w_ood_eq :
    points v2Geometry mEx fixtureAttempt.w = (evalF (wOodNat 0), evalF (wOodNat 1), evalF (wOodNat 2)) := by
  have hexec := Online.execution bF v2Geometry pack₀ tM txRecorded fixture_success fixtureLeaves
  have hst := hexec.groups .ood (by decide) (by decide)
  let wo : Triple (Outside mEx) := fixtureAttempt.w .ood
  change ∀ k : Fin 3, Partial.outside mEx (RO.reduce bF) 16
      (probe bF tM (script txRecorded .ood 0).pos .ood k) =
      some ((OnlineProof.oodEquiv.symm wo) k) at hst
  have hval : ∀ k : Fin 3, ((OnlineProof.oodEquiv.symm wo) k).val = evalF (wOodNat k.val) := by
    intro k
    have hk := hst k
    have hpr := retry_slots frozenTrace_ordered frozenTrace_uncontested fixture_parseProof_some k 0 (Nat.zero_le _)
    rw [absorbed_row' (r := 27) (by decide)] at hpr
    have hlu : retryWord tM (frozenDigest (rowPosNat 27)) k 0 = some (frozenDigest (rowPosNat 27 + 1 + k.val)) := by
      unfold retryWord
      fin_cases k
      · have h := lookup_tag4' ⟨83, by decide⟩ (by decide); dsimp only at h
        rw [show specA 83 = rowPosNat 27 by decide, show specB 83 = 0 by decide, show specC 83 = 0 by decide] at h
        exact h
      · have h := lookup_tag4' ⟨84, by decide⟩ (by decide); dsimp only at h
        rw [show specA 84 = rowPosNat 27 by decide, show specB 84 = 1 by decide, show specC 84 = 0 by decide] at h
        exact h
      · have h := lookup_tag4' ⟨85, by decide⟩ (by decide); dsimp only at h
        rw [show specA 85 = rowPosNat 27 by decide, show specB 85 = 2 by decide, show specC 85 = 0 by decide] at h
        exact h
    rw [hlu] at hpr
    have hno : RO.reduce bF (frozenDigest (rowPosNat 27 + 1 + k.val)) ∉ mEx := by
      intro hmem
      have hv := fixture_stopsMinimal.valid.1 k 0 (Nat.zero_le _)
      rw [absorbed_row' (r := 27) (by decide), hlu] at hv
      obtain ⟨d, hd, hnd⟩ := hv
      rw [Option.some.injEq] at hd; subst hd
      exact Nat.not_lt_zero _ (hnd.mp hmem)
    have h1 := outside_step mEx (RO.reduce bF) 15
      (probe bF tM (script txRecorded .ood 0).pos .ood k)
      (frozenDigest (rowPosNat 27 + 1 + k.val))
      ((OnlineProof.oodEquiv.symm wo) k) hpr hno hk
    rw [h1, evalF_reduceFNat, frozenDigest_val ⟨rowPosNat 27 + 1 + k.val, by fin_cases k <;> decide⟩]
    have hm := of_decide_eq_true (List.all_eq_true.mp wCoins_scalar_match_trace.2.2.2.2.2.2.2.2.2.1 k.val (List.mem_range.mpr k.isLt))
    rw [hm]
  have heq : wo = (OnlineProof.oodEquiv.symm wo 0, OnlineProof.oodEquiv.symm wo 1, OnlineProof.oodEquiv.symm wo 2) :=
    (OnlineProof.oodEquiv.apply_symm_apply wo).symm
  change (wo.1.val, wo.2.1.val, wo.2.2.val) = _
  rw [heq]; dsimp only
  rw [hval 0, hval 1, hval 2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]

theorem w_affine_eq (j : Fin 29) :
    (fixtureAttempt.w .affineBatch : Coeff G) j = evalG (wAffineNat j.val) := by
  have hexec := Online.execution bF v2Geometry pack₀ tM txRecorded fixture_success fixtureLeaves
  have hst := hexec.groups .affineBatch (by decide) (by decide)
  change ∀ k : Fin 58, ∃ y, probe bF tM (script txRecorded .affineBatch 0).pos .affineBatch k (0 : Fin 1) = some y ∧
      RO.reduce bF y = (OnlineProof.affineEquiv.symm (fixtureAttempt.w .affineBatch)) k at hst
  have hall30 : (List.range 29).all (fun i =>
      decide (rowPosNat 30 + 1 + 2 * i < 1263 ∧ rowPosNat 30 + 2 + 2 * i < 1263 ∧
        specTag (rowPosNat 30 + 1 + 2 * i) = 4 ∧ specA (rowPosNat 30 + 1 + 2 * i) = rowPosNat 30 ∧
        specB (rowPosNat 30 + 1 + 2 * i) = i + 1 ∧ specC (rowPosNat 30 + 1 + 2 * i) = 0 ∧
        specTag (rowPosNat 30 + 2 + 2 * i) = 4 ∧ specA (rowPosNat 30 + 2 + 2 * i) = rowPosNat 30 ∧
        specB (rowPosNat 30 + 2 + 2 * i) = i + 1 ∧ specC (rowPosNat 30 + 2 + 2 * i) = 1)) = true := by decide
  have hj := of_decide_eq_true (List.all_eq_true.mp hall30 j.val (List.mem_range.mpr j.isLt))
  obtain ⟨ho, _⟩ := row_origin frozenTrace_ordered txRecorded fixture_parseProof_some (r := 30) (by decide)
  rw [absorbed_row' (r := 30) (by decide)] at ho
  have hprobe_half : ∀ (b : Fin 2),
      probe bF tM (script txRecorded .affineBatch 0).pos .affineBatch (⟨2 * j.val + b.val, by have := j.isLt; have := b.isLt; omega⟩ : Fin 58) (0 : Fin 1) =
        some (frozenDigest (rowPosNat 30 + 1 + 2 * j.val + b.val)) := by
    intro b
    have hlu : (tM).lookup (octets (frozenDigest (rowPosNat 30)) ++ [1, (j.val + 1).toUInt8, b.val.toUInt8]) =
        some (frozenDigest (rowPosNat 30 + 1 + 2 * j.val + b.val)) := by
      fin_cases b
      · have h := lookup_tag4' ⟨rowPosNat 30 + 1 + 2 * j.val, hj.1⟩ hj.2.2.1
        dsimp only at h
        rw [hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1] at h; exact h
      · have h := lookup_tag4' ⟨rowPosNat 30 + 2 + 2 * j.val, hj.2.1⟩ hj.2.2.2.2.2.2.1
        dsimp only at h
        rw [hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2,
          show rowPosNat 30 + 2 + 2 * j.val = rowPosNat 30 + 1 + 2 * j.val + 1 by omega] at h
        exact h
    have hadr : position 30 [1, (j.val + 1).toUInt8, b.val.toUInt8] 0 = some (2 * j.val + b.val, 0) := by
      simp only [position, show ¬ (30 : ℕ) = 27 by decide, ↓reduceIte,
        UInt8.toNat_ofNat_of_lt' (show j.val + 1 < 256 by omega),
        UInt8.toNat_ofNat_of_lt' (show b.val < 256 by omega)]
      rw [ite_eq_left ⟨trivial, by omega, b.isLt⟩, Nat.add_sub_cancel]
    exact OnlineProof.read_at frozenTrace_ordered frozenTrace_uncontested (at_first ho) (by decide)
      (tail := [(j.val + 1).toUInt8, b.val.toUInt8]) (by simp)
      (addr_eq bF (i := .affineBatch) (⟨2 * j.val + b.val, by have := j.isLt; have := b.isLt; omega⟩ : Fin 58) (0 : Fin 1) rfl hadr) hlu
  obtain ⟨y0, hy0, hr0⟩ := hst ⟨2 * j.val, by have := j.isLt; omega⟩
  obtain ⟨y1, hy1, hr1⟩ := hst ⟨2 * j.val + 1, by have := j.isLt; omega⟩
  have hp0 := hprobe_half 0; simp only [Fin.val_zero, Nat.add_zero] at hp0
  have hp1 := hprobe_half 1; simp only [Fin.val_one] at hp1
  rw [hp0, Option.some.injEq] at hy0; subst hy0
  rw [hp1, Option.some.injEq] at hy1; subst hy1
  have heq : fixtureAttempt.w .affineBatch = OnlineProof.affineEquiv (OnlineProof.affineEquiv.symm (fixtureAttempt.w .affineBatch)) :=
    (OnlineProof.affineEquiv.apply_symm_apply _).symm
  rw [heq, affineEquiv_apply, ← hr0, ← hr1, evalF_reduceFNat, evalF_reduceFNat,
    frozenDigest_val ⟨rowPosNat 30 + 1 + 2 * j.val, hj.1⟩,
    show rowPosNat 30 + 1 + 2 * j.val + 1 = rowPosNat 30 + 2 + 2 * j.val by omega,
    frozenDigest_val ⟨rowPosNat 30 + 2 + 2 * j.val, hj.2.1⟩]
  have hm := of_decide_eq_true (List.all_eq_true.mp wCoins_affine_match_trace j.val (List.mem_range.mpr j.isLt))
  rw [hm]; rfl

theorem w_kappa_eq : (fixtureAttempt.w .kappa : F) = evalF wKappaNat := by
  have hexec := Online.execution bF v2Geometry pack₀ tM txRecorded fixture_success fixtureLeaves
  have hst := hexec.groups .kappa (by decide) (by decide)
  obtain ⟨y, hy, hred⟩ := hst (0 : Fin 1)
  dsimp only [Online.attempt] at hy
  have hpr := probe_sq1_row (r := 31) (by decide) (by decide) (i := .kappa) (0 : Fin 1) (0 : Fin 1) rfl rfl
  change probe bF tM (script txRecorded .kappa 0).pos .kappa (0 : Fin 1) (0 : Fin 1) = _ at hpr
  rw [hpr, Option.some.injEq] at hy; subst hy
  rw [wCoins_scalar_match_trace.2.2.2.2.2.2.2.2.2.2.1, ← evalF_sq1Nat (r := 31) (by decide)]; exact hred.symm

theorem w_fold0_eq : (fixtureAttempt.w .fold₀ : G) = evalG wFold0Nat := by
  have hexec := Online.execution bF v2Geometry pack₀ tM txRecorded fixture_success fixtureLeaves
  have hst := hexec.groups .fold₀ (by decide) (by decide)
  obtain ⟨ho, _⟩ := row_origin frozenTrace_ordered txRecorded fixture_parseProof_some (r := 32) (by decide)
  rw [absorbed_row' (r := 32) (by decide)] at ho
  have hlu0 := lookup_tag3' ⟨rowPosNat 32 + 1, by decide⟩ (by decide)
  dsimp only at hlu0
  rw [show specA (rowPosNat 32 + 1) = rowPosNat 32 by decide, show specB (rowPosNat 32 + 1) = 0 by decide] at hlu0
  have hlu1 := lookup_tag3' ⟨rowPosNat 32 + 2, by decide⟩ (by decide)
  dsimp only at hlu1
  rw [show specA (rowPosNat 32 + 2) = rowPosNat 32 by decide, show specB (rowPosNat 32 + 2) = 1 by decide] at hlu1
  have hp0 : probe bF tM (script txRecorded .fold₀ 0).pos .fold₀ (0 : Fin 2) (0 : Fin 1) = some (frozenDigest (rowPosNat 32 + 1)) :=
    OnlineProof.read_at frozenTrace_ordered frozenTrace_uncontested (at_first ho) (by decide)
      (tail := [(0 : ℕ).toUInt8]) (by simp) (addr_eq bF (i := .fold₀) (0 : Fin 2) (0 : Fin 1) rfl rfl) hlu0
  have hp1 : probe bF tM (script txRecorded .fold₀ 0).pos .fold₀ (1 : Fin 2) (0 : Fin 1) = some (frozenDigest (rowPosNat 32 + 2)) :=
    OnlineProof.read_at frozenTrace_ordered frozenTrace_uncontested (at_first ho) (by decide)
      (tail := [(1 : ℕ).toUInt8]) (by simp) (addr_eq bF (i := .fold₀) (1 : Fin 2) (0 : Fin 1) rfl rfl) hlu1
  obtain ⟨y0, hy0, hr0⟩ := hst (0 : Fin 2); dsimp only [Online.attempt] at hy0; rw [hp0, Option.some.injEq] at hy0; subst hy0
  obtain ⟨y1, hy1, hr1⟩ := hst (1 : Fin 2); dsimp only [Online.attempt] at hy1; rw [hp1, Option.some.injEq] at hy1; subst hy1
  let wf : G := fixtureAttempt.w .fold₀
  change RO.reduce bF (frozenDigest (rowPosNat 32 + 1)) = OnlineProof.decicPair.symm wf 0 at hr0
  change RO.reduce bF (frozenDigest (rowPosNat 32 + 2)) = OnlineProof.decicPair.symm wf 1 at hr1
  have heq : wf = OnlineProof.decicPair (OnlineProof.decicPair.symm wf) :=
    (OnlineProof.decicPair.apply_symm_apply wf).symm
  change wf = evalG wFold0Nat
  rw [heq, decicPair_apply, ← hr0, ← hr1, evalF_reduceFNat, evalF_reduceFNat,
    frozenDigest_val ⟨rowPosNat 32 + 1, by decide⟩, frozenDigest_val ⟨rowPosNat 32 + 2, by decide⟩,
    wCoins_scalar_match_trace.2.2.2.2.2.2.2.2.2.2.2.1]; rfl

theorem w_fold1_eq : (fixtureAttempt.w .fold₁ : G) = evalG wFold1Nat := by
  have hexec := Online.execution bF v2Geometry pack₀ tM txRecorded fixture_success fixtureLeaves
  have hst := hexec.groups .fold₁ (by decide) (by decide)
  obtain ⟨ho, _⟩ := row_origin frozenTrace_ordered txRecorded fixture_parseProof_some (r := 33) (by decide)
  rw [absorbed_row' (r := 33) (by decide)] at ho
  have hlu0 := lookup_tag3' ⟨rowPosNat 33 + 1, by decide⟩ (by decide)
  dsimp only at hlu0
  rw [show specA (rowPosNat 33 + 1) = rowPosNat 33 by decide, show specB (rowPosNat 33 + 1) = 0 by decide] at hlu0
  have hlu1 := lookup_tag3' ⟨rowPosNat 33 + 2, by decide⟩ (by decide)
  dsimp only at hlu1
  rw [show specA (rowPosNat 33 + 2) = rowPosNat 33 by decide, show specB (rowPosNat 33 + 2) = 1 by decide] at hlu1
  have hp0 : probe bF tM (script txRecorded .fold₁ 0).pos .fold₁ (0 : Fin 2) (0 : Fin 1) = some (frozenDigest (rowPosNat 33 + 1)) :=
    OnlineProof.read_at frozenTrace_ordered frozenTrace_uncontested (at_first ho) (by decide)
      (tail := [(0 : ℕ).toUInt8]) (by simp) (addr_eq bF (i := .fold₁) (0 : Fin 2) (0 : Fin 1) rfl rfl) hlu0
  have hp1 : probe bF tM (script txRecorded .fold₁ 0).pos .fold₁ (1 : Fin 2) (0 : Fin 1) = some (frozenDigest (rowPosNat 33 + 2)) :=
    OnlineProof.read_at frozenTrace_ordered frozenTrace_uncontested (at_first ho) (by decide)
      (tail := [(1 : ℕ).toUInt8]) (by simp) (addr_eq bF (i := .fold₁) (1 : Fin 2) (0 : Fin 1) rfl rfl) hlu1
  obtain ⟨y0, hy0, hr0⟩ := hst (0 : Fin 2); dsimp only [Online.attempt] at hy0; rw [hp0, Option.some.injEq] at hy0; subst hy0
  obtain ⟨y1, hy1, hr1⟩ := hst (1 : Fin 2); dsimp only [Online.attempt] at hy1; rw [hp1, Option.some.injEq] at hy1; subst hy1
  let wf : G := fixtureAttempt.w .fold₁
  change RO.reduce bF (frozenDigest (rowPosNat 33 + 1)) = OnlineProof.decicPair.symm wf 0 at hr0
  change RO.reduce bF (frozenDigest (rowPosNat 33 + 2)) = OnlineProof.decicPair.symm wf 1 at hr1
  have heq : wf = OnlineProof.decicPair (OnlineProof.decicPair.symm wf) :=
    (OnlineProof.decicPair.apply_symm_apply wf).symm
  change wf = evalG wFold1Nat
  rw [heq, decicPair_apply, ← hr0, ← hr1, evalF_reduceFNat, evalF_reduceFNat,
    frozenDigest_val ⟨rowPosNat 33 + 1, by decide⟩, frozenDigest_val ⟨rowPosNat 33 + 2, by decide⟩,
    wCoins_scalar_match_trace.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl

theorem w_residual_eq : (fixtureAttempt.w .residual : F) = evalF wResidualNat := by
  have hexec := Online.execution bF v2Geometry pack₀ tM txRecorded fixture_success fixtureLeaves
  have hst := hexec.groups .residual (by decide) (by decide)
  obtain ⟨y, hy, hred⟩ := hst (0 : Fin 1)
  dsimp only [Online.attempt] at hy
  have hpr := probe_sq1_row (r := 35) (by decide) (by decide) (i := .residual) (0 : Fin 1) (0 : Fin 1) rfl rfl
  change probe bF tM (script txRecorded .residual 0).pos .residual (0 : Fin 1) (0 : Fin 1) = _ at hpr
  rw [hpr, Option.some.injEq] at hy; subst hy
  rw [wCoins_scalar_match_trace.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← evalF_sq1Nat (r := 35) (by decide)]; exact hred.symm

theorem w_finalBatch_eq : (fixtureAttempt.w .finalBatch : F) = evalF wFinalBatchNat := by
  have hexec := Online.execution bF v2Geometry pack₀ tM txRecorded fixture_success fixtureLeaves
  have hst := hexec.groups .finalBatch (by decide) (by decide)
  obtain ⟨y, hy, hred⟩ := hst (0 : Fin 1)
  dsimp only [Online.attempt] at hy
  have hpr := probe_sq1_row (r := 49) (by decide) (by decide) (i := .finalBatch) (0 : Fin 1) (0 : Fin 1) rfl rfl
  change probe bF tM (script txRecorded .finalBatch 0).pos .finalBatch (0 : Fin 1) (0 : Fin 1) = _ at hpr
  rw [hpr, Option.some.injEq] at hy; subst hy
  rw [wCoins_scalar_match_trace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← evalF_sq1Nat (r := 49) (by decide)]; exact hred.symm

theorem w_finalRounds_eq (j : Fin 6) : (fixtureAttempt.w .finalRounds : Fin 6 → F) j = evalF (wFinalRoundNat j.val) := by
  have hexec := Online.execution bF v2Geometry pack₀ tM txRecorded fixture_success fixtureLeaves
  obtain ⟨y, hy, hred⟩ := hexec.finalWords j
  dsimp only [Online.attempt] at hy
  have hpr := probe_sq1_row (r := 50 + j.val) (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    (i := .finalRounds) j (0 : Fin 1) (by fin_cases j <;> rfl) (by fin_cases j <;> rfl)
  have hsp : startPos (script txRecorded) (50 + j.val) = (script txRecorded .finalRounds j.val).pos := by
    fin_cases j <;> rfl
  rw [hsp] at hpr
  rw [hpr, Option.some.injEq] at hy; subst hy
  have hm := of_decide_eq_true (List.all_eq_true.mp wCoins_scalar_match_trace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j.val (List.mem_range.mpr j.isLt))
  rw [hm, ← evalF_sq1Nat (r := 50 + j.val) (by fin_cases j <;> decide)]; exact hred.symm

/-! ### 4. `fixtureClaim` / `fixtureScaled` message equations and algebraic checks -/

abbrev fixtureClaim : Claim v2Geometry 1263 :=
  Sequential.claim v2Geometry v2Layout tM fixtureAttempt

abbrev fixtureScaled : Messages M F G :=
  fillScaled v2Layout fixtureClaim.messages fixtureLeaves

theorem fixture_bodies_eta :
    Sequential.bodies tM (script txRecorded) .eta 0 = encoded 20 (wordAt withdrawalSemTotalNat) :=
  fixture_bodies_row (r := 16) (by decide) (by decide)

theorem fixture_bodies_masked (j : Fin 10) :
    Sequential.bodies tM (script txRecorded) .masked j.val =
      encoded 540 (wordAt (withdrawalSemRoundsNat.getD j.val 0)) := by
  have h := fixture_bodies_row (r := 17 + j.val) (by fin_cases j <;> decide) (by fin_cases j <;> decide)
  have hst : stageOf (17 + j.val) = (.masked, j.val) := by fin_cases j <;> rfl
  have hpl : fixtureFramePayload (17 + j.val) = encoded 540 (wordAt (withdrawalSemRoundsNat.getD j.val 0)) := by
    fin_cases j <;> rfl
  rw [hst, hpl] at h; exact h

theorem fixture_bodies_ood :
    Sequential.bodies tM (script txRecorded) .ood 0 = encoded 2400 (wordAt withdrawalSemAnswersNat) :=
  fixture_bodies_row (r := 27) (by decide) (by decide)

theorem fixture_bodies_affine :
    Sequential.bodies tM (script txRecorded) .affineBatch 0 = encoded 1800 (wordAt withdrawalOodAnswersNat) :=
  fixture_bodies_row (r := 30) (by decide) (by decide)

theorem fixture_bodies_kappa :
    Sequential.bodies tM (script txRecorded) .kappa 0 = encoded 40 (wordAt withdrawalG0Nat) :=
  fixture_bodies_row (r := 31) (by decide) (by decide)

theorem fixture_bodies_fold0 :
    Sequential.bodies tM (script txRecorded) .fold₀ 0 = encoded 240 (wordAt withdrawalFold1Nat) :=
  fixture_bodies_row (r := 32) (by decide) (by decide)

theorem fixture_bodies_fold1 :
    (Sequential.bodies tM (script txRecorded) .fold₁ 0).drop 32 = encoded 240 (wordAt withdrawalFold2Nat) := by
  have h := fixture_bodies_row (r := 33) (by decide) (by decide)
  change Sequential.bodies tM (script txRecorded) .fold₁ 0 =
    octets (mkDigest withdrawalRoot2) ++ encoded 240 (wordAt withdrawalFold2Nat) at h
  rw [h, List.drop_left' (octets_length' _)]

theorem fixture_bodies_queries :
    Sequential.bodies tM (script txRecorded) .queries 0 = encoded 2560 (wordAt withdrawalFinalTableNat) :=
  fixture_bodies_row (r := 34) (by decide) (by decide)

theorem fixture_bodies_finalBatch :
    Sequential.bodies tM (script txRecorded) .finalBatch 0 = frozenClaimsBytes :=
  fixture_bodies_row (r := 49) (by decide) (by decide)

theorem fixture_bodies_finalRounds (j : Fin 6) :
    Sequential.bodies tM (script txRecorded) .finalRounds j.val =
      encoded 80 (wordAt (withdrawalFinalRoundsNat.getD j.val 0)) := by
  have h := fixture_bodies_row (r := 50 + j.val) (by fin_cases j <;> decide) (by fin_cases j <;> decide)
  have hst : stageOf (50 + j.val) = (.finalRounds, j.val) := by fin_cases j <;> rfl
  have hpl : fixtureFramePayload (50 + j.val) = encoded 80 (wordAt (withdrawalFinalRoundsNat.getD j.val 0)) := by
    fin_cases j <;> rfl
  rw [hst, hpl] at h; exact h

theorem fixture_answers_eq (i : Fin 7) (c : Col) :
    fixtureClaim.messages.answers i c = evalF (answerNat i.val c.val) := by
  change readAnswers (Sequential.bodies tM (script txRecorded) .ood 0)
    (Sequential.bodies tM (script txRecorded) .affineBatch 0) i c = _
  rw [fixture_bodies_ood, fixture_bodies_affine]
  unfold readAnswers answerNat
  split_ifs with h
  · exact readF_encoded 2400 _ (30 * i.val + c.val) (by omega)
  · exact readF_encoded 1800 _ (30 * (i.val - 4) + c.val) (by omega)

theorem fixture_inactive_eq :
    fixtureClaim.messages.inactive = evalG (readGNat (wordAt withdrawalG0Nat) 0) := by
  change readG (Sequential.bodies tM (script txRecorded) .kappa 0) 0 = _
  rw [fixture_bodies_kappa]
  exact readG_encoded 40 _ 0 (by decide)

theorem fixture_total_eq :
    fixtureClaim.messages.total = evalF (readFNat (wordAt withdrawalSemTotalNat) 0) := by
  change readF (Sequential.bodies tM (script txRecorded) .eta 0) 0 = _
  rw [fixture_bodies_eta]
  exact readF_encoded 20 _ 0 (by decide)

theorem fixture_final_eq (t : Tail) :
    fixtureClaim.messages.final t = evalG (readGNat (wordAt withdrawalFinalTableNat) t.val) := by
  change Payload.decode (Sequential.bodies tM (script txRecorded) .queries 0) t = _
  rw [fixture_bodies_queries]
  unfold Payload.decode
  have h := readG_encoded 2560 (wordAt withdrawalFinalTableNat) t.val (by omega)
  unfold readG at h; exact h

theorem fixture_distinct :
    let o := points v2Geometry mEx fixtureAttempt.w
    o.1 ≠ o.2.1 ∧ o.1 ≠ o.2.2 ∧ o.2.1 ≠ o.2.2 := by
  rw [w_ood_eq]; dsimp only
  have hlt : ∀ k < 3, (wOodNat k).1 < pNat ∧ (wOodNat k).2.1 < pNat ∧ (wOodNat k).2.2.1 < pNat ∧
      (wOodNat k).2.2.2.1 < pNat ∧ (wOodNat k).2.2.2.2 < pNat := by
    have hall : (List.range 3).all (fun k => let a := wOodNat k;
        decide (a.1 < pNat ∧ a.2.1 < pNat ∧ a.2.2.1 < pNat ∧ a.2.2.2.1 < pNat ∧ a.2.2.2.2 < pNat)) = true := by decide
    intro k hk; exact of_decide_eq_true (List.all_eq_true.mp hall k (List.mem_range.mpr hk))
  refine ⟨fun h => ood_distinct_ok.1 (evalF_inj_of_lt (hlt 0 (by decide)) (hlt 1 (by decide)) h),
          fun h => ood_distinct_ok.2.1 (evalF_inj_of_lt (hlt 0 (by decide)) (hlt 2 (by decide)) h),
          fun h => ood_distinct_ok.2.2 (evalF_inj_of_lt (hlt 1 (by decide)) (hlt 2 (by decide)) h)⟩

private theorem foldIn_foldRound (bs : Bytes) (b : G) :
    foldIn (foldRound bs b).val = b := by
  unfold foldIn foldRound
  dsimp only
  rw [ofFn_coeff_eq_val_of_lt _ (by decide : 0 < 7), ofFn_coeff_eq_val_of_lt _ (by decide : 4 < 7)]
  simp only [show (0 : ℕ) < 4 by decide, show ¬ (4 : ℕ) < 4 by decide, ↓reduceIte]
  rw [add_sub_cancel, mul_div_cancel₀ _ four_ne_zero_G]

theorem fixture_first :
    foldIn fixtureScaled.first.val = claim v2Geometry mEx fixtureScaled fixtureAttempt.w :=
  foldIn_foldRound _ _

theorem fixture_second :
    foldIn fixtureScaled.second.val = firstOut v2Geometry mEx fixtureScaled fixtureAttempt.w :=
  foldIn_foldRound _ _

private theorem foldRound_eval_encoded (w : ℕ → ℕ) (b r : GNat) :
    (foldRound (encoded 240 w) (evalG b)).val.eval (evalG r) = evalG (foldRoundEvalNat w b r) := by
  unfold foldRound foldRoundEvalNat
  dsimp only
  have hr (k : ℕ) (hk : k < 6) : readG (encoded 240 w) k = evalG (readGNat w k) :=
    readG_encoded 240 w k (by omega)
  let cs : Fin 7 → GNat := fun j =>
    match j.val with
    | 0 => readGNat w 0 | 1 => readGNat w 1 | 2 => readGNat w 2 | 3 => readGNat w 3
    | 4 => gSub (gSmulM inv4Nat b) (readGNat w 0) | 5 => readGNat w 4 | _ => readGNat w 5
  have hfn : (fun j : Fin 7 => if j.val < 4 then readG (encoded 240 w) j.val
      else if j.val = 4 then evalG b / 4 - readG (encoded 240 w) 0
      else readG (encoded 240 w) (j.val - 1)) = fun j : Fin 7 => evalG (cs j) := by
    funext j
    fin_cases j <;> simp [cs, hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide),
      hr 4 (by decide), hr 5 (by decide), evalG_gSub, evalG_gSmulM_inv4]
  rw [hfn, evalG_ofFn_eq]
  rfl

private theorem list_ofFn_wAffine :
    List.ofFn (fun j : Fin 29 => wAffineNat j.val) = wAffineList := by decide

theorem fixture_firstClaim_eq :
    firstClaim v2Geometry ⟨Sequential.bodies tM (script txRecorded), fixtureAttempt.leaves, fixtureAttempt.w⟩ =
      evalG firstClaimNat := by
  unfold firstClaim firstClaimNat
  have hkappa : v2Geometry.e (fixtureAttempt.w .kappa) = evalG (gOfF wKappaNat) := by
    rw [Rev.v2Geometry_e_eq, w_kappa_eq, evalG_gOfF]
  rw [hkappa]
  let f : Fin 8 → GNat := Fin.cons (readGNat (wordAt withdrawalG0Nat) 0)
    (fun i : Fin 7 => batchGNat wAffineList ((List.range 30).map (fun c => gOfF (answerNat i.val c))))
  have hcomb : combined (fun i => batch (fixtureAttempt.w .affineBatch : Coeff G)
      (fun j => v2Geometry.e (readAnswers (Sequential.bodies tM (script txRecorded) .ood 0)
        (Sequential.bodies tM (script txRecorded) .affineBatch 0) i j)))
      (readG (Sequential.bodies tM (script txRecorded) .kappa 0) 0) =
      ofFn 8 (fun k => evalG (f k)) := by
    unfold combined; congr 1; funext k
    cases k using Fin.cases with
    | zero => exact fixture_inactive_eq
    | succ i =>
      simp only [Fin.cons_succ, f]
      have haff : (fixtureAttempt.w .affineBatch : Coeff G) = fun j : Fin 29 => evalG (wAffineNat j.val) :=
        funext w_affine_eq
      have hans : (fun c : Col => v2Geometry.e (readAnswers (Sequential.bodies tM (script txRecorded) .ood 0)
          (Sequential.bodies tM (script txRecorded) .affineBatch 0) i c)) =
          fun c : Fin 30 => evalG (gOfF (answerNat i.val c.val)) := by
        funext c
        rw [Rev.v2Geometry_e_eq]
        change (algebraMap F G) (fixtureClaim.messages.answers i c) = _
        rw [fixture_answers_eq i c, evalG_gOfF]
      rw [haff, hans, evalG_batchGNat, list_ofFn_wAffine]
      change evalG (batchGNat wAffineList (List.ofFn (fun c : Fin 30 => gOfF (answerNat i.val c.val)))) = _
      rw [list_ofFn_eq_map_range 30 (fun c => gOfF (answerNat i.val c))]
  rw [hcomb, evalG_ofFn_eq]
  have hof : List.ofFn f = readGNat (wordAt withdrawalG0Nat) 0 ::
      (List.range 7).map (fun i => batchGNat wAffineList ((List.range 30).map (fun c => gOfF (answerNat i c)))) := by
    rw [List.ofFn_succ]
    simp only [f, Fin.cons_zero, Fin.cons_succ]
    exact congrArg (readGNat (wordAt withdrawalG0Nat) 0 :: ·)
      (list_ofFn_eq_map_range 7 (fun i => batchGNat wAffineList ((List.range 30).map (fun c => gOfF (answerNat i c)))))
  rw [hof]

theorem fixture_firstOut_eq :
    firstOut v2Geometry mEx fixtureClaim.messages fixtureAttempt.w = evalG firstOutNat := by
  unfold firstOut firstOutNat
  let w0 : G := fixtureAttempt.w .fold₀
  change (foldRound (Sequential.bodies tM (script txRecorded) .fold₀ 0)
    (firstClaim v2Geometry ⟨Sequential.bodies tM (script txRecorded), fixtureAttempt.leaves, fixtureAttempt.w⟩)).val.eval w0 = _
  have hw0 : w0 = evalG wFold0Nat := w_fold0_eq
  rw [fixture_bodies_fold0, fixture_firstClaim_eq, hw0]
  exact foldRound_eval_encoded _ _ _

theorem fixture_secondOut_eq :
    secondOut v2Geometry mEx fixtureClaim.messages fixtureAttempt.w = evalG secondOutNat := by
  unfold secondOut secondOutNat
  let w1 : G := fixtureAttempt.w .fold₁
  change (foldRound ((Sequential.bodies tM (script txRecorded) .fold₁ 0).drop 32)
    (firstOut v2Geometry mEx fixtureClaim.messages fixtureAttempt.w)).val.eval w1 = _
  have hw1 : w1 = evalG wFold1Nat := w_fold1_eq
  rw [fixture_bodies_fold1, fixture_firstOut_eq, hw1]
  exact foldRound_eval_encoded _ _ _

theorem fixture_readG_claims_0 :
    readG frozenClaimsBytes 0 = secondOut v2Geometry mEx fixtureClaim.messages fixtureAttempt.w := by
  rw [readG_claims_0_val, fixture_secondOut_eq, claim0_ok]

/-! ### 5. Query fibre openings (`left = 0`) and `readG claims 1 = queryClaimOrd` -/

private theorem fixtureLeaves_first_ord (j : Fin 21) :
    fixtureLeaves.first (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j) = openingLeaf0 j.val := by
  unfold fixtureLeaves; dsimp only
  rw [fixture_ord_line_val j]
  have hidx : realLocsList.idxOf? (realLocsList.getD j.val 0) = some j.val := by
    have hall : (List.range 21).all (fun k => decide (realLocsList.idxOf? (realLocsList.getD k 0) = some k)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall j.val (List.mem_range.mpr j.isLt))
  rw [hidx]

private theorem fixtureLeaves_second_ord (j : Fin 21) :
    fixtureLeaves.second (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j) = openingLeaf1 j.val := by
  unfold fixtureLeaves; dsimp only
  rw [fixture_ord_line_val j]
  have hidx : realLocsList.idxOf? (realLocsList.getD j.val 0) = some j.val := by
    have hall : (List.range 21).all (fun k => decide (realLocsList.idxOf? (realLocsList.getD k 0) = some k)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall j.val (List.mem_range.mpr j.isLt))
  rw [hidx]

private theorem line_val_eq (u : Line₁) : (Exchange.line u).val = 4 * u.1.val + u.2.val := by
  rcases u with ⟨a, b⟩
  change (finProdFinEquiv (a, b)).val = 4 * a.val + b.val
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; omega

private theorem fixtureLeaves_folded_ord (j : Fin 21) :
    fixtureLeaves.folded (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j).1 = openingLeaf2 j.val := by
  unfold fixtureLeaves; dsimp only
  have hfl : (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j).1.val = realFoldedLocsList.getD j.val 0 := by
    have hline := fixture_ord_line_val j
    have hdiv : (Exchange.line (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j)).val / 4 =
        (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j).1.val := by
      rw [line_val_eq]; have := (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j).2.isLt; omega
    rw [← hdiv, hline]
    have hall : (List.range 21).all (fun k => decide (realLocsList.getD k 0 / 4 = realFoldedLocsList.getD k 0)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall j.val (List.mem_range.mpr j.isLt))
  rw [hfl]
  have hidx : realFoldedLocsList.idxOf? (realFoldedLocsList.getD j.val 0) = some j.val := by
    have hall : (List.range 21).all (fun k => decide (realFoldedLocsList.idxOf? (realFoldedLocsList.getD k 0) = some k)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall j.val (List.mem_range.mpr j.isLt))
  rw [hidx]

private theorem openingBword_eq (j : Fin 21) (s : Lane) :
    Bword v2Geometry mEx (fill v2Layout fixtureClaim.messages fixtureLeaves) fixtureAttempt.w
      (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j, s) =
      evalG (openingBwordNat wAffineList j.val s.val) := by
  set u := indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j
  have haff : (fixtureAttempt.w .affineBatch : Coeff G) = fun k : Fin 29 => evalG (wAffineNat k.val) :=
    funext w_affine_eq
  let baseW := wordAt (withdrawalOpenBaseNat.getD j.val 0)
  let vals : Fin 30 → GNat := fun c =>
    if c.val < 27 then gOfM (baseW (32 * s.val + c.val))
    else if c.val = 27 then gOfF (readFNat (fun k => baseW (128 + 10 * s.val + k)) 0)
    else if c.val = 28 then gOfF (readFNat (fun k => baseW (128 + 10 * s.val + 5 + k)) 0)
    else gOfF (readFNat (fun k => baseW (32 * s.val + 27 + k)) 0)
  have hvals : (fun c : Col => v2Geometry.e (IOP.word v2Geometry (fill v2Layout fixtureClaim.messages fixtureLeaves) (u, s) c)) =
      fun c : Fin 30 => evalG (vals c) := by
    funext c
    unfold IOP.word fill
    dsimp only [vals]
    have henc0 : openingLeaf0 j.val = [0x10, 0x71] ++ (encoded 672 baseW).take 512 ++
        octets (mkDigest (withdrawalOpenSalt0.getD j.val 0)) := rfl
    have henc1 : openingLeaf1 j.val = [0x10, 0xf1] ++ (encoded 672 baseW).drop 512 ++
        octets (mkDigest (withdrawalOpenSalt1.getD j.val 0)) := rfl
    have hpre0 : ([0x10, 0x71] : Bytes).length = 2 := rfl
    have hpre1 : ([0x10, 0xf1] : Bytes).length = 2 := rfl
    have hw0 (k : ℕ) (hk : k < 128) : Payload.word (openingLeaf0 j.val) (2 + 4 * k) = baseW k % pNat := by
      rw [henc0]; unfold Payload.word
      have ha (m : ℕ) (hm : m < 512) :
          (([0x10, 0x71] ++ (encoded 672 baseW).take 512 ++ octets (mkDigest (withdrawalOpenSalt0.getD j.val 0)))[2 + m]?) =
          (encoded 672 baseW)[m]? := by
        rw [List.append_assoc, List.getElem?_append_right (by rw [hpre0]; omega), hpre0, show 2 + m - 2 = m by omega,
          List.getElem?_append_left (by rw [List.length_take, encoded_length]; omega),
          List.getElem?_take_of_lt hm]
      rw [show 2 + 4 * k + 1 = 2 + (4 * k + 1) by omega, show 2 + 4 * k + 2 = 2 + (4 * k + 2) by omega,
        show 2 + 4 * k + 3 = 2 + (4 * k + 3) by omega,
        ha (4 * k) (by omega), ha (4 * k + 1) (by omega), ha (4 * k + 2) (by omega), ha (4 * k + 3) (by omega)]
      exact word_encoded 672 baseW k (by omega)
    have hw1 (k : ℕ) (hk : k < 40) : Payload.word (openingLeaf1 j.val) (2 + 4 * k) = baseW (128 + k) % pNat := by
      rw [henc1]; unfold Payload.word
      have ha (m : ℕ) (hm : m < 160) :
          (([0x10, 0xf1] ++ (encoded 672 baseW).drop 512 ++ octets (mkDigest (withdrawalOpenSalt1.getD j.val 0)))[2 + m]?) =
          (encoded 672 baseW)[512 + m]? := by
        rw [List.append_assoc, List.getElem?_append_right (by rw [hpre1]; omega), hpre1, show 2 + m - 2 = m by omega,
          List.getElem?_append_left (by rw [List.length_drop, encoded_length]; omega),
          List.getElem?_drop]
      rw [show 2 + 4 * k + 1 = 2 + (4 * k + 1) by omega, show 2 + 4 * k + 2 = 2 + (4 * k + 2) by omega,
        show 2 + 4 * k + 3 = 2 + (4 * k + 3) by omega,
        ha (4 * k) (by omega), ha (4 * k + 1) (by omega), ha (4 * k + 2) (by omega), ha (4 * k + 3) (by omega),
        show 512 + 4 * k = 4 * (128 + k) by omega, show 512 + (4 * k + 1) = 4 * (128 + k) + 1 by omega,
        show 512 + (4 * k + 2) = 4 * (128 + k) + 2 by omega, show 512 + (4 * k + 3) = 4 * (128 + k) + 3 by omega]
      exact word_encoded 672 baseW (128 + k) (by omega)
    have hf0 : fixtureLeaves.first u = openingLeaf0 j.val := fixtureLeaves_first_ord j
    have hf1 : fixtureLeaves.second u = openingLeaf1 j.val := fixtureLeaves_second_ord j
    by_cases h27 : c.val < 27
    · -- base col c < 27
      simp only [h27, ↓reduceDIte, ↓reduceIte, hf0, evalG_gOfM, Rev.v2Geometry_e_eq]
      change toG ((Payload.word (openingLeaf0 j.val) (2 + 128 * s.val + 4 * c.val) : ℕ) : M) = toG (baseW (32 * s.val + c.val) : M)
      rw [show 2 + 128 * s.val + 4 * c.val = 2 + 4 * (32 * s.val + c.val) by omega,
        hw0 (32 * s.val + c.val) (by omega), cast_mod_pNat]
    · by_cases h27eq : c.val = 27
      · -- helper col c = 27
        have h29 : c.val < 29 := by omega
        simp only [h27, h29, ↓reduceDIte, ↓reduceIte, Rev.v2Geometry_e_eq, hf1]
        simp only [h27eq, ↓reduceIte, evalG_gOfF]
        apply congrArg (algebraMap F G)
        change decodeFAt (openingLeaf1 j.val) (2 + 40 * s.val + 20 * 0) = _
        unfold decodeFAt; rw [basis5]; unfold evalF readFNat
        have hk (t : Fin 5) :
            Payload.word (openingLeaf1 j.val) (2 + 40 * s.val + 20 * 0 + 4 * t.val) = baseW (128 + 10 * s.val + t.val) % pNat := by
          rw [show 2 + 40 * s.val + 20 * 0 + 4 * t.val = 2 + 4 * (10 * s.val + t.val) by omega,
            hw1 (10 * s.val + t.val) (by omega), show 128 + (10 * s.val + t.val) = 128 + 10 * s.val + t.val by omega]
        rw [hk 0, hk 1, hk 2, hk 3, hk 4]
        simp only [cast_mod_pNat, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl, Nat.mul_zero, Nat.add_zero]
      · by_cases h28eq : c.val = 28
        · -- helper col c = 28
          have h29 : c.val < 29 := by omega
          simp only [h27, h29, ↓reduceDIte, ↓reduceIte, Rev.v2Geometry_e_eq, hf1]
          simp only [h28eq, show ¬ (28 : ℕ) = 27 by decide, ↓reduceIte, evalG_gOfF]
          apply congrArg (algebraMap F G)
          change decodeFAt (openingLeaf1 j.val) (2 + 40 * s.val + 20 * 1) = _
          unfold decodeFAt; rw [basis5]; unfold evalF readFNat
          have hk (t : Fin 5) :
              Payload.word (openingLeaf1 j.val) (2 + 40 * s.val + 20 * 1 + 4 * t.val) = baseW (128 + 10 * s.val + 5 + t.val) % pNat := by
            rw [show 2 + 40 * s.val + 20 * 1 + 4 * t.val = 2 + 4 * (10 * s.val + 5 + t.val) by omega,
              hw1 (10 * s.val + 5 + t.val) (by omega), show 128 + (10 * s.val + 5 + t.val) = 128 + 10 * s.val + 5 + t.val by omega]
          rw [hk 0, hk 1, hk 2, hk 3, hk 4]
          simp only [cast_mod_pNat, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl, Nat.mul_zero, Nat.add_zero]
        · -- mask col c = 29
          have h29 : ¬ c.val < 29 := by have := c.isLt; omega
          simp only [h27, h29, h27eq, h28eq, ↓reduceDIte, ↓reduceIte, Rev.v2Geometry_e_eq, hf0, evalG_gOfF]
          apply congrArg (algebraMap F G)
          change decodeFAt (openingLeaf0 j.val) (2 + 128 * s.val + 108) = _
          unfold decodeFAt; rw [basis5]; unfold evalF readFNat
          have hk (t : Fin 5) :
              Payload.word (openingLeaf0 j.val) (2 + 128 * s.val + 108 + 4 * t.val) = baseW (32 * s.val + 27 + t.val) % pNat := by
            rw [show 2 + 128 * s.val + 108 + 4 * t.val = 2 + 4 * (32 * s.val + 27 + t.val) by omega,
              hw0 (32 * s.val + 27 + t.val) (by omega)]
          rw [hk 0, hk 1, hk 2, hk 3, hk 4]
          simp only [cast_mod_pNat, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl, Nat.mul_zero, Nat.add_zero]
  unfold Bword
  rw [haff, hvals, evalG_batchGNat, list_ofFn_wAffine]
  unfold openingBwordNat
  apply congrArg (fun l => evalG (batchGNat wAffineList l))
  apply List.ext_getElem
  · simp
  · intro idx hi _
    have hidx : idx < 30 := by simpa using hi
    simp only [List.getElem_ofFn, vals]
    by_cases h27 : idx < 27
    · rw [List.getElem_append_left (by simpa), List.getElem_map, List.getElem_range]
      simp [h27, baseW]
    · rw [List.getElem_append_right (by simp; omega)]
      have h3 : idx = 27 ∨ idx = 28 ∨ idx = 29 := by omega
      rcases h3 with rfl | rfl | rfl <;> simp [baseW]

private theorem openingV_eq (j : Fin 21) (s : Lane) :
    fixtureScaled.V ((indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j).1, s) =
      evalG (openingVNat j.val s.val) := by
  change v2Layout.fold (fixtureLeaves.folded (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j).1) s = _
  rw [fixtureLeaves_folded_ord j]
  change decodeGAt (openingLeaf2 j.val) (2 + 40 * s.val) = _
  have henc2 : openingLeaf2 j.val = [0x10, 0x72] ++ encoded 160 (wordAt (withdrawalOpenFoldNat.getD j.val 0)) ++
      octets (mkDigest (withdrawalOpenSalt2.getD j.val 0)) := rfl
  have hpre2 : ([0x10, 0x72] : Bytes).length = 2 := rfl
  have hw2 (k : ℕ) (hk : k < 40) : Payload.word (openingLeaf2 j.val) (2 + 4 * k) =
      wordAt (withdrawalOpenFoldNat.getD j.val 0) k % pNat := by
    rw [henc2]; unfold Payload.word
    have ha (m : ℕ) (hm : m < 160) :
        (([0x10, 0x72] ++ encoded 160 (wordAt (withdrawalOpenFoldNat.getD j.val 0)) ++
          octets (mkDigest (withdrawalOpenSalt2.getD j.val 0)))[2 + m]?) =
        (encoded 160 (wordAt (withdrawalOpenFoldNat.getD j.val 0)))[m]? := by
      rw [List.append_assoc, List.getElem?_append_right (by rw [hpre2]; omega), hpre2, show 2 + m - 2 = m by omega]
      exact List.getElem?_append_left (by rw [encoded_length]; exact hm)
    rw [show 2 + 4 * k + 1 = 2 + (4 * k + 1) by omega, show 2 + 4 * k + 2 = 2 + (4 * k + 2) by omega,
      show 2 + 4 * k + 3 = 2 + (4 * k + 3) by omega,
      ha (4 * k) (by omega), ha (4 * k + 1) (by omega), ha (4 * k + 2) (by omega), ha (4 * k + 3) (by omega)]
    exact word_encoded 160 _ k (by omega)
  unfold decodeGAt; rw [basis2, basis5, basis5]; unfold evalG openingVNat readGNat evalF readFNat
  have hwk (a : Fin 2) (b : Fin 5) :
      Payload.word (openingLeaf2 j.val) (2 + 40 * s.val + 20 * a.val + 4 * b.val) =
        wordAt (withdrawalOpenFoldNat.getD j.val 0) (10 * s.val + 5 * a.val + b.val) % pNat := by
    rw [show 2 + 40 * s.val + 20 * a.val + 4 * b.val = 2 + 4 * (10 * s.val + 5 * a.val + b.val) by omega]
    exact hw2 (10 * s.val + 5 * a.val + b.val) (by omega)
  rw [hwk 0 0, hwk 0 1, hwk 0 2, hwk 0 3, hwk 0 4, hwk 1 0, hwk 1 1, hwk 1 2, hwk 1 3, hwk 1 4]
  have h10 : 5 * (2 * s.val) = 10 * s.val := by omega
  have h10b : 5 * (2 * s.val + 1) = 10 * s.val + 5 := by omega
  simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.add_zero, Nat.mul_one, h10, h10b, cast_mod_pNat]; rfl

theorem hint_swapMagic_eq (j : Fin 21) (k : Fin 5) :
    hint (Pin3Wire.swapMagic proofBytes37) j k = hintWordNat j.val k.val := by
  unfold hint Payload.word
  have htl : withdrawalTail.length = 420 := by decide
  have hget : ∀ m : ℕ, m < 4 →
      (Pin3Wire.swapMagic proofBytes37)[64952 + 20 * j.val + 4 * k.val + m]? =
      some (withdrawalTail.getD (20 * j.val + 4 * k.val + m) 0).toUInt8 := by
    intro m hm
    have ho : 20 * j.val + 4 * k.val + m < 420 := by have := j.isLt; have := k.isLt; omega
    have hdrop := Pin3Wire.swapMagic_drop_ge7 proofBytes37 64952 (by decide)
    have hidx : (Pin3Wire.swapMagic proofBytes37)[64952 + 20 * j.val + 4 * k.val + m]? =
        ((Pin3Wire.swapMagic proofBytes37).drop 64952)[20 * j.val + 4 * k.val + m]? := by
      rw [List.getElem?_drop, show 64952 + 20 * j.val + 4 * k.val + m = 64952 + (20 * j.val + 4 * k.val + m) by omega]
    rw [hidx, hdrop, proofBytes37, List.drop_left' prefix_size, proofHints,
      List.getElem?_map, List.getElem?_eq_getElem (by rw [htl]; exact ho), Option.map_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [htl]; exact ho), Option.getD_some]
  have h0 := hget 0 (by decide); rw [Nat.add_zero] at h0
  have h1 := hget 1 (by decide); have h2 := hget 2 (by decide); have h3 := hget 3 (by decide)
  rw [h0, h1, h2, h3]; simp only [Option.getD_some, Nat.add_zero]
  have hlt : ∀ m < 420, withdrawalTail.getD m 0 < 256 := by
    have hall : withdrawalTail.all (· < 256) = true := by decide
    intro m hm
    have hg : withdrawalTail.getD m 0 = withdrawalTail[m]'(by rw [htl]; exact hm) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [htl]; exact hm), Option.getD_some]
    rw [hg]; exact of_decide_eq_true (List.all_eq_true.mp hall _ (List.getElem_mem _))
  have hto : ∀ m < 420, (withdrawalTail.getD m 0).toUInt8.toNat = withdrawalTail.getD m 0 := fun m hm => by
    exact UInt8.toNat_ofNat_of_lt' (hlt m hm)
  have hj := j.isLt; have hk := k.isLt
  rw [hto (20 * j.val + 4 * k.val) (by omega), hto (20 * j.val + 4 * k.val + 1) (by omega),
      hto (20 * j.val + 4 * k.val + 2) (by omega), hto (20 * j.val + 4 * k.val + 3) (by omega)]
  unfold hintWordNat; ring

theorem divisor_fst (u : Line₁) (k : Fin 5) (hk : 2 ≤ k.val) :
    divisor u k = divisor (u.1, 0) k := by
  rcases u with ⟨u1, u2⟩
  rcases k with ⟨kv, hkv⟩
  dsimp only at hk
  have hcase : kv = 2 ∨ kv = 3 ∨ kv = 4 := by omega
  rcases hcase with rfl | rfl | rfl <;> rfl

theorem hint_inv_divisor (j : Fin 21) (k : Fin 5) :
    (hintWordNat j.val k.val : M) = (divisor (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j) k)⁻¹ := by
  have hg := fixture_nodesOrd.geometry j k
  change hint (Pin3Wire.swapMagic proofBytes37) j k < p ∧
    (hint (Pin3Wire.swapMagic proofBytes37) j k : M) *
      divisor (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j) k = 1 at hg
  rw [hint_swapMagic_eq j k] at hg
  exact eq_inv_of_mul_eq_one_left hg.2

theorem hint_inv_divisor_pair (j : Fin 21) (k : Fin 5) (hk : 2 ≤ k.val) :
    (hintWordNat j.val k.val : M) = (divisor ((indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j).1, 0) k)⁻¹ := by
  rw [hint_inv_divisor j k, divisor_fst _ k hk]

private theorem evalG_mix_four (a : GNat) (cs : List GNat) (hlen : cs.length = 4) (u : Lane → G)
    (hu : ∀ k : Lane, u k = evalG (cs.getD k.val gZero)) :
    ∑ k : Lane, (evalG a) ^ k.val * u k = evalG (evalPolyGNat cs a) := by
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  rw [Fin.sum_univ_four, hu 0, hu 1, hu 2, hu 3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero, List.getD_cons_succ,
    evalG_evalPolyGNat_cons]
  have hnil : evalG (evalPolyGNat [] a) = 0 := evalG_gZero
  rw [hnil]
  change (evalG a) ^ 0 * evalG c0 + (evalG a) ^ 1 * evalG c1 + (evalG a) ^ 2 * evalG c2 +
    (evalG a) ^ 3 * evalG c3 = _
  ring

theorem fixture_left_zero_at (j : Fin 21) :
    left v2Geometry mEx fixtureScaled fixtureAttempt.w
      (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j) = 0 := by
  set u := indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j
  have hq : queryLeftZero j.val = true := by
    by_cases h7 : j.val < 7
    · exact List.all_eq_true.mp left_21_c0 j.val (List.mem_range.mpr h7)
    · by_cases h14 : j.val < 14
      · have := List.all_eq_true.mp left_21_c1 (j.val - 7) (List.mem_range.mpr (by omega))
        simpa [show 7 + (j.val - 7) = j.val by omega] using this
      · have := List.all_eq_true.mp left_21_c2 (j.val - 14) (List.mem_range.mpr (by omega))
        simpa [show 14 + (j.val - 14) = j.val by omega] using this
  have hdec := of_decide_eq_true hq
  unfold left mix
  rw [sub_eq_zero, w_fold0_eq]
  have hU : ∀ k : Lane, U v2Geometry mEx fixtureScaled fixtureAttempt.w k u =
      evalG ((circleInvNat (hintWordNat j.val 0) (hintWordNat j.val 1)
        (openingBwordNat wAffineList j.val 0) (openingBwordNat wAffineList j.val 1)
        (openingBwordNat wAffineList j.val 2) (openingBwordNat wAffineList j.val 3)).getD k.val gZero) := by
    intro k
    unfold fixtureScaled fillScaled
    rw [v2Geometry_inv0_scaleMessages (fill v2Layout fixtureClaim.messages fixtureLeaves) fixtureAttempt.w u k]
    unfold circleInvMap circleInvNat
    have hb0 := openingBword_eq j 0; have hb1 := openingBword_eq j 1
    have hb2 := openingBword_eq j 2; have hb3 := openingBword_eq j 3
    have h4G : algebraMap F G (4 : F)⁻¹ = toG (inv4Nat : M) := by
      rw [inv4Nat_cast_M]; simp only [map_inv₀, map_ofNat]
    have hh0 : algebraMap F G (algebraMap M F (divisor u 0)⁻¹) = toG (hintWordNat j.val 0 : M) := by
      rw [← hint_inv_divisor j 0]; rfl
    have hh1 : algebraMap F G (algebraMap M F (divisor u 1)⁻¹) = toG (hintWordNat j.val 1 : M) := by
      rw [← hint_inv_divisor j 1]; rfl
    dsimp only
    rw [hb0, hb1, hb2, hb3, h4G, hh0, hh1]
    fin_cases k <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Lane).val = 3 from rfl,
      List.getD_cons_zero, List.getD_cons_succ, evalG_gSmulM, evalG_gAdd, evalG_gSub,
      cast_mod_pNat, Nat.cast_mul, map_mul] <;> ring
  have hmix := evalG_mix_four wFold0Nat
    (circleInvNat (hintWordNat j.val 0) (hintWordNat j.val 1)
      (openingBwordNat wAffineList j.val 0) (openingBwordNat wAffineList j.val 1)
      (openingBwordNat wAffineList j.val 2) (openingBwordNat wAffineList j.val 3))
    rfl (fun k => U v2Geometry mEx fixtureScaled fixtureAttempt.w k u) hU
  have hlane : u.2.val = realLocsList.getD j.val 0 % 4 := by
    have hl := fixture_ord_line_val j
    have hmod : (Exchange.line u).val % 4 = u.2.val := by
      rw [line_val_eq]; have := u.2.isLt; omega
    rw [← hmod, hl]
  have hV : fixtureScaled.V u = evalG (openingVNat j.val (realLocsList.getD j.val 0 % 4)) := by
    have hpair : u = (u.1, u.2) := rfl
    rw [hpair, openingV_eq j u.2, hlane]
  rw [hmix, hV, hdec]

theorem fixture_check :
    (residualOrd v2Geometry mEx fixtureAttempt.w fixtureOrd
      (left v2Geometry mEx fixtureScaled fixtureAttempt.w)).eval
      (rho v2Geometry mEx fixtureAttempt.w) = 0 := by
  unfold residualOrd
  have hzero : (fun i : Fin 21 => left v2Geometry mEx fixtureScaled fixtureAttempt.w
      (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd i)) = fun _ => 0 :=
    funext fixture_left_zero_at
  rw [hzero, ofFn_eq_sum_monomial, eval_finsetSum]
  simp

theorem fixture_rightValue_at (j : Fin 21) :
    rightValue v2Geometry mEx fixtureScaled fixtureAttempt.w
      (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j) =
      evalG (queryRightNat j.val) := by
  set u := indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j
  unfold rightValue mix queryRightNat
  rw [w_fold1_eq]
  have hV : ∀ k : Lane, Vchan v2Geometry fixtureScaled k u.1 =
      evalG ((lineInvNat (hintWordNat j.val 2) (hintWordNat j.val 3) (hintWordNat j.val 4)
        (openingVNat j.val 0) (openingVNat j.val 1) (openingVNat j.val 2) (openingVNat j.val 3)).getD k.val gZero) := by
    intro k
    change v2Geometry.inv₁ u.1 (fun s => fixtureScaled.V (u.1, s)) k = _
    rw [Rev.v2Geometry_inv1_eq u.1 _ k]
    unfold lineInvMap lineInvNat
    dsimp only
    have hv0 := openingV_eq j 0; have hv1 := openingV_eq j 1
    have hv2 := openingV_eq j 2; have hv3 := openingV_eq j 3
    have h4G : algebraMap F G (4 : F)⁻¹ = toG (inv4Nat : M) := by
      rw [inv4Nat_cast_M]; simp only [map_inv₀, map_ofNat]
    have hh2 : algebraMap F G (algebraMap M F (divisor (u.1, 0) 2)⁻¹) = toG (hintWordNat j.val 2 : M) := by
      rw [← hint_inv_divisor_pair j 2 (by decide)]; rfl
    have hh3 : algebraMap F G (algebraMap M F (divisor (u.1, 0) 3)⁻¹) = toG (hintWordNat j.val 3 : M) := by
      rw [← hint_inv_divisor_pair j 3 (by decide)]; rfl
    have hh4 : algebraMap F G (algebraMap M F (divisor (u.1, 0) 4)⁻¹) = toG (hintWordNat j.val 4 : M) := by
      rw [← hint_inv_divisor_pair j 4 (by decide)]; rfl
    rw [hv0, hv1, hv2, hv3, h4G, hh2, hh3, hh4]
    fin_cases k <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Lane).val = 3 from rfl,
      List.getD_cons_zero, List.getD_cons_succ, evalG_gSmulM, evalG_gAdd, evalG_gSub,
      cast_mod_pNat, Nat.cast_mul, map_mul] <;> ring
  exact evalG_mix_four wFold1Nat
    (lineInvNat (hintWordNat j.val 2) (hintWordNat j.val 3) (hintWordNat j.val 4)
      (openingVNat j.val 0) (openingVNat j.val 1) (openingVNat j.val 2) (openingVNat j.val 3))
    rfl (fun k => Vchan v2Geometry fixtureScaled k u.1) hV

theorem fixture_queryClaim_eq :
    queryClaimOrd v2Geometry mEx fixtureClaim.messages fixtureAttempt.w fixtureOrd =
      evalG queryClaimNat := by
  unfold queryClaimOrd residualOrd queryClaimNat
  have hrho : rho v2Geometry mEx fixtureAttempt.w = evalG (gOfF wResidualNat) := by
    unfold rho; rw [Rev.v2Geometry_e_eq, w_residual_eq, evalG_gOfF]
  rw [hrho]
  have hrv : ∀ j : Fin 21, rightValue v2Geometry mEx fixtureClaim.messages fixtureAttempt.w
      (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j) = evalG (queryRightNat j.val) := by
    intro j
    have hVeq : fixtureClaim.messages.V = fixtureScaled.V := rfl
    have heq : rightValue v2Geometry mEx fixtureClaim.messages fixtureAttempt.w
        (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j) =
        rightValue v2Geometry mEx fixtureScaled fixtureAttempt.w
          (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd j) := by
      unfold rightValue Vchan; rw [hVeq]
    rw [heq]; exact fixture_rightValue_at j
  rw [show (fun i : Fin 21 => rightValue v2Geometry mEx fixtureClaim.messages fixtureAttempt.w
      (indexOrd v2Geometry mEx fixtureAttempt.w fixtureOrd i)) = fun i : Fin 21 => evalG (queryRightNat i.val)
      from funext hrv, evalG_ofFn_eq, list_ofFn_eq_map_range]

theorem fixture_readG_claims_1 :
    readG frozenClaimsBytes 1 =
      queryClaimOrd v2Geometry mEx fixtureClaim.messages fixtureAttempt.w fixtureOrd := by
  rw [readG_claims_1_val, fixture_queryClaim_eq, claim1_ok]

/-! ### 6. `final_poly_ne_zero` via the degree-62 `M[X]` Bézout witness `(bezoutU, bezoutV)` -/

private def evalM (cs : List ℕ) (z : M) : M :=
  cs.foldr (fun c acc => acc * z + (c : M)) 0

private theorem evalM_nil (z : M) : evalM [] z = 0 := rfl

private theorem evalM_cons (c : ℕ) (cs : List ℕ) (z : M) :
    evalM (c :: cs) z = evalM cs z * z + (c : M) := rfl

private theorem evalM_map_mod (a : List ℕ) (z : M) :
    evalM (a.map (· % pNat)) z = evalM a z := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, evalM_cons, ih, cast_mod_pNat]

private theorem evalM_map_neg (a : List ℕ) (z : M) :
    evalM (a.map (fun y => (pNat - y % pNat) % pNat)) z = -evalM a z := by
  induction a with
  | nil => simp [evalM]
  | cons x xs ih =>
    simp only [List.map_cons, evalM_cons, ih]
    have hneg : (((pNat - x % pNat) % pNat : ℕ) : M) = -(x : M) := by
      have h := cast_sub_pNat 0 x; simpa using h
    rw [hneg]; ring

private theorem evalM_scale (c : ℕ) (a : List ℕ) (z : M) :
    evalM (a.map (fun x => (c * x) % pNat)) z = (c : M) * evalM a z := by
  induction a with
  | nil => simp [evalM]
  | cons x xs ih =>
    simp only [List.map_cons, evalM_cons, ih, cast_mod_pNat, Nat.cast_mul]; ring

private theorem evalM_polyAddM (a b : List ℕ) (z : M) :
    evalM (polyAddM a b) z = evalM a z + evalM b z := by
  induction a generalizing b with
  | nil => simp only [polyAddM, evalM_nil, zero_add, evalM_map_mod]
  | cons x xs ih =>
    cases b with
    | nil => simp only [polyAddM, evalM_nil, add_zero, evalM_map_mod]
    | cons y ys =>
      simp only [polyAddM, evalM_cons, ih ys, cast_mod_pNat, Nat.cast_add]; ring

private theorem evalM_polySubM (a b : List ℕ) (z : M) :
    evalM (polySubM a b) z = evalM a z - evalM b z := by
  induction a generalizing b with
  | nil => simp only [polySubM, evalM_nil, zero_sub, evalM_map_neg]
  | cons x xs ih =>
    cases b with
    | nil => simp only [polySubM, evalM_nil, sub_zero, evalM_map_mod]
    | cons y ys =>
      simp only [polySubM, evalM_cons, ih ys, cast_sub_pNat]; ring

private theorem evalM_polyMulM (a b : List ℕ) (z : M) :
    evalM (polyMulM a b) z = evalM a z * evalM b z := by
  induction a with
  | nil => simp [polyMulM, evalM]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [polyMulM, evalM_scale, evalM_cons, evalM_nil, zero_mul, zero_add]
    | cons x2 xs2 =>
      simp only [polyMulM, evalM_polyAddM, evalM_scale, evalM_cons, ih, Nat.cast_zero, add_zero]
      ring

private theorem evalM_replicate_zero (n : ℕ) (z : M) :
    evalM (List.replicate n 0) z = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, evalM_cons, ih]

private theorem evalM_all_zero (l : List ℕ) (h : l.all (· == 0) = true) (z : M) :
    evalM l z = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [evalM_cons, h.1, ih h.2]; simp

private theorem evalM_dPolyTable (b : ℕ) (hb : b < 6) (z : M) :
    evalM (dPolyTable.getD b []) z = (Dpoly M b).eval z := by
  induction b with
  | zero =>
    rw [dPolyTable_ok.1]
    simp [evalM, Dpoly]
  | succ b ih =>
    have hstep := of_decide_eq_true (List.all_eq_true.mp dPolyTable_ok.2 b (List.mem_range.mpr (by omega)))
    rw [hstep, evalM_polySubM, evalM_scale, evalM_polyMulM, ih (by omega), Dpoly_eval_succ,
      evalM_cons, evalM_nil, zero_mul, zero_add, Nat.cast_one, Nat.cast_ofNat]
    ring

private theorem evalM_nPolyM (t : ℕ) (z : M) :
    evalM (nPolyM t) z = (NpolyK M 6 t).eval z := by
  unfold nPolyM NpolyK
  rw [eval_prod]
  have hfold : ∀ (n : ℕ) (hn : n ≤ 6) (acc : List ℕ),
      evalM ((List.range n).foldl (fun a b => if t.testBit b then polyMulM a (dPolyTable.getD b []) else a) acc) z =
        evalM acc z * ∏ b ∈ Finset.range n, if t.testBit b then (Dpoly M b).eval z else 1 := by
    intro n
    induction n with
    | zero => intro _ acc; simp
    | succ n ih =>
      intro hn acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.prod_range_succ, ← mul_assoc, ← ih (by omega) acc]
      split_ifs
      · rw [evalM_polyMulM, evalM_dPolyTable n (by omega) z]
      · rw [mul_one]
  have h6 := hfold 6 le_rfl [1]
  rw [evalM_cons, evalM_nil, zero_mul, zero_add, Nat.cast_one, one_mul] at h6
  exact h6.trans (Finset.prod_congr rfl fun j _ => by split_ifs <;> simp)

private theorem evalM_finalPolyChunkM (limb lo : ℕ) (z : M) :
    evalM (finalPolyChunkM limb lo) z =
      ∑ k ∈ Finset.range 16,
        ((wordAt withdrawalFinalTableNat (10 * (lo + k) + limb) : ℕ) : M) *
          (NpolyK M 6 (lo + k)).eval z := by
  unfold finalPolyChunkM
  have hfold : ∀ (n : ℕ) (acc : List ℕ),
      evalM ((List.range n).foldl (fun a k =>
        let t := lo + k
        let c := wordAt withdrawalFinalTableNat (10 * t + limb) % pNat
        polyAddM a ((nPolyM t).map (fun x => (c * x) % pNat))) acc) z =
      evalM acc z + ∑ k ∈ Finset.range n,
        ((wordAt withdrawalFinalTableNat (10 * (lo + k) + limb) : ℕ) : M) *
          (NpolyK M 6 (lo + k)).eval z := by
    intro n
    induction n with
    | zero => intro acc; simp
    | succ n ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        evalM_polyAddM, evalM_scale, cast_mod_pNat, evalM_nPolyM, ih acc,
        Finset.sum_range_succ, add_assoc]
  rw [hfold 16 (List.replicate 64 0), evalM_replicate_zero, zero_add]

private theorem evalM_finalPoly0Val (z : M) :
    evalM finalPoly0Val z =
      ∑ t : Tail, ((wordAt withdrawalFinalTableNat (10 * t.val) : ℕ) : M) * (NpolyK M 6 t.val).eval z := by
  rw [← finalPoly0_sum, evalM_polyAddM, evalM_polyAddM, evalM_polyAddM,
    ← finalPoly0_c0, ← finalPoly0_c1, ← finalPoly0_c2, ← finalPoly0_c3,
    evalM_finalPolyChunkM, evalM_finalPolyChunkM, evalM_finalPolyChunkM, evalM_finalPolyChunkM]
  rw [Fin.sum_univ_eq_sum_range (fun t => ((wordAt withdrawalFinalTableNat (10 * t) : ℕ) : M) * (NpolyK M 6 t).eval z) 64]
  have hsplit : ∀ (f : ℕ → M),
      ∑ t ∈ Finset.range 64, f t =
        (∑ k ∈ Finset.range 16, f (0 + k) + ∑ k ∈ Finset.range 16, f (16 + k)) +
        (∑ k ∈ Finset.range 16, f (32 + k) + ∑ k ∈ Finset.range 16, f (48 + k)) := by
    intro f
    have h1 : Finset.range 64 = Finset.range (48 + 16) := rfl
    have hadd (a b : ℕ) : ∑ t ∈ Finset.range (a + b), f t =
        ∑ t ∈ Finset.range a, f t + ∑ k ∈ Finset.range b, f (a + k) := Finset.sum_range_add f a b
    rw [show (64 : ℕ) = 48 + 16 by decide, hadd 48 16, show (48 : ℕ) = 32 + 16 by decide, hadd 32 16,
      show (32 : ℕ) = 16 + 16 by decide, hadd 16 16]
    simp only [Nat.zero_add]; ring
  rw [hsplit]
  simp only [Nat.add_zero]

private theorem evalM_finalPoly1Val (z : M) :
    evalM finalPoly1Val z =
      ∑ t : Tail, ((wordAt withdrawalFinalTableNat (10 * t.val + 1) : ℕ) : M) * (NpolyK M 6 t.val).eval z := by
  rw [← finalPoly1_sum, evalM_polyAddM, evalM_polyAddM, evalM_polyAddM,
    ← finalPoly1_c0, ← finalPoly1_c1, ← finalPoly1_c2, ← finalPoly1_c3,
    evalM_finalPolyChunkM, evalM_finalPolyChunkM, evalM_finalPolyChunkM, evalM_finalPolyChunkM]
  rw [Fin.sum_univ_eq_sum_range (fun t => ((wordAt withdrawalFinalTableNat (10 * t + 1) : ℕ) : M) * (NpolyK M 6 t).eval z) 64]
  have hsplit : ∀ (f : ℕ → M),
      ∑ t ∈ Finset.range 64, f t =
        (∑ k ∈ Finset.range 16, f (0 + k) + ∑ k ∈ Finset.range 16, f (16 + k)) +
        (∑ k ∈ Finset.range 16, f (32 + k) + ∑ k ∈ Finset.range 16, f (48 + k)) := by
    intro f
    have hadd (a b : ℕ) : ∑ t ∈ Finset.range (a + b), f t =
        ∑ t ∈ Finset.range a, f t + ∑ k ∈ Finset.range b, f (a + k) := Finset.sum_range_add f a b
    rw [show (64 : ℕ) = 48 + 16 by decide, hadd 48 16, show (48 : ℕ) = 32 + 16 by decide, hadd 32 16,
      show (32 : ℕ) = 16 + 16 by decide, hadd 16 16]
    simp only [Nat.zero_add]; ring
  rw [hsplit]

private theorem limbs_zero (j : Fin 2) (k : Fin 5) : Payload.limbs (0 : G) j k = 0 := by
  have h0 : Payload.limbs.symm (fun _ _ => (0 : M)) = (0 : G) := by
    rw [basis2, basis5]; simp [eval5]
  rw [← h0, Equiv.apply_symm_apply]

private theorem limbs_add (a b : G) (j : Fin 2) (k : Fin 5) :
    Payload.limbs (a + b) j k = Payload.limbs a j k + Payload.limbs b j k := by
  have h : Payload.limbs.symm (fun j' k' => Payload.limbs a j' k' + Payload.limbs b j' k') = a + b := by
    conv_rhs => rw [← Payload.limbs.symm_apply_apply a, ← Payload.limbs.symm_apply_apply b]
    simp only [basis2, basis5, eval5_add, map_add]
    ring
  rw [← h, Equiv.apply_symm_apply]

private theorem limbs_smul_toG (m : M) (g : G) (j : Fin 2) (k : Fin 5) :
    Payload.limbs (toG m * g) j k = m * Payload.limbs g j k := by
  have h5 (x : Fin 5 → M) : eval5 (m * x 0) (m * x 1) (m * x 2) (m * x 3) (m * x 4) =
      algebraMap M F m * eval5 (x 0) (x 1) (x 2) (x 3) (x 4) := by
    unfold eval5; simp only [map_mul]; ring
  have h : Payload.limbs.symm (fun j' k' => m * Payload.limbs g j' k') = toG m * g := by
    conv_rhs => rw [← Payload.limbs.symm_apply_apply g]
    simp only [basis2, basis5, h5, map_mul]
    change toG m * _ + AdjoinRoot.root (quadratic F) * (toG m * _) = toG m * _
    ring
  rw [← h, Equiv.apply_symm_apply]

private theorem limbs_sum {ι : Type} (s : Finset ι) (f : ι → G) (j : Fin 2) (k : Fin 5) :
    Payload.limbs (∑ i ∈ s, f i) j k = ∑ i ∈ s, Payload.limbs (f i) j k := by
  induction s using Finset.induction_on with
  | empty => simp [limbs_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, limbs_add, ih]

private theorem limbs_decode_encoded (w : ℕ → ℕ) (t : Tail) (k : Fin 5) :
    Payload.limbs (Payload.decode (encoded 2560 w) t) 0 k = (w (10 * t.val + k.val) : M) := by
  change Payload.limbs (Payload.limbs.symm fun j' k' =>
    (Payload.word (encoded 2560 w) (Payload.offset t j' k') : M)) 0 k = _
  rw [Equiv.apply_symm_apply]
  unfold Payload.offset
  rw [show 40 * t.val + 20 * (0 : Fin 2).val + 4 * k.val = 4 * (10 * t.val + k.val) by omega,
    word_encoded 2560 w (10 * t.val + k.val) (by omega), cast_mod_pNat]

theorem final_poly_ne_zero (z : M) :
    ((lastBasis G).poly (Payload.decode (encoded 2560 (wordAt withdrawalFinalTableNat)))).eval (toG z) ≠ 0 := by
  set T := Payload.decode (encoded 2560 (wordAt withdrawalFinalTableNat))
  intro hzero
  have heval : ((lastBasis G).poly T).eval (toG z) =
      ∑ t : Tail, toG ((NpolyK M 6 t.val).eval z) * T t := by
    rw [lastBasis_apply, eval_finsetSum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [eval_mul, eval_C, ← NpolyK_map toG 6 t.val, Polynomial.eval_map_apply, mul_comm]
  have hcoord : ∀ (k : Fin 5),
      ∑ t : Tail, ((wordAt withdrawalFinalTableNat (10 * t.val + k.val) : ℕ) : M) *
        (NpolyK M 6 t.val).eval z = 0 := by
    intro k
    have h0 := congrArg (fun g => Payload.limbs g 0 k) hzero
    rw [limbs_zero, heval, limbs_sum] at h0
    have hterm : ∀ t : Tail, Payload.limbs (toG ((NpolyK M 6 t.val).eval z) * T t) 0 k =
        ((wordAt withdrawalFinalTableNat (10 * t.val + k.val) : ℕ) : M) * (NpolyK M 6 t.val).eval z := by
      intro t
      rw [limbs_smul_toG, mul_comm, limbs_decode_encoded (wordAt withdrawalFinalTableNat) t k]
    rw [Finset.sum_congr rfl fun t _ => hterm t] at h0
    exact h0
  have hP0 : evalM finalPoly0Val z = 0 := by
    rw [evalM_finalPoly0Val]
    exact (Finset.sum_congr rfl fun t _ => by simp only [Fin.val_zero, Nat.add_zero]).trans (hcoord 0)
  have hP1 : evalM finalPoly1Val z = 0 := by
    rw [evalM_finalPoly1Val]
    exact hcoord 1
  have hbez : evalM (polyAddM (polyMulM bezoutU finalPoly0Val) (polyMulM bezoutV finalPoly1Val)) z = 1 := by
    obtain ⟨hhd, htl⟩ := bezout_ok
    set s := polyAddM (polyMulM bezoutU finalPoly0Val) (polyMulM bezoutV finalPoly1Val)
    cases hs : s with
    | nil => rw [hs] at hhd; simp at hhd
    | cons a tl =>
      rw [hs] at hhd htl
      simp only [List.headD_cons, List.tail_cons] at hhd htl
      rw [evalM_cons, hhd, evalM_all_zero tl htl z, zero_mul, zero_add, Nat.cast_one]
  rw [evalM_polyAddM, evalM_polyMulM, evalM_polyMulM, hP0, hP1, mul_zero, mul_zero, add_zero] at hbez
  exact zero_ne_one hbez

#print axioms w_copy_eq
#print axioms w_ood_eq
#print axioms w_affine_eq
#print axioms w_fold0_eq
#print axioms w_fold1_eq
#print axioms fixture_distinct
#print axioms fixture_first
#print axioms fixture_second
#print axioms fixture_readG_claims_0
#print axioms fixture_check
#print axioms fixture_readG_claims_1
#print axioms final_poly_ne_zero

end
end V2.Refine.Iff.Accepting
