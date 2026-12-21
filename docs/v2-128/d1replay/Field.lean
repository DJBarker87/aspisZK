import d1replay.Bytes
import d1replay.Geometry

noncomputable section
namespace V2Model.D1Replay
open Polynomial Finset
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec V2.Cost V2.Cost2
open V2.Refine.Fwd8
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ### Part 1: Pure computable `F5` and `G10` operations with `toF`/`toG` homomorphisms -/

def inv4M : M := 536870912

theorem four_mul_inv4M : (4 : M) * inv4M = 1 := by decide

def fAdd (a b : F5) : F5 := (F5.addM a b).val
def fSub (a b : F5) : F5 := (F5.subM a b).val
def fNeg (a : F5) : F5 := fSub F5.zero a
def fMul (a b : F5) : F5 := (F5.mulM a b).val
def fMulM (s : M) (a : F5) : F5 := (F5.mulMM s a).val
def fSq (a : F5) : F5 := fMul a a
def fPow5 (a : F5) : F5 := fMul a (fSq (fSq a))

def gAdd (a b : G10) : G10 := (G10.addM a b).val
def gSub (a b : G10) : G10 := (G10.subM a b).val
def gNeg (a : G10) : G10 := gSub G10.zero a
def gMul (a b : G10) : G10 := (G10.mulM a b).val
def gMulF (s : F5) (a : G10) : G10 := (G10.mulF5M s a).val
def gMulM (s : M) (a : G10) : G10 := (G10.mulMM s a).val
def gSq (a : G10) : G10 := gMul a a
def gDbl (a : G10) : G10 := gSub (gMulM 2 (gSq a)) G10.one

/-- Horner evaluation of a coefficient list `[c₀, c₁, ..., c_d]` at `x` in `F5`. -/
def fEval : List F5 → F5 → F5
  | [], _ => F5.zero
  | c :: cs, x => fAdd c (fMul x (fEval cs x))

/-- Horner evaluation of a coefficient list `[c₀, c₁, ..., c_d]` at `x` in `G10`. -/
def gEval : List G10 → G10 → G10
  | [], _ => G10.zero
  | c :: cs, x => gAdd c (gMul x (gEval cs x))

theorem fAdd_toF (a b : F5) : (fAdd a b).toF = a.toF + b.toF := F5.toF_addM a b
theorem fSub_toF (a b : F5) : (fSub a b).toF = a.toF - b.toF := F5.toF_subM a b
theorem fNeg_toF (a : F5) : (fNeg a).toF = -a.toF := by
  rw [fNeg, fSub_toF, F5.toF_zero, zero_sub]
theorem fMul_toF (a b : F5) : (fMul a b).toF = a.toF * b.toF := F5.toF_mulM a b
theorem fMulM_toF (s : M) (a : F5) : (fMulM s a).toF = algebraMap M F s * a.toF := F5.toF_mulMM s a
theorem fSq_toF (a : F5) : (fSq a).toF = a.toF ^ 2 := by rw [fSq, fMul_toF, sq]
theorem fPow5_toF (a : F5) : (fPow5 a).toF = a.toF ^ 5 := by
  rw [fPow5, fMul_toF, fSq_toF, fSq_toF]; ring

theorem gAdd_toG (a b : G10) : (gAdd a b).toG = a.toG + b.toG := G10.toG_addM a b
theorem gSub_toG (a b : G10) : (gSub a b).toG = a.toG - b.toG := G10.toG_subM a b
theorem gNeg_toG (a : G10) : (gNeg a).toG = -a.toG := by
  rw [gNeg, gSub_toG, G10.toG_zero, zero_sub]
theorem gMul_toG (a b : G10) : (gMul a b).toG = a.toG * b.toG := G10.toG_mulM a b
theorem gMulF_toG (s : F5) (a : G10) : (gMulF s a).toG = algebraMap F G s.toF * a.toG := G10.toG_mulF5M s a
theorem gMulM_toG (s : M) (a : G10) : (gMulM s a).toG = toG s * a.toG := G10.toG_mulMM s a
theorem gSq_toG (a : G10) : (gSq a).toG = a.toG ^ 2 := by rw [gSq, gMul_toG, sq]
theorem gDbl_toG (a : G10) : (gDbl a).toG = 2 * a.toG ^ 2 - 1 := by
  rw [gDbl, gSub_toG, gMulM_toG, gSq_toG, G10.toG_one, map_ofNat]

theorem eval_ofFn_sum {K : Type} [Field K] {n : ℕ} (v : Fin n → K) (x : K) :
    (Polynomial.ofFn n v).eval x = ∑ i : Fin n, v i * x ^ i.val := by
  rw [ofFn_eq_sum_monomial, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial]

theorem coeff_ofFn_eq {K : Type} [Field K] {n : ℕ} (v : Fin n → K) (k : ℕ) :
    (Polynomial.ofFn n v).coeff k = if h : k < n then v ⟨k, h⟩ else 0 := by
  rw [ofFn_eq_sum_monomial]
  change lcoeff K k (∑ i : Fin n, monomial i.val (v i)) = _
  rw [map_sum]
  by_cases hk : k < n
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp [lcoeff_apply]
    · intro i _ hne
      have hne' : i.val ≠ k := fun h => hne (Fin.ext h)
      simp [lcoeff_apply, coeff_monomial, hne']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [dite_eq_right hk]
    exact Finset.sum_eq_zero fun i _ => by
      have hne : i.val ≠ k := by omega
      simp [lcoeff_apply, coeff_monomial, hne]

theorem fEval_ofFn {n : ℕ} (c : Fin n → F5) (x : F5) :
    (fEval (List.ofFn c) x).toF = (Polynomial.ofFn n (fun i => (c i).toF)).eval x.toF := by
  induction n with
  | zero => simp [fEval, F5.toF_zero]
  | succ n ih =>
    rw [List.ofFn_succ, fEval, fAdd_toF, fMul_toF, ih (fun i => c i.succ),
        eval_ofFn_sum, eval_ofFn_sum, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    apply congrArg ((c 0).toF + ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    exact mul_left_comm _ _ _

theorem gEval_ofFn {n : ℕ} (c : Fin n → G10) (x : G10) :
    (gEval (List.ofFn c) x).toG = (Polynomial.ofFn n (fun i => (c i).toG)).eval x.toG := by
  induction n with
  | zero => simp [gEval, G10.toG_zero]
  | succ n ih =>
    rw [List.ofFn_succ, gEval, gAdd_toG, gMul_toG, ih (fun i => c i.succ),
        eval_ofFn_sum, eval_ofFn_sum, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    apply congrArg ((c 0).toG + ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    exact mul_left_comm _ _ _

theorem f5_div_eq {a b q : F5} (hb : b ≠ F5.zero) (h : fMul q b = a) :
    a.toF / b.toF = q.toF := by
  have hbnz : b.toF ≠ 0 := fun hz => hb (F5.toF_injective (hz.trans F5.toF_zero.symm))
  rw [div_eq_iff hbnz, ← fMul_toF, h]

theorem g10_div_m {a : G10} {s sinv : M} (h : s * sinv = 1) :
    a.toG / toG s = (gMulM sinv a).toG := by
  have hsnz : toG s ≠ 0 := by
    intro hz
    have h1 : toG (s * sinv) = 1 := by rw [h, map_one]
    rw [map_mul, hz, zero_mul] at h1
    exact zero_ne_one h1
  rw [div_eq_iff hsnz, gMulM_toG, mul_right_comm, ← map_mul, mul_comm sinv s, h, map_one, one_mul]

theorem g10_div_4 (a : G10) :
    a.toG / 4 = (gMulM inv4M a).toG := by
  have h4 : (4 : G) = toG (4 : M) := (map_ofNat toG 4).symm
  rw [h4]
  exact g10_div_m four_mul_inv4M

theorem f5_outside_excluded {a : F5} (h : a.c1 ≠ 0 ∨ a.c2 ≠ 0 ∨ a.c3 ≠ 0 ∨ a.c4 ≠ 0) :
    a.toF ∉ Record.excluded := by
  intro hm
  unfold Record.excluded at hm
  rw [Finset.mem_image] at hm
  obtain ⟨m, _, heq⟩ := hm
  rw [← F5.toF_ofM] at heq
  have ha := F5.toF_injective heq
  rcases h with h1 | h2 | h3 | h4
  · exact h1 (congrArg F5.c1 ha.symm)
  · exact h2 (congrArg F5.c2 ha.symm)
  · exact h3 (congrArg F5.c3 ha.symm)
  · exact h4 (congrArg F5.c4 ha.symm)

theorem f5_toF_ne {a b : F5} (h : a ≠ b) : a.toF ≠ b.toF :=
  fun eq => h (F5.toF_injective eq)

/-! ### Part 2: Connecting `Payload.quinticBasis`, `Payload.limbs`, `readF`, `readG`, `decodeFAt`, `decodeGAt` to `F5`/`G10` -/

theorem quinticBasis_toF (a : F5) : Payload.quinticBasis a.toF = a.toVec := by
  have hfr := F5.fromF_toF a
  funext j
  have hdef : Payload.quinticBasis a.toF j =
      (AdjoinRoot.powerBasis quintic_irreducible.ne_zero).basis.repr a.toF
        (Fin.cast ((AdjoinRoot.powerBasis_dim quintic_irreducible.ne_zero).trans degree_f).symm j) := by
    rfl
  rw [hdef]
  fin_cases j
  · exact congrArg F5.c0 hfr
  · exact congrArg F5.c1 hfr
  · exact congrArg F5.c2 hfr
  · exact congrArg F5.c3 hfr
  · exact congrArg F5.c4 hfr

theorem quinticBasis_symm_eq_toF (a : F5) :
    Payload.quinticBasis.symm a.toVec = a.toF := by
  rw [← quinticBasis_toF a, Equiv.symm_apply_apply]

theorem limbs_toG (a : G10) :
    Payload.limbs a.toG = fun j => if j = 0 then a.lo.toVec else a.hi.toVec := by
  have hfr := G10.fromG_toG a
  have hdim : (AdjoinRoot.powerBasis field_tower.1.ne_zero).dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, quadratic, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  funext j
  have hdef : Payload.limbs a.toG j =
      Payload.quinticBasis ((AdjoinRoot.powerBasis field_tower.1.ne_zero).basis.repr a.toG
        (Fin.cast hdim.symm j)) := rfl
  rw [hdef]
  fin_cases j
  · simp only [Fin.zero_eta, ↓reduceIte]
    have hlo : F5.fromF ((AdjoinRoot.powerBasis field_tower.1.ne_zero).basis.repr a.toG
        (Fin.cast hdim.symm 0)) = a.lo := congrArg G10.lo hfr
    have h0 : (AdjoinRoot.powerBasis field_tower.1.ne_zero).basis.repr a.toG
        (Fin.cast hdim.symm 0) = a.lo.toF := by
      rw [← F5.toF_fromF ((AdjoinRoot.powerBasis field_tower.1.ne_zero).basis.repr a.toG _), hlo]
    rw [h0, quinticBasis_toF]
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
    have hhi : F5.fromF ((AdjoinRoot.powerBasis field_tower.1.ne_zero).basis.repr a.toG
        (Fin.cast hdim.symm 1)) = a.hi := congrArg G10.hi hfr
    have h1 : (AdjoinRoot.powerBasis field_tower.1.ne_zero).basis.repr a.toG
        (Fin.cast hdim.symm 1) = a.hi.toF := by
      rw [← F5.toF_fromF ((AdjoinRoot.powerBasis field_tower.1.ne_zero).basis.repr a.toG _), hhi]
    rw [h1, quinticBasis_toF]

theorem limbs_symm_eq_toG (a : G10) :
    Payload.limbs.symm (fun j => if j = 0 then a.lo.toVec else a.hi.toVec) = a.toG := by
  rw [← limbs_toG a, Equiv.symm_apply_apply]

def f5FromWords (w : Fin 5 → ℕ) : F5 :=
  ⟨(w 0 : M), (w 1 : M), (w 2 : M), (w 3 : M), (w 4 : M)⟩

def g10FromWords (w : Fin 10 → ℕ) : G10 :=
  ⟨f5FromWords (fun k => w ⟨k.val, by omega⟩),
   f5FromWords (fun k => w ⟨5 + k.val, by omega⟩)⟩

theorem decodeFAt_eq_toF (x : Bytes) (off : ℕ) :
    decodeFAt x off = (f5FromWords (fun k => Payload.word x (off + 4 * k.val))).toF := by
  unfold decodeFAt
  rw [← quinticBasis_symm_eq_toF]
  congr 1; funext k; fin_cases k <;> rfl

theorem readF_eq_toF (x : Bytes) (i : ℕ) :
    readF x i = (f5FromWords (fun k => Payload.word x (20 * i + 4 * k.val))).toF := by
  unfold readF
  rw [← quinticBasis_symm_eq_toF]
  congr 1; funext k; fin_cases k <;> rfl

theorem decodeGAt_eq_toG (x : Bytes) (off : ℕ) :
    decodeGAt x off = (g10FromWords (fun k => Payload.word x (off + 4 * k.val))).toG := by
  unfold decodeGAt
  rw [← limbs_symm_eq_toG]
  congr 1; funext j k; fin_cases j <;> fin_cases k <;> rfl

theorem readG_eq_toG (x : Bytes) (i : ℕ) :
    readG x i = (g10FromWords (fun k => Payload.word x (40 * i + 4 * k.val))).toG := by
  unfold readG
  rw [← limbs_symm_eq_toG]
  congr 1; funext j k; fin_cases j <;> fin_cases k <;> rfl

theorem payload_decode_eq_toG (x : Bytes) (i : Tail) :
    Payload.decode x i = (g10FromWords (fun k => Payload.word x (40 * i.val + 4 * k.val))).toG := by
  unfold Payload.decode Payload.offset
  rw [← limbs_symm_eq_toG]
  congr 1; funext j k; fin_cases j <;> fin_cases k <;> simp [g10FromWords, f5FromWords, F5.toVec]

/-! ### Part 3: Structural lemmas for `foldIn`, `foldRound`, `running`, `orderedResidual` -/

theorem foldIn_foldRound (x : Bytes) (b : G) :
    foldIn (foldRound x b).val = b := by
  unfold foldIn foldRound
  simp only [coeff_ofFn_eq]
  simp only [show 0 < 7 by decide, show 4 < 7 by decide, ↓reduceDIte,
    show 0 < 4 by decide, show ¬(4 < 4) by decide, ↓reduceIte]
  rw [add_sub_cancel, mul_div_cancel₀ _ four_ne_zero_G]

theorem eval_foldRound (x : Bytes) (b a : G10) (c : Fin 6 → G10)
    (hc : ∀ k : Fin 6, readG x k.val = (c k).toG) :
    let c4 := gSub (gMulM inv4M b) (c 0)
    (foldRound x b.toG).val.eval a.toG =
      (gEval [c 0, c 1, c 2, c 3, c4, c 4, c 5] a).toG := by
  intro c4
  let arr : Fin 7 → G10 := fun j => match j.val with
    | 0 => c 0 | 1 => c 1 | 2 => c 2 | 3 => c 3 | 4 => c4 | 5 => c 4 | _ => c 5
  have hfun : (fun j : Fin 7 => if j.val < 4 then readG x j.val
      else if j.val = 4 then b.toG / 4 - readG x 0 else readG x (j.val - 1)) =
      (fun j : Fin 7 => (arr j).toG) := by
    funext j
    fin_cases j
    · exact hc 0
    · exact hc 1
    · exact hc 2
    · exact hc 3
    · change b.toG / 4 - readG x 0 = c4.toG
      have hc0 : readG x 0 = (c 0).toG := hc 0
      rw [hc0, g10_div_4, ← gSub_toG]
    · exact hc 4
    · exact hc 5
  unfold foldRound
  dsimp only
  rw [hfun, ← gEval_ofFn]
  rfl

/-- Compute one `restore (skip c) start` evaluation in `F5`. -/
def stepSemF5 (raw : Fin 27 → F5) (cur r : F5) : F5 :=
  let sumRest := (List.ofFn (fun j : Fin 26 => raw j.succ)).foldl fAdd F5.zero
  let c1 := fSub cur (fAdd (fAdd (raw 0) (raw 0)) sumRest)
  fEval (raw 0 :: c1 :: List.ofFn (fun j : Fin 26 => raw j.succ)) r

private theorem foldl_fAdd_toF (l : List F5) (init : F5) :
    (l.foldl fAdd init).toF = init.toF + (l.map F5.toF).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, fAdd_toF, List.map_cons, List.sum_cons]
    ring

theorem eval_restore_sem (x : Bytes) (raw : Fin 27 → F5) (cur r : F5)
    (hraw : ∀ j : Fin 27, readF x j.val = (raw j).toF) :
    (IOP.Sequential.restore (sem x) cur.toF).val.eval r.toF = (stepSemF5 raw cur r).toF := by
  have hraw0 : readF x 0 = (raw 0).toF := hraw 0
  unfold IOP.Sequential.restore sem IOP.Sequential.skip IOP.boundary
  have hsum : (ofFn 28 (fun j : Fin 28 => if j.val = 1 then (0 : F) else readF x (j.val - 1))).eval 1 =
      (raw 0).toF + ((List.ofFn (fun j : Fin 26 => raw j.succ)).map F5.toF).sum := by
    rw [eval_ofFn_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [one_pow, mul_one, Fin.val_zero, Fin.val_succ, show (0 : ℕ) ≠ 1 by decide,
      ↓reduceIte, show (0 : ℕ) - 1 = 0 by decide, hraw0, zero_add]
    congr 1
    rw [List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, show ¬(j.val + 2 = 1) by omega, ↓reduceIte,
      show j.val + 2 - 1 = j.val + 1 by omega]
    exact hraw j.succ
  have hev0 : (ofFn 28 (fun j : Fin 28 => if j.val = 1 then (0 : F) else readF x (j.val - 1))).eval 0 =
      (raw 0).toF := by
    rw [eval_ofFn_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
      show (0 : ℕ) - 1 = 0 by decide, hraw0]
    have hrest : ∑ j : Fin 27, (if j.succ.val = 1 then (0 : F) else readF x (j.succ.val - 1)) * (0 : F) ^ j.succ.val = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [Fin.val_succ, zero_pow (Nat.succ_ne_zero _), mul_zero]
    rw [hrest, add_zero]
  let sumRest := (List.ofFn (fun j : Fin 26 => raw j.succ)).foldl fAdd F5.zero
  let c1 := fSub cur (fAdd (fAdd (raw 0) (raw 0)) sumRest)
  have hc1 : c1.toF = cur.toF - ((ofFn 28 (fun j : Fin 28 => if j.val = 1 then (0 : F) else readF x (j.val - 1))).eval 0 +
      (ofFn 28 (fun j : Fin 28 => if j.val = 1 then (0 : F) else readF x (j.val - 1))).eval 1) := by
    rw [hev0, hsum]
    simp only [c1, sumRest, fSub_toF, fAdd_toF, foldl_fAdd_toF, F5.toF_zero, zero_add]
    ring
  let full : Fin 28 → F5 := fun j =>
    if j.val = 0 then raw 0 else if j.val = 1 then c1 else raw ⟨j.val - 1, by omega⟩
  have hpoly : (ofFn 28 (fun j : Fin 28 => if j.val = 1 then (0 : F) else readF x (j.val - 1))) + C c1.toF * X =
      ofFn 28 (fun j => (full j).toF) := by
    apply Polynomial.ext
    intro k
    rw [coeff_add, coeff_C_mul_X, coeff_ofFn_eq, coeff_ofFn_eq]
    by_cases hk : k < 28
    · rw [dite_eq_left hk, dite_eq_left hk]
      cases k with
      | zero => simp [full, hraw0]
      | succ k =>
        cases k with
        | zero => simp [full]
        | succ k =>
          simp only [full, show ¬(k + 2 = 0) by omega, show ¬(k + 2 = 1) by omega,
            ↓reduceIte, show k + 2 - 1 = k + 1 by omega, add_zero]
          exact hraw ⟨k + 1, by omega⟩
    · rw [dite_eq_right hk, dite_eq_right hk]
      simp [show k ≠ 1 by omega]
  have heq_p : (ofFn 28 (fun j : Fin 28 => if j.val = 1 then (0 : F) else readF x (j.val - 1))) +
      C (cur.toF - ((ofFn 28 (fun j : Fin 28 => if j.val = 1 then (0 : F) else readF x (j.val - 1))).eval 0 +
        (ofFn 28 (fun j : Fin 28 => if j.val = 1 then (0 : F) else readF x (j.val - 1))).eval 1)) * X =
      ofFn 28 (fun j => (full j).toF) := by
    rw [← hc1, hpoly]
  dsimp only
  rw [heq_p]
  have hl : List.ofFn full = raw 0 :: c1 :: List.ofFn (fun k : Fin 26 => raw k.succ) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.length_ofFn] at hi
      rw [List.getElem_ofFn]
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i =>
          simp only [full, show ¬(i + 2 = 0) by omega, show ¬(i + 2 = 1) by omega, ↓reduceIte,
            List.getElem_cons_succ, List.getElem_ofFn]
          congr 1
  rw [← fEval_ofFn, hl]
  rfl

/-- Compute one `restore (quad x) cur` evaluation in `G10`. -/
def stepQuadG10 (c0 c2 cur r : G10) : G10 :=
  let c1 := gSub cur (gAdd (gAdd c0 c0) c2)
  gEval [c0, c1, c2] r

theorem eval_restore_quad (x : Bytes) (c0 c2 cur r : G10)
    (h0 : readG x 0 = c0.toG) (h2 : readG x 1 = c2.toG) :
    (IOP.Sequential.restore (quad x) cur.toG).val.eval r.toG = (stepQuadG10 c0 c2 cur r).toG := by
  unfold IOP.Sequential.restore quad IOP.Sequential.skip IOP.boundary
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_ofFn_sum]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (0 : ℕ) ≠ 1 by decide,
    show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, show (0 : ℕ) - 1 = 0 by decide,
    show (2 : ℕ) - 1 = 1 by decide, h0, h2, pow_zero, pow_one, mul_one, mul_zero,
    zero_mul, add_zero, one_pow]
  simp only [stepQuadG10, gEval, gAdd_toG, gSub_toG, gMul_toG, G10.toG_zero]
  ring

theorem orderedResidual_zero {K : Type} [Field K] (ord : Fin 21 → Line₁) (v : Line₁ → K)
    (h : ∀ j : Fin 21, v (ord j) = 0) (r : K) :
    (orderedResidual ord v).eval r = 0 := by
  unfold orderedResidual
  rw [eval_ofFn_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [h j, zero_mul]

/-! ### Part 4: Opening `rawFoldPhi`, `left`, `v2Inv₁`, `rightValue` in `G10` -/

def batchG10 (g : Fin 29 → G10) (v : Fin 30 → F5) : G10 :=
  (List.ofFn (fun j : Fin 29 => gMulF (v j.succ) (g j))).foldl gAdd (G10.ofF5 (v 0))

private theorem foldl_gAdd_toG (l : List G10) (init : G10) :
    (l.foldl gAdd init).toG = init.toG + (l.map G10.toG).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, gAdd_toG, List.map_cons, List.sum_cons]
    ring

theorem batchG10_toG (g : Fin 29 → G10) (v : Fin 30 → F5) :
    (batchG10 g v).toG =
      IOP.batch (fun j => (g j).toG) (fun c => algebraMap F G (v c).toF) := by
  unfold batchG10 IOP.batch
  rw [foldl_gAdd_toG, G10.toG_ofF5, List.map_ofFn, List.sum_ofFn]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.comp_apply, gMulF_toG, smul_eq_mul, mul_comm]

/-- Computable `rawFoldPhi` in `G10`, taking pre-checked inverses `invX`, `invY` of `xu`, `yu`. -/
def rawFoldPhiG10 (invX invY : M) (b0 b1 b2 b3 : G10) : Fin 4 → G10 :=
  fun j => match j.val with
    | 0 => gMulM inv4M (gAdd (gAdd (gAdd b0 b1) b2) b3)
    | 1 => gMulM (inv4M * invY) (gAdd (gSub (gSub b0 b1) b2) b3)
    | 2 => gMulM (inv4M * invX) (gSub (gSub (gAdd b0 b1) b2) b3)
    | _ => gMulM (inv4M * invX * invY) (gSub (gAdd (gSub b0 b1) b2) b3)

theorem rawFoldPhiG10_toG (u : Line₁) (xu yu invX invY : M)
    (hpt : fibrePt u = (xu, yu)) (hx : xu * invX = 1) (hy : yu * invY = 1)
    (b : Lane → G10) (j : Lane) :
    rawFoldPhi u (fun s => (b s).toG) j = (rawFoldPhiG10 invX invY (b 0) (b 1) (b 2) (b 3) j).toG := by
  have h4 := four_mul_inv4M
  have h4g : (4 : G) = toG (4 : M) := (map_ofNat toG 4).symm
  unfold rawFoldPhi rawFoldPhiG10
  rw [hpt]
  fin_cases j
  · dsimp only [Fin.zero_eta, Fin.val_zero]
    rw [ite_eq_left rfl, ← gAdd_toG, ← gAdd_toG, ← gAdd_toG, g10_div_4]; rfl
  · dsimp only [Fin.mk_one, Fin.val_one]
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    have hden : (4 : G) * toG yu = toG (4 * yu) := by rw [h4g, map_mul]
    rw [hden, ← gSub_toG, ← gSub_toG, ← gAdd_toG]
    exact g10_div_m (by rw [show 4 * yu * (inv4M * invY) = (4 * inv4M) * (yu * invY) by ring, h4, hy, mul_one])
  · dsimp only [Fin.reduceFinMk, Fin.val_two]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    have hden : (4 : G) * toG xu = toG (4 * xu) := by rw [h4g, map_mul]
    rw [hden, ← gAdd_toG, ← gSub_toG, ← gSub_toG]
    exact g10_div_m (by rw [show 4 * xu * (inv4M * invX) = (4 * inv4M) * (xu * invX) by ring, h4, hx, mul_one])
  · dsimp only [Fin.reduceFinMk]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    have hden : (4 : G) * toG xu * toG yu = toG (4 * xu * yu) := by rw [h4g, map_mul, map_mul]
    rw [hden, ← gSub_toG, ← gAdd_toG, ← gSub_toG]
    exact g10_div_m (by rw [show 4 * xu * yu * (inv4M * invX * invY) = (4 * inv4M) * (xu * invX) * (yu * invY) by ring, h4, hx, hy, mul_one, mul_one])

/-- Computable `v2Inv₁` in `G10`, taking pre-checked inverses `invX`, `invY`, `invZ` of `lx`, `ly`, `lz`. -/
def inv1G10 (invX invY invZ : M) (a0 a1 a2 a3 : G10) : Fin 4 → G10 :=
  let d01 := gMulM invX (gSub a0 a1)
  let d32 := gMulM invY (gSub a3 a2)
  fun j => match j.val with
    | 0 => gMulM inv4M (gAdd (gAdd a0 a1) (gAdd a2 a3))
    | 1 => gMulM inv4M (gAdd d01 d32)
    | 2 => gMulM (inv4M * invZ) (gSub (gAdd a0 a1) (gAdd a2 a3))
    | _ => gMulM (inv4M * invZ) (gSub d01 d32)

theorem inv1G10_toG (v : Line₂) (lx ly lz invX invY invZ : M)
    (hlx : lineX v = lx) (hly : lineY v = ly) (hlz : lineZ v = lz)
    (hx : lx * invX = 1) (hy : ly * invY = 1) (hz : lz * invZ = 1)
    (a : Lane → G10) (j : Lane) :
    v2Geometry.inv₁ v (fun s => (a s).toG) j = (inv1G10 invX invY invZ (a 0) (a 1) (a 2) (a 3) j).toG := by
  have h4 := four_mul_inv4M
  have h4g : (4 : G) = toG (4 : M) := (map_ofNat toG 4).symm
  change inv₁Fun (toG (lineX v)) (toG (lineY v)) (toG (lineZ v)) (fun s => (a s).toG) j = _
  rw [hlx, hly, hlz]
  unfold inv₁Fun inv1G10
  fin_cases j
  · dsimp only [Fin.zero_eta, Fin.val_zero]
    rw [ite_eq_left rfl, ← gAdd_toG, ← gAdd_toG, ← gAdd_toG, g10_div_4]; rfl
  · dsimp only [Fin.mk_one, Fin.val_one]
    rw [ite_eq_right (by decide), ite_eq_left rfl, ← gSub_toG, ← gSub_toG,
        g10_div_m hx, g10_div_m hy, ← gAdd_toG, g10_div_4]; rfl
  · dsimp only [Fin.reduceFinMk, Fin.val_two]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    have hden : (4 : G) * toG lz = toG (4 * lz) := by rw [h4g, map_mul]
    rw [hden, ← gAdd_toG, ← gAdd_toG, ← gSub_toG]
    exact g10_div_m (by rw [show 4 * lz * (inv4M * invZ) = (4 * inv4M) * (lz * invZ) by ring, h4, hz, mul_one])
  · dsimp only [Fin.reduceFinMk]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    have hden : (4 : G) * toG lz = toG (4 * lz) := by rw [h4g, map_mul]
    rw [hden, ← gSub_toG, ← gSub_toG, g10_div_m hx, g10_div_m hy, ← gSub_toG]
    exact g10_div_m (by rw [show 4 * lz * (inv4M * invZ) = (4 * inv4M) * (lz * invZ) by ring, h4, hz, mul_one])

theorem mix_eq_gEval {I : Type} (c : Lane → I → G) (a : G10) (i : I) (v : Fin 4 → G10)
    (hv : ∀ k : Fin 4, c k i = (v k).toG) :
    mix c a.toG i = (gEval [v 0, v 1, v 2, v 3] a).toG := by
  unfold mix
  rw [Fin.sum_univ_four]
  have h3 : (3 : Lane).val = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, hv 0, hv 1, hv 2, hv 3,
    gEval, gAdd_toG, gMul_toG, G10.toG_zero]
  ring

/-! ### Part 5: Closed-form `Cube.evaluate` and `dual` factorization lemmas -/

theorem cube_evaluate_add {K : Type} [Field K] :
    ∀ {n : ℕ} (u v : Cube.Vector K n) (r : Fin n → K),
      Cube.evaluate n (u + v) r = Cube.evaluate n u r + Cube.evaluate n v r
  | 0, u, v, _ => rfl
  | n + 1, u, v, r => by
    simp only [Cube.evaluate]
    have hl : Cube.lower (u + v) (r 0) = Cube.lower u (r 0) + Cube.lower v (r 0) := by
      funext j
      change eval (r 0) (C (u _ + v _) + C ((u _ + v _) - (u _ + v _)) * X) =
        eval (r 0) (C (u _) + C (u _ - u _) * X) + eval (r 0) (C (v _) + C (v _ - v _) * X)
      simp only [eval_add, eval_mul, eval_C, eval_X]
      ring
    rw [hl, cube_evaluate_add]

theorem cube_evaluate_smul {K : Type} [Field K] :
    ∀ {n : ℕ} (c : K) (u : Cube.Vector K n) (r : Fin n → K),
      Cube.evaluate n (c • u) r = c * Cube.evaluate n u r
  | 0, c, u, _ => rfl
  | n + 1, c, u, r => by
    simp only [Cube.evaluate]
    have hl : Cube.lower (c • u) (r 0) = c • Cube.lower u (r 0) := by
      funext j
      change eval (r 0) (C (c * u _) + C (c * u _ - c * u _) * X) =
        c * eval (r 0) (C (u _) + C (u _ - u _) * X)
      simp only [eval_add, eval_mul, eval_C, eval_X]
      ring
    rw [hl, cube_evaluate_smul]

theorem cube_evaluate_sum {K : Type} [Field K] {α : Type} (s : Finset α) {n : ℕ}
    (f : α → Cube.Vector K n) (r : Fin n → K) :
    Cube.evaluate n (fun i => ∑ a ∈ s, f a i) r = ∑ a ∈ s, Cube.evaluate n (f a) r := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : (fun _ : Fin (2 ^ n) => (0 : K)) = (0 : K) • (fun _ => (0 : K)) := by funext _; simp
    simp only [Finset.sum_empty]
    rw [hz, cube_evaluate_smul, zero_mul]
  | insert a s ha ih =>
    have hfun : (fun i => ∑ b ∈ insert a s, f b i) = f a + (fun i => ∑ b ∈ s, f b i) := by
      funext i; exact Finset.sum_insert ha
    rw [hfun, cube_evaluate_add, ih, Finset.sum_insert ha]

/-- Closed-form `Cube.evaluate` on any `n`-bit tensor product vector (LSB = coordinate `0`). -/
theorem cube_evaluate_prod {K : Type} [Field K] :
    ∀ {n : ℕ} (lo hi r : Fin n → K),
      Cube.evaluate n (fun j => ∏ b : Fin n, if j.val.testBit b.val then hi b else lo b) r =
        ∏ b : Fin n, ((1 - r b) * lo b + r b * hi b)
  | 0, _, _, _ => by simp [Cube.evaluate]
  | n + 1, lo, hi, r => by
    rw [Cube.evaluate, Fin.prod_univ_succ]
    have hlow : Cube.lower (fun j : Fin (2 ^ (n + 1)) =>
          ∏ b : Fin (n + 1), if j.val.testBit b.val then hi b else lo b) (r 0) =
        ((1 - r 0) * lo 0 + r 0 * hi 0) •
          (fun j : Fin (2 ^ n) => ∏ b : Fin n, if j.val.testBit b.val then Fin.tail hi b else Fin.tail lo b) := by
      funext j
      simp only [Cube.lower, Cube.sectionAt, Pi.smul_apply, smul_eq_mul, eval_add, eval_mul, eval_C, eval_X]
      have h0 : (finProdFinEquiv (m := 2 ^ n) (n := 2) (j, (0 : Fin 2))).val = 2 * j.val := by
        simp [finProdFinEquiv, Nat.mul_comm]
      have h1 : (finProdFinEquiv (m := 2 ^ n) (n := 2) (j, (1 : Fin 2))).val = 2 * j.val + 1 := by
        simp [finProdFinEquiv]; omega
      rw [h0, h1, Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.testBit_zero, Nat.mul_mod_right,
        show (0 : ℕ) ≠ 1 by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.mul_add_mod_self_left, show (1 : ℕ) % 2 = 1 by decide, decide_true,
        Nat.testBit_succ, Fin.tail]
      have hd0 : 2 * j.val / 2 = j.val := Nat.mul_div_cancel_left _ (by decide)
      have hd1 : (2 * j.val + 1) / 2 = j.val := by omega
      simp only [hd0, hd1]
      ring
    rw [hlow, cube_evaluate_smul, cube_evaluate_prod (Fin.tail lo) (Fin.tail hi) (Fin.tail r)]
    rfl

/-- Closed-form `Cube.evaluate 6` of `queryWeight v` (`NpolyK G 6` at `zNode v`). -/
theorem cube_evaluate_queryWeight (s : Payment.Statement) (v : Line₂) (r : Fin 6 → G) :
    Cube.evaluate 6 ((Payment.Pin3.completeAir s v2Geometry).queryWeight v) r =
      ∏ b : Fin 6, ((1 - r b) + r b * (Dpoly G b.val).eval (toG (zNode v))) := by
  have hqw : (Payment.Pin3.completeAir s v2Geometry).queryWeight v =
      fun j : Tail => ∏ b : Fin 6, if j.val.testBit b.val then (Dpoly G b.val).eval (toG (zNode v)) else 1 := by
    funext j
    change ((lastBasis G).poly (Pi.single j (1 : G))).eval (toG (zNode v)) = _
    have hq := v2Geometry_queryWeight_eq s v j
    change ((lastBasis G).poly (Pi.single j (1 : G))).eval (toG (zNode v)) = _ at hq
    rw [hq]
    unfold NpolyK
    rw [eval_prod, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun b _ => ?_
    split <;> simp
  rw [hqw]
  exact (cube_evaluate_prod (fun _ : Fin 6 => (1 : G))
    (fun b : Fin 6 => (Dpoly G b.val).eval (toG (zNode v))) r).trans
    (Finset.prod_congr rfl fun b _ => by rw [mul_one])

/-- Recursive computable `Cube.evaluate` on `Fin (2^k) → G10`. -/
def cubeEvalG10 : (k : ℕ) → (Fin (2 ^ k) → G10) → (Fin k → G10) → G10
  | 0, v, _ => v 0
  | k + 1, v, r =>
    cubeEvalG10 k (fun j =>
      let a := v ⟨2 * j.val, by have := j.isLt; rw [pow_succ'] at *; omega⟩
      let b := v ⟨2 * j.val + 1, by have := j.isLt; rw [pow_succ'] at *; omega⟩
      gAdd a (gMul (gSub b a) (r 0))) (Fin.tail r)

theorem cubeEvalG10_toG :
    ∀ (k : ℕ) (v : Fin (2 ^ k) → G10) (r : Fin k → G10),
      Cube.evaluate k (fun i => (v i).toG) (fun i => (r i).toG) = (cubeEvalG10 k v r).toG
  | 0, _, _ => rfl
  | k + 1, v, r => by
    rw [Cube.evaluate, cubeEvalG10]
    have hlow : Cube.lower (fun i => (v i).toG) (r 0).toG =
        fun j : Fin (2 ^ k) =>
          (gAdd (v ⟨2 * j.val, by have := j.isLt; rw [pow_succ'] at *; omega⟩)
            (gMul (gSub (v ⟨2 * j.val + 1, by have := j.isLt; rw [pow_succ'] at *; omega⟩)
              (v ⟨2 * j.val, by have := j.isLt; rw [pow_succ'] at *; omega⟩)) (r 0))).toG := by
      funext j
      simp only [Cube.lower, Cube.sectionAt, eval_add, eval_mul, eval_C, eval_X,
        gAdd_toG, gMul_toG, gSub_toG]
      have h0 : finProdFinEquiv (m := 2 ^ k) (n := 2) (j, (0 : Fin 2)) =
          ⟨2 * j.val, by have := j.isLt; rw [pow_succ'] at *; omega⟩ :=
        Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm])
      have h1 : finProdFinEquiv (m := 2 ^ k) (n := 2) (j, (1 : Fin 2)) =
          ⟨2 * j.val + 1, by have := j.isLt; rw [pow_succ'] at *; omega⟩ :=
        Fin.ext (by simp [finProdFinEquiv]; omega)
      rw [h0, h1]
      rfl
    rw [hlow]
    exact cubeEvalG10_toG k _ (Fin.tail r)

/-- Linearity of `dual`. -/
theorem dual_add {I K : Type} [Field K] (a : K) (u v : Block I K) :
    IOP.dual a (u + v) = IOP.dual a u + IOP.dual a v := by
  funext i; simp only [IOP.dual, Pi.add_apply]; ring

theorem dual_smul {I K : Type} [Field K] (a c : K) (u : Block I K) :
    IOP.dual a (c • u) = c • IOP.dual a u := by
  funext i; simp only [IOP.dual, Pi.smul_apply, smul_eq_mul]; ring

theorem dual_sum {I K α : Type} [Field K] (a : K) (s : Finset α) (f : α → Block I K) :
    IOP.dual a (fun p => ∑ k ∈ s, f k p) = fun i => ∑ k ∈ s, IOP.dual a (f k) i := by
  funext i
  simp only [IOP.dual, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]

/-- Double dual of a separable product `f(t) * g(a) * h(b)` factors cleanly. -/
theorem dual_dual_sep {K : Type} [Field K] (a0 a1 : K)
    (f : Tail → K) (g h : Lane → K) :
    IOP.dual a1 (IOP.dual a0 (fun r : IOP.Row => f r.1.1 * g r.1.2 * h r.2)) =
      ((h 0 + a0 * h 3 + a0 ^ 2 * h 2 + a0 ^ 3 * h 1) / 4 *
       ((g 0 + a1 * g 3 + a1 ^ 2 * g 2 + a1 ^ 3 * g 1) / 4)) • f := by
  funext t
  simp only [IOP.dual, Pi.smul_apply, smul_eq_mul]
  ring

/-- Computable dual contraction of a `Fin 4 → G10` lane vector at `a : G10`. -/
def dual4G10 (a : G10) (h0 h1 h2 h3 : G10) : G10 :=
  let a2 := gSq a
  let a3 := gMul a2 a
  gMulM inv4M (gAdd (gAdd h0 (gMul a h3)) (gAdd (gMul a2 h2) (gMul a3 h1)))

theorem dual4G10_toG (a h0 h1 h2 h3 : G10) :
    (h0.toG + a.toG * h3.toG + a.toG ^ 2 * h2.toG + a.toG ^ 3 * h1.toG) / 4 =
      (dual4G10 a h0 h1 h2 h3).toG := by
  unfold dual4G10
  rw [← g10_div_4, gAdd_toG, gAdd_toG, gAdd_toG, gMul_toG, gMul_toG, gMul_toG, gMul_toG, gSq_toG]
  ring

/-- Closed-form evaluation of `Cube.evaluate 6 (dual a1 (dual a0 (oodWeight v2Geometry t))) r`. -/
theorem cube_eval_oodWeight (t : F) (a0 a1 : G) (r : Fin 6 → G) :
    let x : G := (1 - eHom t ^ 2) / (1 + eHom t ^ 2)
    let y : G := (2 * eHom t) / (1 + eHom t ^ 2)
    let d1 : G := 2 * x ^ 2 - 1
    let d2 : G := 2 * d1 ^ 2 - 1
    Cube.evaluate 6 (IOP.dual a1 (IOP.dual a0 (Payment.oodWeight v2Geometry t))) r =
      ((1 + a0 * (x * y) + a0 ^ 2 * x + a0 ^ 3 * y) / 4 *
       ((1 + a1 * (d1 * d2) + a1 ^ 2 * d2 + a1 ^ 3 * d1) / 4)) *
      ∏ b : Fin 6, ((1 - r b) + r b * (Dpoly G (3 + b.val)).eval x) := by
  intro x y d1 d2
  let f : Tail → G := fun t' => (NpolyK G 6 t'.val).eval ((Dpoly G 3).eval x)
  let g : Lane → G := fun a => (NpolyK G 2 a.val).eval d1
  let h : Lane → G := laneFactor x y
  have hsep : Payment.oodWeight v2Geometry t = fun row : IOP.Row => f row.1.1 * g row.1.2 * h row.2 := by
    funext ⟨⟨t', a⟩, b⟩
    rw [v2Geometry_oodWeight_eq t (t', a) b]
    have hsplit : (NpolyK G 8 (4 * t'.val + a.val)).eval d1 = f t' * g a := by
      unfold f g NpolyK
      have hr8 : range 8 = range 2 ∪ (range 6).image (· + 2) := by decide
      have hdisj : Disjoint (range 2) ((range 6).image (· + 2)) := by decide
      rw [hr8, Finset.prod_union hdisj, eval_mul, Finset.prod_image (fun _ _ _ _ h => by omega)]
      rw [mul_comm, eval_prod, eval_prod, eval_prod, eval_prod]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => ?_
        have ha : a.val < 4 := a.isLt
        have hbit : (4 * t'.val + a.val).testBit (k + 2) = t'.val.testBit k := by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow,
            show 2 ^ (k + 2) = 4 * 2 ^ k by rw [pow_add]; ring, ← Nat.div_div_eq_div_mul]
          rw [show (4 * t'.val + a.val) / 4 = t'.val by omega]
        rw [hbit]
        split
        · have hd1 : d1 = (Dpoly G 1).eval x := by
            simp only [Dpoly, dblPoly, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, d1]
          rw [hd1, ← eval_comp, Dpoly_comp 1 (k + 2), ← eval_comp, Dpoly_comp 3 k,
              show 1 + (k + 2) = 3 + k by omega]
        · simp
      · refine Finset.prod_congr rfl fun k hk => ?_
        have hk2 : k < 2 := Finset.mem_range.mp hk
        have ha : a.val < 4 := a.isLt
        have hbit : (4 * t'.val + a.val).testBit k = a.val.testBit k := by
          interval_cases k <;> simp [Nat.testBit] <;> omega
        rw [hbit]
    rw [hsplit]
    ring
  rw [hsep, dual_dual_sep a0 a1 f g h, cube_evaluate_smul]
  have h1 : h 0 = 1 ∧ h 1 = y ∧ h 2 = x ∧ h 3 = x * y := by simp [h, laneFactor]
  have h2 : g 0 = 1 ∧ g 1 = d1 ∧ g 2 = d2 ∧ g 3 = d1 * d2 := by
    have ht01 : (0 : ℕ).testBit 1 = false := by decide
    have ht11 : (1 : ℕ).testBit 1 = false := by decide
    have ht21 : (2 : ℕ).testBit 1 = true := by decide
    have ht31 : (3 : ℕ).testBit 1 = true := by decide
    have hd0 : (Dpoly G 0).eval d1 = d1 := by simp [Dpoly]
    have hd1' : (Dpoly G 1).eval d1 = d2 := by
      simp [Dpoly, dblPoly, d2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [g, NpolyK, Finset.prod_range_succ, ht01]
    · simp [g, NpolyK, Finset.prod_range_succ, ht11, hd0]
    · simp [g, NpolyK, Finset.prod_range_succ, ht21, hd1']
    · simp [g, NpolyK, Finset.prod_range_succ, ht31, hd0, hd1']
  rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]
  congr 1
  have hfun : f = fun t' : Tail => ∏ b : Fin 6, if t'.val.testBit b.val then (Dpoly G (3 + b.val)).eval x else 1 := by
    funext t'
    unfold f NpolyK
    rw [eval_prod, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun b _ => ?_
    split
    · rw [← eval_comp, Dpoly_comp 3 b.val]
    · simp
  rw [hfun]
  exact (cube_evaluate_prod (fun _ : Fin 6 => (1 : G))
    (fun b : Fin 6 => (Dpoly G (3 + b.val)).eval x) r).trans
    (Finset.prod_congr rfl fun b _ => by rw [mul_one])

private theorem testBit_eq_of_div {a b i j : ℕ} (h : a / 2 ^ i % 2 = b / 2 ^ j % 2) :
    a.testBit i = b.testBit j := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  rw [h]

private theorem row_bits (t0 t1 t2 b a : ℕ)
    (ht0 : t0 < 4) (ht1 : t1 < 4) (ht2 : t2 < 4) (hb : b < 4) (ha : a < 4) :
    let t := t0 + 4 * t1 + 16 * t2
    let N := t1 + 4 * (t2 + 4 * (t0 + 4 * (b + 4 * a)))
    N.testBit 9 = a.testBit 1 ∧ N.testBit 8 = a.testBit 0 ∧
    N.testBit 7 = b.testBit 1 ∧ N.testBit 6 = b.testBit 0 ∧
    N.testBit 5 = t.testBit 1 ∧ N.testBit 4 = t.testBit 0 ∧
    N.testBit 3 = t.testBit 5 ∧ N.testBit 2 = t.testBit 4 ∧
    N.testBit 1 = t.testBit 3 ∧ N.testBit 0 = t.testBit 2 := by
  intro t N
  have hN : N = t1 + 4 * t2 + 16 * t0 + 64 * b + 256 * a := by dsimp only [N]; ring
  refine ⟨testBit_eq_of_div (by change N / 512 % 2 = a / 2 % 2; rw [hN]; omega),
    testBit_eq_of_div (by change N / 256 % 2 = a / 1 % 2; rw [hN]; omega),
    testBit_eq_of_div (by change N / 128 % 2 = b / 2 % 2; rw [hN]; omega),
    testBit_eq_of_div (by change N / 64 % 2 = b / 1 % 2; rw [hN]; omega),
    testBit_eq_of_div (by
      change N / 32 % 2 = t / 2 % 2
      have h1 : N / 32 = t0 / 2 + 2 * b + 8 * a := by rw [hN]; omega
      have h2 : t / 2 = t0 / 2 + 2 * t1 + 8 * t2 := by dsimp only [t]; omega
      rw [h1, h2]; omega),
    testBit_eq_of_div (by
      change N / 16 % 2 = t / 1 % 2
      have h1 : N / 16 = t0 + 4 * b + 16 * a := by rw [hN]; omega
      have h2 : t / 1 = t0 + 4 * t1 + 16 * t2 := by dsimp only [t]; omega
      rw [h1, h2]; omega),
    testBit_eq_of_div (by
      change N / 8 % 2 = t / 32 % 2
      have h1 : N / 8 = t2 / 2 + 2 * t0 + 8 * b + 32 * a := by rw [hN]; omega
      have h2 : t / 32 = t2 / 2 := by dsimp only [t]; omega
      rw [h1, h2]; omega),
    testBit_eq_of_div (by
      change N / 4 % 2 = t / 16 % 2
      have h1 : N / 4 = t2 + 4 * t0 + 16 * b + 64 * a := by rw [hN]; omega
      have h2 : t / 16 = t2 := by dsimp only [t]; omega
      rw [h1, h2]; omega),
    testBit_eq_of_div (by
      change N / 2 % 2 = t / 8 % 2
      have h1 : N / 2 = t1 / 2 + 2 * t2 + 8 * t0 + 32 * b + 128 * a := by rw [hN]; omega
      have h2 : t / 8 = t1 / 2 + 2 * t2 := by dsimp only [t]; omega
      rw [h1, h2]; omega),
    testBit_eq_of_div (by
      change N / 1 % 2 = t / 4 % 2
      have h1 : N / 1 = t1 + 4 * t2 + 16 * t0 + 64 * b + 256 * a := by rw [hN]; omega
      have h2 : t / 4 = t1 + 4 * t2 := by dsimp only [t]; omega
      rw [h1, h2]; omega)⟩

/-- Closed-form evaluation of `Cube.evaluate 6 (dual a1 (dual a0 (semantic weight r_idx))) r`
for `r_idx ∈ {0, 1, 2}`: `V2.ZK.Concrete.row` maps `(t, a, b)` to a 10-bit tensor product! -/
theorem cube_eval_semWeight (u : Fin 10 → G) (a0 a1 : G) (r : Fin 6 → G) :
    let bitFac (k : Fin 10) (bit : Bool) : G := if bit then u k else 1 - u k
    let h (b : Lane) : G := bitFac 3 (b.val.testBit 0) * bitFac 2 (b.val.testBit 1)
    let g (a : Lane) : G := bitFac 1 (a.val.testBit 0) * bitFac 0 (a.val.testBit 1)
    let lo (k : Fin 6) : G := match k.val with
      | 0 => 1 - u 5 | 1 => 1 - u 4 | 2 => 1 - u 9 | 3 => 1 - u 8 | 4 => 1 - u 7 | _ => 1 - u 6
    let hi (k : Fin 6) : G := match k.val with
      | 0 => u 5 | 1 => u 4 | 2 => u 9 | 3 => u 8 | 4 => u 7 | _ => u 6
    Cube.evaluate 6 (IOP.dual a1 (IOP.dual a0 (fun row : IOP.Row =>
      ∏ i : Fin 10, if (V2.ZK.Concrete.row (Payment.number row).val).testBit (9 - i.val)
        then u i else 1 - u i))) r =
      ((h 0 + a0 * h 3 + a0 ^ 2 * h 2 + a0 ^ 3 * h 1) / 4 *
       ((g 0 + a1 * g 3 + a1 ^ 2 * g 2 + a1 ^ 3 * g 1) / 4)) *
      ∏ k : Fin 6, ((1 - r k) * lo k + r k * hi k) := by
  intro bitFac h g lo hi
  let f : Tail → G := fun t => ∏ k : Fin 6, if t.val.testBit k.val then hi k else lo k
  have hsep : (fun row : IOP.Row =>
        ∏ i : Fin 10, if (V2.ZK.Concrete.row (Payment.number row).val).testBit (9 - i.val)
          then u i else 1 - u i) =
      fun row : IOP.Row => f row.1.1 * g row.1.2 * h row.2 := by
    funext ⟨⟨t, a⟩, b⟩
    have hnum : (Payment.number ((t, a), b)).val = b.val + 4 * (a.val + 4 * t.val) := by
      simp [Payment.number, finProdFinEquiv]
    have hrow : V2.ZK.Concrete.row (b.val + 4 * (a.val + 4 * t.val)) =
        (t.val / 4 % 4) + 4 * ((t.val / 16) + 4 * ((t.val % 4) + 4 * (b.val + 4 * a.val))) := by
      have ht := t.isLt; have ha := a.isLt; have hb := b.isLt
      have h1 : b.val + 4 * (a.val + 4 * t.val) =
          Payment.digits b.val a.val (t.val % 4) (t.val / 4 % 4) (t.val / 16) := by
        unfold Payment.digits; omega
      rw [h1, Payment.swap _ _ _ _ _ hb ha (by omega) (by omega) (by omega)]
      rfl
    rw [hnum, hrow]
    have ht := t.isLt; have ha := a.isLt; have hb := b.isLt
    have ht_eq : t.val % 4 + 4 * (t.val / 4 % 4) + 16 * (t.val / 16) = t.val := by omega
    have hbits := row_bits (t.val % 4) (t.val / 4 % 4) (t.val / 16) b.val a.val
      (by omega) (by omega) (by omega) hb ha
    dsimp only at hbits
    rw [ht_eq] at hbits
    obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := hbits
    have hprod10 (fn : Fin 10 → G) :
        ∏ i : Fin 10, fn i = fn 0 * fn 1 * fn 2 * fn 3 * fn 4 * fn 5 * fn 6 * fn 7 * fn 8 * fn 9 := by
      simp [Fin.prod_univ_succ, mul_assoc]
    rw [hprod10]
    dsimp only [f]
    rw [Fin.prod_univ_six]
    have hv : (0 : Fin 10).val = 0 ∧ (1 : Fin 10).val = 1 ∧ (2 : Fin 10).val = 2 ∧
              (3 : Fin 10).val = 3 ∧ (4 : Fin 10).val = 4 ∧ (5 : Fin 10).val = 5 ∧
              (6 : Fin 10).val = 6 ∧ (7 : Fin 10).val = 7 ∧ (8 : Fin 10).val = 8 ∧
              (9 : Fin 10).val = 9 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hv6 : (0 : Fin 6).val = 0 ∧ (1 : Fin 6).val = 1 ∧ (2 : Fin 6).val = 2 ∧
               (3 : Fin 6).val = 3 ∧ (4 : Fin 6).val = 4 ∧ (5 : Fin 6).val = 5 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [hv, hv6, show 9 - 0 = 9 by decide, show 9 - 1 = 8 by decide, show 9 - 2 = 7 by decide,
      show 9 - 3 = 6 by decide, show 9 - 4 = 5 by decide, show 9 - 5 = 4 by decide,
      show 9 - 6 = 3 by decide, show 9 - 7 = 2 by decide, show 9 - 8 = 1 by decide,
      show 9 - 9 = 0 by decide, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, h, g, bitFac, lo, hi]
    ring
  rw [hsep, dual_dual_sep a0 a1 f g h, cube_evaluate_smul]
  congr 1
  exact cube_evaluate_prod lo hi r

#print axioms fEval_ofFn
#print axioms gEval_ofFn
#print axioms foldIn_foldRound
#print axioms eval_restore_sem
#print axioms eval_restore_quad
#print axioms rawFoldPhiG10_toG
#print axioms inv1G10_toG
#print axioms cube_evaluate_queryWeight
#print axioms cube_eval_oodWeight
#print axioms cube_eval_semWeight
#print axioms cubeEvalG10_toG
end V2Model.D1Replay
