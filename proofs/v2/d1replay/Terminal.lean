import d1replay.Field

/-!
# Computable `F5` evaluator for `Payment.Pin3.terminalAt`

Mirrors `V2.Sound.IOP.Payment.Pin3.terminalAt` (D1 pin: 141 copy edges, `paymentD1`,
`Pin3.sentinel`, D1 `Pin3.inactive`, `evaluatePoseidon24Quad`) completely in `F5` using
factored `blockSelector * localSelector` and sparse row filtering, so proving
`Payment.Pin3.terminalAt ... = val.toF` reduces to a fast `F5` reflexivity check.
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.Concrete V2.Cost
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ### Basic `F5` helpers -/

theorem f5_ofM_toF (c : M) : (F5.ofM c).toF = algebraMap M F c := by
  simp [F5.ofM, F5.toF]

theorem f5_ofNat_toF (n : ℕ) : (F5.ofM (n : M)).toF = (n : F) := by
  rw [f5_ofM_toF, map_natCast]

def fRoot : F5 := ⟨0, 1, 0, 0, 0⟩
def fRoot2 : F5 := ⟨0, 0, 1, 0, 0⟩
def fRoot3 : F5 := ⟨0, 0, 0, 1, 0⟩

theorem fRoot_toF : fRoot.toF = AdjoinRoot.root quintic := by simp [fRoot, F5.toF]; rfl
theorem fRoot2_toF : fRoot2.toF = (AdjoinRoot.root quintic) ^ 2 := by simp [fRoot2, F5.toF]; rfl
theorem fRoot3_toF : fRoot3.toF = (AdjoinRoot.root quintic) ^ 3 := by simp [fRoot3, F5.toF]; rfl

private theorem foldl_fAdd_toF (l : List F5) (init : F5) :
    (l.foldl fAdd init).toF = init.toF + (l.map F5.toF).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, fAdd_toF, List.map_cons, List.sum_cons]
    ring

def sumF5 {n : ℕ} (f : Fin n → F5) : F5 :=
  (List.ofFn f).foldl fAdd F5.zero

theorem sumF5_toF {n : ℕ} (f : Fin n → F5) :
    (sumF5 f).toF = ∑ i : Fin n, (f i).toF := by
  unfold sumF5
  rw [foldl_fAdd_toF, F5.toF_zero, zero_add, List.map_ofFn, List.sum_ofFn]
  rfl

def packF5 (f : ℕ → F5) (g : ℕ) : F5 :=
  fAdd (fAdd (f (4 * g)) (fMul fRoot (f (4 * g + 1))))
    (fAdd (fMul fRoot2 (f (4 * g + 2))) (fMul fRoot3 (f (4 * g + 3))))

theorem packF5_toF (f : ℕ → F5) (g : ℕ) :
    (packF5 f g).toF = Payment.pack (fun k => (f k).toF) g := by
  unfold packF5 Payment.pack
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    pow_zero, pow_one, one_mul, Nat.add_zero, fAdd_toF, fMul_toF, fRoot_toF, fRoot2_toF, fRoot3_toF]
  ring

/-! ### Factored selectors: `selector x r = blockSelector x (r / 16) * localSelector x (r % 16)` -/

def localSelectorF5 (x : Fin 10 → F5) (r : ℕ) : F5 :=
  let f (i : Fin 4) :=
    let xi := x ⟨6 + i.val, by omega⟩
    if r.testBit (3 - i.val) then xi else fSub F5.one xi
  fMul (fMul (fMul (f 0) (f 1)) (f 2)) (f 3)

theorem localSelectorF5_toF (x : Fin 10 → F5) (r : ℕ) :
    (localSelectorF5 x r).toF = Payment.localSelector (fun i => (x i).toF) r := by
  unfold localSelectorF5 Payment.localSelector
  rw [Fin.prod_univ_four]
  have hb (i : Fin 4) :
      (if r.testBit (3 - i.val) then x ⟨6 + i.val, by omega⟩
        else fSub F5.one (x ⟨6 + i.val, by omega⟩)).toF =
      if r.testBit (3 - i.val) then (x ⟨6 + i.val, by omega⟩).toF
        else 1 - (x ⟨6 + i.val, by omega⟩).toF := by
    split <;> simp [fSub_toF, F5.toF_one]
  simp only [fMul_toF, hb]

def blockSelectorF5 (x : Fin 10 → F5) (r : ℕ) : F5 :=
  let f (i : Fin 6) :=
    let xi := x ⟨i.val, by omega⟩
    if r.testBit (5 - i.val) then xi else fSub F5.one xi
  fMul (fMul (fMul (fMul (fMul (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)

theorem blockSelectorF5_toF (x : Fin 10 → F5) (r : ℕ) :
    (blockSelectorF5 x r).toF = Payment.blockSelector (fun i => (x i).toF) r := by
  unfold blockSelectorF5 Payment.blockSelector
  rw [Fin.prod_univ_six]
  have hb (i : Fin 6) :
      (if r.testBit (5 - i.val) then x ⟨i.val, by omega⟩
        else fSub F5.one (x ⟨i.val, by omega⟩)).toF =
      if r.testBit (5 - i.val) then (x ⟨i.val, by omega⟩).toF
        else 1 - (x ⟨i.val, by omega⟩).toF := by
    split <;> simp [fSub_toF, F5.toF_one]
  simp only [fMul_toF, hb]

private theorem testBit_div16 (r k : ℕ) : r.testBit (k + 4) = (r / 16).testBit k := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow,
    show 2 ^ (k + 4) = 16 * 2 ^ k by rw [pow_add]; ring, ← Nat.div_div_eq_div_mul]

private theorem testBit_mod16 (r k : ℕ) (hk : k < 4) : r.testBit k = (r % 16).testBit k := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  interval_cases k
  · change (r / 1 % 2 != 0) = (r % 16 / 1 % 2 != 0); congr 1; omega
  · change (r / 2 % 2 != 0) = (r % 16 / 2 % 2 != 0); congr 1; omega
  · change (r / 4 % 2 != 0) = (r % 16 / 4 % 2 != 0); congr 1; omega
  · change (r / 8 % 2 != 0) = (r % 16 / 8 % 2 != 0); congr 1; omega

theorem selector_eq_block_mul_local (x : Fin 10 → F) (r : ℕ) :
    Payment.selector x r = Payment.blockSelector x (r / 16) * Payment.localSelector x (r % 16) := by
  unfold Payment.selector Payment.blockSelector Payment.localSelector
  have h10 (fn : Fin 10 → F) :
      ∏ i : Fin 10, fn i =
        (fn 0 * fn 1 * fn 2 * fn 3 * fn 4 * fn 5) * (fn 6 * fn 7 * fn 8 * fn 9) := by
    simp [Fin.prod_univ_succ, mul_assoc]
  rw [h10, Fin.prod_univ_six, Fin.prod_univ_four]
  have htb :
      r.testBit 9 = (r / 16).testBit 5 ∧ r.testBit 8 = (r / 16).testBit 4 ∧
      r.testBit 7 = (r / 16).testBit 3 ∧ r.testBit 6 = (r / 16).testBit 2 ∧
      r.testBit 5 = (r / 16).testBit 1 ∧ r.testBit 4 = (r / 16).testBit 0 ∧
      r.testBit 3 = (r % 16).testBit 3 ∧ r.testBit 2 = (r % 16).testBit 2 ∧
      r.testBit 1 = (r % 16).testBit 1 ∧ r.testBit 0 = (r % 16).testBit 0 :=
    ⟨testBit_div16 r 5, testBit_div16 r 4, testBit_div16 r 3, testBit_div16 r 2,
     testBit_div16 r 1, testBit_div16 r 0,
     testBit_mod16 r 3 (by decide), testBit_mod16 r 2 (by decide),
     testBit_mod16 r 1 (by decide), testBit_mod16 r 0 (by decide)⟩
  have hidx :
      (⟨0, by omega⟩ : Fin 10) = 0 ∧ (⟨1, by omega⟩ : Fin 10) = 1 ∧
      (⟨2, by omega⟩ : Fin 10) = 2 ∧ (⟨3, by omega⟩ : Fin 10) = 3 ∧
      (⟨4, by omega⟩ : Fin 10) = 4 ∧ (⟨5, by omega⟩ : Fin 10) = 5 ∧
      (⟨6, by omega⟩ : Fin 10) = 6 ∧ (⟨7, by omega⟩ : Fin 10) = 7 ∧
      (⟨8, by omega⟩ : Fin 10) = 8 ∧ (⟨9, by omega⟩ : Fin 10) = 9 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 10).val = 3 from rfl, show (4 : Fin 10).val = 4 from rfl,
    show (5 : Fin 10).val = 5 from rfl, show (6 : Fin 10).val = 6 from rfl,
    show (7 : Fin 10).val = 7 from rfl, show (8 : Fin 10).val = 8 from rfl,
    show (9 : Fin 10).val = 9 from rfl,
    show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl, show (3 : Fin 4).val = 3 from rfl,
    show 9 - 0 = 9 by decide, show 9 - 1 = 8 by decide, show 9 - 2 = 7 by decide,
    show 9 - 3 = 6 by decide, show 9 - 4 = 5 by decide, show 9 - 5 = 4 by decide,
    show 9 - 6 = 3 by decide, show 9 - 7 = 2 by decide, show 9 - 8 = 1 by decide,
    show 9 - 9 = 0 by decide,
    show 6 + 0 = 6 by decide, show 6 + 1 = 7 by decide, show 6 + 2 = 8 by decide,
    show 6 + 3 = 9 by decide, hidx, htb]

theorem sum_fin1024_eq_blocks {K : Type} [AddCommMonoid K] (f : ℕ → K) :
    ∑ r : Fin 1024, f r.val = ∑ b : Fin 64, ∑ l : Fin 16, f (16 * b.val + l.val) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finProdFinEquiv (m := 64) (n := 16)).symm _ _ fun r => ?_
  have hr := r.isLt
  have hfst : ((finProdFinEquiv (m := 64) (n := 16)).symm r).1.val = r.val / 16 := rfl
  have hsnd : ((finProdFinEquiv (m := 64) (n := 16)).symm r).2.val = r.val % 16 := rfl
  rw [hfst, hsnd, show 16 * (r.val / 16) + r.val % 16 = r.val by omega]

/-- Precomputed block and local selectors as lookup arrays. -/
def blockTableF5 (x : Fin 10 → F5) : Array F5 := Array.ofFn (fun b : Fin 64 => blockSelectorF5 x b.val)
def localTableF5 (x : Fin 10 → F5) : Array F5 := Array.ofFn (fun l : Fin 16 => localSelectorF5 x l.val)

theorem blockTableF5_get (x : Fin 10 → F5) (b : Fin 64) :
    (blockTableF5 x)[b.val]'(by simp [blockTableF5]) = blockSelectorF5 x b.val := by
  simp [blockTableF5]

theorem localTableF5_get (x : Fin 10 → F5) (l : Fin 16) :
    (localTableF5 x)[l.val]'(by simp [localTableF5]) = localSelectorF5 x l.val := by
  simp [localTableF5]

def activeAtF5 (bs ls : Array F5) : F5 :=
  sumF5 fun b : Fin 64 =>
    fMul (bs[b.val]?.getD F5.zero)
      (sumF5 fun l : Fin 16 =>
        if Pin3.inactive (V2.ZK.Concrete.row (16 * b.val + l.val)) then F5.zero
        else ls[l.val]?.getD F5.zero)

theorem activeAtF5_toF (x : Fin 10 → F5) :
    (activeAtF5 (blockTableF5 x) (localTableF5 x)).toF =
      Pin3.activeAt (fun i => (x i).toF) := by
  unfold activeAtF5 Pin3.activeAt
  rw [sum_fin1024_eq_blocks (fun r =>
      if Pin3.inactive (V2.ZK.Concrete.row r) then 0 else Payment.selector (fun i => (x i).toF) r),
    sumF5_toF]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [fMul_toF, sumF5_toF, Finset.mul_sum]
  have hbs : (blockTableF5 x)[b.val]?.getD F5.zero = blockSelectorF5 x b.val := by
    simp [blockTableF5]
  rw [hbs, blockSelectorF5_toF]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hls : (localTableF5 x)[l.val]?.getD F5.zero = localSelectorF5 x l.val := by
    simp [localTableF5]
  have hdiv : (16 * b.val + l.val) / 16 = b.val := by have := l.isLt; omega
  have hmod : (16 * b.val + l.val) % 16 = l.val := by have := l.isLt; omega
  rw [selector_eq_block_mul_local, hdiv, hmod, hls]
  split
  · simp [F5.toF_zero]
  · rw [localSelectorF5_toF]

/-! ### Poseidon24Quad in `F5` -/

def extRCF5 (r i : ℕ) : F5 := F5.ofM (((fullConstants[r]?.getD [])[i]?.getD 0 : ℕ) : M)
def intRCF5 (r : ℕ) : F5 := F5.ofM ((partialConstants[r]?.getD 0 : ℕ) : M)

theorem extRCF5_toF (r i : ℕ) : (extRCF5 r i).toF = extRC r i := f5_ofNat_toF _
theorem intRCF5_toF (r : ℕ) : (intRCF5 r).toF = intRC r := f5_ofNat_toF _

def externalF5 (z : ℕ → F5) : ℕ → F5 :=
  let mixed (i : ℕ) :=
    let j := 4 * (i / 4)
    let a := z j
    let b := z (j + 1)
    let c := z (j + 2)
    let d := z (j + 3)
    match i % 4 with
    | 0 => fAdd (fAdd (fMulM 2 a) (fMulM 3 b)) (fAdd c d)
    | 1 => fAdd (fAdd a (fMulM 2 b)) (fAdd (fMulM 3 c) d)
    | 2 => fAdd (fAdd a b) (fAdd (fMulM 2 c) (fMulM 3 d))
    | _ => fAdd (fAdd (fMulM 3 a) b) (fAdd c (fMulM 2 d))
  let colSum := Array.ofFn fun m : Fin 4 =>
    sumF5 fun g : Fin 6 => mixed (4 * g.val + m.val)
  fun i => fAdd (mixed i) (colSum[i % 4]?.getD F5.zero)

theorem externalF5_toF (z : ℕ → F5) (i : ℕ) :
    (externalF5 z i).toF = Payment.external (fun k => (z k).toF) i := by
  unfold externalF5 Payment.external
  have hm (k : ℕ) :
      (match k % 4 with
      | 0 => fAdd (fAdd (fMulM 2 (z (4 * (k / 4)))) (fMulM 3 (z (4 * (k / 4) + 1))))
          (fAdd (z (4 * (k / 4) + 2)) (z (4 * (k / 4) + 3)))
      | 1 => fAdd (fAdd (z (4 * (k / 4))) (fMulM 2 (z (4 * (k / 4) + 1))))
          (fAdd (fMulM 3 (z (4 * (k / 4) + 2))) (z (4 * (k / 4) + 3)))
      | 2 => fAdd (fAdd (z (4 * (k / 4))) (z (4 * (k / 4) + 1)))
          (fAdd (fMulM 2 (z (4 * (k / 4) + 2))) (fMulM 3 (z (4 * (k / 4) + 3))))
      | _ => fAdd (fAdd (fMulM 3 (z (4 * (k / 4)))) (z (4 * (k / 4) + 1)))
          (fAdd (z (4 * (k / 4) + 2)) (fMulM 2 (z (4 * (k / 4) + 3))))).toF =
      match k % 4 with
      | 0 => 2 * (z (4 * (k / 4))).toF + 3 * (z (4 * (k / 4) + 1)).toF +
          (z (4 * (k / 4) + 2)).toF + (z (4 * (k / 4) + 3)).toF
      | 1 => (z (4 * (k / 4))).toF + 2 * (z (4 * (k / 4) + 1)).toF +
          3 * (z (4 * (k / 4) + 2)).toF + (z (4 * (k / 4) + 3)).toF
      | 2 => (z (4 * (k / 4))).toF + (z (4 * (k / 4) + 1)).toF +
          2 * (z (4 * (k / 4) + 2)).toF + 3 * (z (4 * (k / 4) + 3)).toF
      | _ => 3 * (z (4 * (k / 4))).toF + (z (4 * (k / 4) + 1)).toF +
          (z (4 * (k / 4) + 2)).toF + 2 * (z (4 * (k / 4) + 3)).toF := by
    have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> rw [h] <;>
      simp only [fAdd_toF, fMulM_toF, map_ofNat] <;> ring
  dsimp only
  have hcol : (Array.ofFn fun m : Fin 4 => sumF5 fun g : Fin 6 =>
      let j := 4 * ((4 * g.val + m.val) / 4)
      match (4 * g.val + m.val) % 4 with
      | 0 => fAdd (fAdd (fMulM 2 (z j)) (fMulM 3 (z (j + 1)))) (fAdd (z (j + 2)) (z (j + 3)))
      | 1 => fAdd (fAdd (z j) (fMulM 2 (z (j + 1)))) (fAdd (fMulM 3 (z (j + 2))) (z (j + 3)))
      | 2 => fAdd (fAdd (z j) (z (j + 1))) (fAdd (fMulM 2 (z (j + 2))) (fMulM 3 (z (j + 3))))
      | _ => fAdd (fAdd (fMulM 3 (z j)) (z (j + 1))) (fAdd (z (j + 2)) (fMulM 2 (z (j + 3)))))[i % 4]?.getD F5.zero =
      sumF5 fun g : Fin 6 =>
      let j := 4 * ((4 * g.val + i % 4) / 4)
      match (4 * g.val + i % 4) % 4 with
      | 0 => fAdd (fAdd (fMulM 2 (z j)) (fMulM 3 (z (j + 1)))) (fAdd (z (j + 2)) (z (j + 3)))
      | 1 => fAdd (fAdd (z j) (fMulM 2 (z (j + 1)))) (fAdd (fMulM 3 (z (j + 2))) (z (j + 3)))
      | 2 => fAdd (fAdd (z j) (z (j + 1))) (fAdd (fMulM 2 (z (j + 2))) (fMulM 3 (z (j + 3))))
      | _ => fAdd (fAdd (fMulM 3 (z j)) (z (j + 1))) (fAdd (z (j + 2)) (fMulM 2 (z (j + 3)))) := by
    have hlt : i % 4 < 4 := Nat.mod_lt i (by decide)
    simp [hlt]
  rw [fAdd_toF, hm i, hcol, sumF5_toF]
  congr 1
  refine Finset.sum_congr rfl fun g _ => hm (4 * g.val + i % 4)

/-- Cache an `Array F5` of length 24 for fast state access across Poseidon rounds. -/
def stateVecF5 (f : ℕ → F5) : Array F5 := Array.ofFn fun i : Fin 24 => f i.val

def externalRoundF5 (c z : ℕ → F5) : ℕ → F5 :=
  let v := stateVecF5 fun i => fPow5 (fAdd (z i) (c i))
  let out := stateVecF5 (externalF5 fun i => v[i]?.getD F5.zero)
  fun i => if i < 24 then out[i]?.getD F5.zero else externalF5 (fun k => fPow5 (fAdd (z k) (c k))) i

private theorem externalF5_congr (f g : ℕ → F5) (h : ∀ k < 24, f k = g k) (i : ℕ) (hi : i < 24) :
    externalF5 f i = externalF5 g i := by
  have hm (m : ℕ) (hm : m < 24) :
      (match m % 4 with
       | 0 => fAdd (fAdd (fMulM 2 (f (4 * (m / 4)))) (fMulM 3 (f (4 * (m / 4) + 1))))
           (fAdd (f (4 * (m / 4) + 2)) (f (4 * (m / 4) + 3)))
       | 1 => fAdd (fAdd (f (4 * (m / 4))) (fMulM 2 (f (4 * (m / 4) + 1))))
           (fAdd (fMulM 3 (f (4 * (m / 4) + 2))) (f (4 * (m / 4) + 3)))
       | 2 => fAdd (fAdd (f (4 * (m / 4))) (f (4 * (m / 4) + 1)))
           (fAdd (fMulM 2 (f (4 * (m / 4) + 2))) (fMulM 3 (f (4 * (m / 4) + 3))))
       | _ => fAdd (fAdd (fMulM 3 (f (4 * (m / 4)))) (f (4 * (m / 4) + 1)))
           (fAdd (f (4 * (m / 4) + 2)) (fMulM 2 (f (4 * (m / 4) + 3))))) =
      (match m % 4 with
       | 0 => fAdd (fAdd (fMulM 2 (g (4 * (m / 4)))) (fMulM 3 (g (4 * (m / 4) + 1))))
           (fAdd (g (4 * (m / 4) + 2)) (g (4 * (m / 4) + 3)))
       | 1 => fAdd (fAdd (g (4 * (m / 4))) (fMulM 2 (g (4 * (m / 4) + 1))))
           (fAdd (fMulM 3 (g (4 * (m / 4) + 2))) (g (4 * (m / 4) + 3)))
       | 2 => fAdd (fAdd (g (4 * (m / 4))) (g (4 * (m / 4) + 1)))
           (fAdd (fMulM 2 (g (4 * (m / 4) + 2))) (fMulM 3 (g (4 * (m / 4) + 3))))
       | _ => fAdd (fAdd (fMulM 3 (g (4 * (m / 4)))) (g (4 * (m / 4) + 1)))
           (fAdd (g (4 * (m / 4) + 2)) (fMulM 2 (g (4 * (m / 4) + 3))))) := by
    rw [h (4 * (m / 4)) (by omega), h (4 * (m / 4) + 1) (by omega),
      h (4 * (m / 4) + 2) (by omega), h (4 * (m / 4) + 3) (by omega)]
  unfold externalF5
  dsimp only
  apply congrArg₂ fAdd (hm i hi)
  have hlt : i % 4 < 4 := Nat.mod_lt i (by decide)
  simp only [Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]
  apply congrArg sumF5
  funext gg
  exact hm (4 * gg.val + i % 4) (by have := gg.isLt; omega)

theorem externalRoundF5_toF (c z : ℕ → F5) (i : ℕ) :
    (externalRoundF5 c z i).toF =
      Payment.externalRound (fun k => (c k).toF) (fun k => (z k).toF) i := by
  unfold externalRoundF5 Payment.externalRound
  have hv (k : ℕ) (hk : k < 24) :
      (stateVecF5 fun j => fPow5 (fAdd (z j) (c j)))[k]?.getD F5.zero = fPow5 (fAdd (z k) (c k)) := by
    simp [stateVecF5, hk]
  dsimp only
  split
  · rename_i hi
    have hget : (stateVecF5 (externalF5 fun j =>
        (stateVecF5 fun m => fPow5 (fAdd (z m) (c m)))[j]?.getD F5.zero))[i]?.getD F5.zero =
        externalF5 (fun j => (stateVecF5 fun m => fPow5 (fAdd (z m) (c m)))[j]?.getD F5.zero) i := by
      simp [stateVecF5, hi]
    rw [hget, externalF5_congr _ _ hv i hi, externalF5_toF]
    apply congrArg (fun f => Payment.external f i)
    funext k; rw [fPow5_toF, fAdd_toF]
  · rw [externalF5_toF]
    apply congrArg (fun f => Payment.external f i)
    funext k; rw [fPow5_toF, fAdd_toF]

def internalRoundF5 (c : F5) (z : ℕ → F5) (u : F5) : ℕ → F5 :=
  let y0 := fPow5 (fAdd u c)
  let s := fAdd y0 (sumF5 fun j : Fin 23 => z (j.val + 1))
  let out := stateVecF5 fun i =>
    if i = 0 then fSub s (fMulM 2 y0)
    else fAdd s (fMulM ((2 ^ (i - 1) : ℕ) : M) (z i))
  fun i =>
    if i < 24 then out[i]?.getD F5.zero
    else fAdd s (fMulM ((2 ^ (i - 1) : ℕ) : M) (z i))

theorem internalRoundF5_toF (c : F5) (z : ℕ → F5) (u : F5) (i : ℕ) :
    (internalRoundF5 c z u i).toF =
      Payment.internalRound c.toF (fun k => (z k).toF) u.toF i := by
  unfold internalRoundF5 Payment.internalRound
  have hs : (fAdd (fPow5 (fAdd u c)) (sumF5 fun j : Fin 23 => z (j.val + 1))).toF =
      ∑ j : Fin 24, if j.val = 0 then (u.toF + c.toF) ^ 5 else (z j.val).toF := by
    rw [Fin.sum_univ_succ, fAdd_toF, fPow5_toF, fAdd_toF, sumF5_toF]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, show ∀ j : Fin 23, ¬(j.val + 1 = 0) by intro j; omega]
  dsimp only
  split
  · rename_i hi
    simp only [stateVecF5, Array.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
    by_cases h0 : i = 0
    · subst h0
      simp only [↓reduceIte]
      rw [fSub_toF, hs, fMulM_toF, fPow5_toF, fAdd_toF, map_ofNat]
    · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0, fAdd_toF, hs, fMulM_toF,
        map_natCast, Nat.cast_pow, Nat.cast_ofNat]
  · rename_i hi
    have hne : i ≠ 0 := by omega
    rw [ite_eq_right hne, ite_eq_right hne, fAdd_toF, hs, fMulM_toF,
      map_natCast, Nat.cast_pow, Nat.cast_ofNat]

def fullF5 (r : ℕ) (z : ℕ → F5) : ℕ → F5 :=
  externalRoundF5 (extRCF5 r) z

theorem fullF5_toF (r : ℕ) (z : ℕ → F5) (i : ℕ) :
    (fullF5 r z i).toF = Payment.full r (fun k => (z k).toF) i := by
  unfold fullF5 Payment.full
  rw [externalRoundF5_toF]
  unfold Payment.externalRound
  apply congrArg (fun f => Payment.external f i)
  funext k; dsimp only; rw [extRCF5_toF]; rfl

def step0F5 (z flipped : ℕ → F5) : ℕ → F5 :=
  let init := stateVecF5 (externalF5 fun i => if i < 14 then fAdd (z i) (flipped i) else z i)
  fullF5 1 (fullF5 0 (fun i => if i < 24 then init[i]?.getD F5.zero
    else externalF5 (fun k => if k < 14 then fAdd (z k) (flipped k) else z k) i))

theorem step0F5_toF (z flipped : ℕ → F5) (i : ℕ) :
    (step0F5 z flipped i).toF = (Payment.step 0 (fun k => (z k).toF) (fun k => (flipped k).toF)).1 i := by
  unfold step0F5 Payment.step
  rw [ite_eq_left rfl, fullF5_toF]
  apply congrArg (fun f => Payment.full 1 f i)
  funext k
  rw [fullF5_toF]
  apply congrArg (fun f => Payment.full 0 f k)
  funext m
  split
  · rename_i hm
    simp only [stateVecF5, Array.getElem?_ofFn, hm, ↓reduceDIte, Option.getD_some, externalF5_toF]
    apply congrArg (fun f => Payment.external f m)
    funext n; split <;> simp [fAdd_toF]
  · rw [externalF5_toF]
    apply congrArg (fun f => Payment.external f m)
    funext n; split <;> simp [fAdd_toF]

def fullRCF5 (l : ℕ → F5) (d : ℕ) : ℕ → F5 := fun i =>
  fAdd (fAdd (fMul (l 1) (extRCF5 (2 + d) i)) (fMul (l 9) (extRCF5 (4 + d) i)))
    (fMul (l 10) (extRCF5 (6 + d) i))

theorem fullRCF5_toF (l : ℕ → F5) (d i : ℕ) :
    (fullRCF5 l d i).toF = Payment.fullRC (fun k => (l k).toF) d i := by
  simp [fullRCF5, Payment.fullRC, fAdd_toF, fMul_toF, extRCF5_toF]

def quadRCF5 (l : ℕ → F5) : ℕ → F5 := fun d =>
  fAdd (fAdd (fMul (l 2) (intRCF5 d)) (fMul (l 3) (intRCF5 (4 + d))))
    (fAdd (fMul (l 4) (intRCF5 (8 + d))) (fMul (l 5) (intRCF5 (12 + d))))

theorem quadRCF5_toF (l : ℕ → F5) (d : ℕ) :
    (quadRCF5 l d).toF = Payment.quadRC (fun k => (l k).toF) d := by
  simp only [quadRCF5, Payment.quadRC, fAdd_toF, fMul_toF, intRCF5_toF]; ring

def doubleRCF5 (l : ℕ → F5) : ℕ → F5 := fun d =>
  fAdd (fAdd (fMul (l 6) (intRCF5 (16 + d))) (fMul (l 7) (intRCF5 (18 + d))))
    (fMul (l 8) (intRCF5 (20 + d)))

theorem doubleRCF5_toF (l : ℕ → F5) (d : ℕ) :
    (doubleRCF5 l d).toF = Payment.doubleRC (fun k => (l k).toF) d := by
  simp [doubleRCF5, Payment.doubleRC, fAdd_toF, fMul_toF, intRCF5_toF]

def fourRoundsF5 (c z : ℕ → F5) : (ℕ → F5) × (ℕ → F5) :=
  let u := internalRoundF5 (c 0) z (z 0)
  let v := internalRoundF5 (c 1) u (z 24)
  let w := internalRoundF5 (c 2) v (z 25)
  (internalRoundF5 (c 3) w (z 26), fun i => match i with
    | 0 => fSub (z 24) (u 0)
    | 1 => fSub (z 25) (v 0)
    | 2 => fSub (z 26) (w 0)
    | _ => F5.zero)

theorem fourRoundsF5_toF (c z : ℕ → F5) :
    (∀ i, ((fourRoundsF5 c z).1 i).toF = (Payment.fourRounds (fun k => (c k).toF) (fun k => (z k).toF)).1 i) ∧
    (∀ i, ((fourRoundsF5 c z).2 i).toF = (Payment.fourRounds (fun k => (c k).toF) (fun k => (z k).toF)).2 i) := by
  unfold fourRoundsF5 Payment.fourRounds
  have hu : (fun k => (internalRoundF5 (c 0) z (z 0) k).toF) =
      Payment.internalRound (c 0).toF (fun k => (z k).toF) (z 0).toF :=
    funext (internalRoundF5_toF _ _ _)
  have hv : (fun k => (internalRoundF5 (c 1) (internalRoundF5 (c 0) z (z 0)) (z 24) k).toF) =
      Payment.internalRound (c 1).toF (Payment.internalRound (c 0).toF (fun k => (z k).toF) (z 0).toF) (z 24).toF := by
    funext k; rw [internalRoundF5_toF, hu]
  have hw : (fun k => (internalRoundF5 (c 2) (internalRoundF5 (c 1) (internalRoundF5 (c 0) z (z 0)) (z 24)) (z 25) k).toF) =
      Payment.internalRound (c 2).toF
        (Payment.internalRound (c 1).toF (Payment.internalRound (c 0).toF (fun k => (z k).toF) (z 0).toF) (z 24).toF)
        (z 25).toF := by
    funext k; rw [internalRoundF5_toF, hv]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · dsimp only; rw [internalRoundF5_toF, hw]
  · dsimp only
    cases i with
    | zero => exact (fSub_toF _ _).trans (congrArg ((z 24).toF - ·) (congrFun hu 0))
    | succ i =>
      cases i with
      | zero => exact (fSub_toF _ _).trans (congrArg ((z 25).toF - ·) (congrFun hv 0))
      | succ i =>
        cases i with
        | zero => exact (fSub_toF _ _).trans (congrArg ((z 26).toF - ·) (congrFun hw 0))
        | succ i => exact F5.toF_zero

def twoRoundsF5 (c z : ℕ → F5) : ℕ → F5 :=
  let u := internalRoundF5 (c 0) z (z 0)
  internalRoundF5 (c 1) u (u 0)

theorem twoRoundsF5_toF (c z : ℕ → F5) (i : ℕ) :
    (twoRoundsF5 c z i).toF = Payment.twoRounds (fun k => (c k).toF) (fun k => (z k).toF) i := by
  unfold twoRoundsF5 Payment.twoRounds
  have hu : (fun k => (internalRoundF5 (c 0) z (z 0) k).toF) =
      Payment.internalRound (c 0).toF (fun k => (z k).toF) (z 0).toF :=
    funext (internalRoundF5_toF _ _ _)
  rw [internalRoundF5_toF, hu, congrFun hu 0]

/-- Precomputed Poseidon24Quad states (computed once, reused for all `g ∈ 0..6`). -/
structure PosStatesF5 where
  l : ℕ → F5
  b : F5
  s0 : ℕ → F5
  ext2 : ℕ → F5
  q : (ℕ → F5) × (ℕ → F5)
  two : ℕ → F5

def mkPosStatesF5 (ls : Array F5) (bs : Array F5) (z flipped : ℕ → F5) : PosStatesF5 :=
  let l (i : ℕ) := ls[i]?.getD F5.zero
  let b := sumF5 fun r : Fin 57 => bs[r.val]?.getD F5.zero
  { l := l
    b := b
    s0 := step0F5 z flipped
    ext2 := externalRoundF5 (fullRCF5 l 1) (externalRoundF5 (fullRCF5 l 0) z)
    q := fourRoundsF5 (quadRCF5 l) z
    two := twoRoundsF5 (doubleRCF5 l) z }

def evalPosF5 (ps : PosStatesF5) (next : ℕ → F5) (g : ℕ) : F5 :=
  let w := fAdd (fAdd (ps.l 2) (ps.l 3)) (fAdd (ps.l 4) (ps.l 5))
  if g < 6 then
    let res (a : ℕ → F5) := fSub (packF5 next g) (packF5 a g)
    fMul ps.b (fAdd (fAdd (fMul (ps.l 0) (res ps.s0))
      (fMul (fAdd (fAdd (ps.l 1) (ps.l 9)) (ps.l 10)) (res ps.ext2)))
      (fAdd (fMul w (res ps.q.1))
        (fMul (fAdd (fAdd (ps.l 6) (ps.l 7)) (ps.l 8)) (res ps.two))))
  else
    fMul ps.b (fMul w (packF5 ps.q.2 0))

theorem evalPosF5_toF (x : Fin 10 → F5) (z next flipped : ℕ → F5) (g : ℕ) :
    (evalPosF5 (mkPosStatesF5 (localTableF5 x) (blockTableF5 x) z flipped) next g).toF =
      evaluatePoseidon24Quad (localSelector (fun i => (x i).toF)) (block (fun i => (x i).toF))
        (fun k => (z k).toF) (fun k => (next k).toF) (fun k => (flipped k).toF) g := by
  have hl (k : ℕ) (hk : k < 16) :
      ((localTableF5 x)[k]?.getD F5.zero).toF = localSelector (fun i => (x i).toF) k := by
    simp [localTableF5, hk, localSelectorF5_toF]
  have hb : (sumF5 fun r : Fin 57 => (blockTableF5 x)[r.val]?.getD F5.zero).toF =
      block (fun i => (x i).toF) := by
    rw [sumF5_toF]; unfold block
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr : r.val < 64 := by have := r.isLt; omega
    simp [blockTableF5, hr, blockSelectorF5_toF]
  have hfullRC (d : ℕ) :
      (fun k => (fullRCF5 (fun i => (localTableF5 x)[i]?.getD F5.zero) d k).toF) =
      fullRC (localSelector (fun i => (x i).toF)) d := by
    funext k
    rw [fullRCF5_toF]
    simp only [fullRC, hl 1 (by decide), hl 9 (by decide), hl 10 (by decide)]
  have hquadRC :
      (fun d => (quadRCF5 (fun i => (localTableF5 x)[i]?.getD F5.zero) d).toF) =
      quadRC (localSelector (fun i => (x i).toF)) := by
    funext d
    rw [quadRCF5_toF]
    simp only [quadRC, hl 2 (by decide), hl 3 (by decide), hl 4 (by decide), hl 5 (by decide)]
  have hdoubleRC :
      (fun d => (doubleRCF5 (fun i => (localTableF5 x)[i]?.getD F5.zero) d).toF) =
      doubleRC (localSelector (fun i => (x i).toF)) := by
    funext d
    rw [doubleRCF5_toF]
    simp only [doubleRC, hl 6 (by decide), hl 7 (by decide), hl 8 (by decide)]
  have hext2 :
      (fun k => (externalRoundF5 (fullRCF5 (fun i => (localTableF5 x)[i]?.getD F5.zero) 1)
        (externalRoundF5 (fullRCF5 (fun i => (localTableF5 x)[i]?.getD F5.zero) 0) z) k).toF) =
      externalRound (fullRC (localSelector (fun i => (x i).toF)) 1)
        (externalRound (fullRC (localSelector (fun i => (x i).toF)) 0) (fun k => (z k).toF)) := by
    funext k
    rw [externalRoundF5_toF, hfullRC 1]
    apply congrArg (fun f => externalRound (fullRC (localSelector (fun i => (x i).toF)) 1) f k)
    funext m; rw [externalRoundF5_toF, hfullRC 0]
  have hq := fourRoundsF5_toF (quadRCF5 (fun i => (localTableF5 x)[i]?.getD F5.zero)) z
  have hq1 : (fun k => ((fourRoundsF5 (quadRCF5 (fun i => (localTableF5 x)[i]?.getD F5.zero)) z).1 k).toF) =
      (fourRounds (quadRC (localSelector (fun i => (x i).toF))) (fun k => (z k).toF)).1 := by
    funext k; rw [hq.1 k, hquadRC]
  have hq2 : (fun k => ((fourRoundsF5 (quadRCF5 (fun i => (localTableF5 x)[i]?.getD F5.zero)) z).2 k).toF) =
      (fourRounds (quadRC (localSelector (fun i => (x i).toF))) (fun k => (z k).toF)).2 := by
    funext k; rw [hq.2 k, hquadRC]
  have htwo : (fun k => (twoRoundsF5 (doubleRCF5 (fun i => (localTableF5 x)[i]?.getD F5.zero)) z k).toF) =
      twoRounds (doubleRC (localSelector (fun i => (x i).toF))) (fun k => (z k).toF) := by
    funext k; rw [twoRoundsF5_toF, hdoubleRC]
  have hs0 : (fun k => (step0F5 z flipped k).toF) =
      (step 0 (fun k => (z k).toF) (fun k => (flipped k).toF)).1 := funext (step0F5_toF z flipped)
  unfold evalPosF5 mkPosStatesF5 evaluatePoseidon24Quad
  dsimp only
  split
  · simp only [fMul_toF, fAdd_toF, fSub_toF, packF5_toF, hb,
      hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide),
      hl 4 (by decide), hl 5 (by decide), hl 6 (by decide), hl 7 (by decide),
      hl 8 (by decide), hl 9 (by decide), hl 10 (by decide),
      hs0, hext2, hq1, htwo]
    ring
  · simp only [fMul_toF, fAdd_toF, packF5_toF, hb,
      hl 2 (by decide), hl 3 (by decide), hl 4 (by decide), hl 5 (by decide), hq2]
    ring

/-! ### `Payment.Pin3.payment` (`paymentD1` + `sentinel`) in `F5` (fully computable) -/

def nodeB (b : ℕ) : Bool := (4 ≤ b && b < 25) || (33 ≤ b && b < 57)
def fixedD1B (s : Statement) (b : ℕ) : Bool :=
  b == 3 || (!s.transfer && (b == 27 || b == 28 || b == 32))
def noteB (s : Statement) (b : ℕ) : Bool :=
  b == 1 || b == 30 || (s.transfer && b == 27)
def chunkB (s : Statement) (b : ℕ) : ℕ :=
  if b == 3 || b == 29 || b == 32 || (!s.transfer && (b == 27 || b == 28)) then 0
  else if b == 26 then 6
  else if b == 2 || b == 31 || b == 28 then 8
  else if b == 0 || nodeB b then 10
  else 14
def domainWordB (s : Statement) (b i : ℕ) : M :=
  if b == 29 then if i == 0 then V2Model.FG.domain false else 0
  else if b == 32 && s.transfer then if i == 0 then V2Model.FG.domain true else 0
  else 0
def carryB (s : Statement) : ℕ :=
  ((List.range 20).find? fun j => !(s.appendIndex.testBit j)).getD 20

private theorem nodeB_iff (b : ℕ) : nodeB b = true ↔ Payment.node b := by
  simp [nodeB, Payment.node]
private theorem fixedD1B_iff (s : Statement) (b : ℕ) : fixedD1B s b = true ↔ Payment.fixedD1 s b := by
  cases s.transfer <;> simp [fixedD1B, Payment.fixedD1] <;> tauto
private theorem noteB_iff (s : Statement) (b : ℕ) : noteB s b = true ↔ Payment.note s b := by
  cases s.transfer <;> simp [noteB, Payment.note] <;> tauto
private theorem chunkB_eq (s : Statement) (b : ℕ) : chunkB s b = Payment.chunk s b := by
  unfold chunkB Payment.chunk Payment.fixed Payment.node nodeB
  cases s.transfer <;> simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, false_and, true_and, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  all_goals split_ifs <;> simp_all
private theorem domainWordB_eq (s : Statement) (b i : ℕ) :
    domainWordB s b i = Payment.domainWord s b i := by
  unfold domainWordB Payment.domainWord
  cases s.transfer <;> simp only [Bool.and_true, Bool.and_false, beq_iff_eq, Bool.false_eq_true,
    and_true, and_false] <;> split_ifs <;> rfl
private theorem carryB_eq (s : Statement) : carryB s = Payment.carry s := rfl

def initialD1F5 (s : Statement) (b : ℕ) (z : ℕ → F5) (i : ℕ) : F5 :=
  if nodeB b then
    if 10 ≤ i ∧ i < 20 then F5.zero
    else fSub (z i) (if i = 23 then F5.ofM (0x41531005 : M) else F5.zero)
  else if fixedD1B s b || noteB s b || b == 0 || b == 25 then
    let dom : F5 :=
      if b = 0 then F5.ofM (0x41530001 : M)
      else if b = 25 then F5.ofM (0x41530002 : M)
      else if noteB s b then F5.ofM (0x41530003 : M) else F5.zero
    let len : F5 :=
      if b = 0 then F5.ofM (10 : M)
      else if b = 25 then F5.ofM (20 : M)
      else if noteB s b then F5.ofM (22 : M) else F5.zero
    fSub (z i) (if i = 14 then dom else if i = 15 then len else F5.zero)
  else F5.zero

theorem initialD1F5_toF (s : Statement) (b : ℕ) (z : ℕ → F5) (i : ℕ) :
    (initialD1F5 s b z i).toF = Payment.initialD1 s b (fun k => (z k).toF) i := by
  unfold initialD1F5 Payment.initialD1
  have hcond : ((fixedD1B s b || noteB s b || b == 0 || b == 25) = true) ↔
      (Payment.fixedD1 s b ∨ Payment.note s b ∨ b = 0 ∨ b = 25) := by
    simp only [Bool.or_eq_true, beq_iff_eq, fixedD1B_iff, noteB_iff]; tauto
  simp only [nodeB_iff, hcond, noteB_iff]
  split_ifs <;> simp [fSub_toF, F5.toF_zero, f5_ofM_toF, map_ofNat]

def occupancyF5 (s : Statement) (r : ℕ) (z : ℕ → F5) (i : ℕ) : F5 :=
  let bit := z 0
  if i = 0 then fMul bit (fSub bit F5.one)
  else if i = 1 then fSub (fMul (z 11) (z 1)) bit
  else if i < 13 then fMul (fSub F5.one bit) (z (i - 1))
  else if i = 13 then
    if r = 1017 then fMul (z 12) (fSub F5.one bit)
    else fSub bit (if s.transfer then F5.one else F5.zero)
  else F5.zero

theorem occupancyF5_toF (s : Statement) (r : ℕ) (z : ℕ → F5) (i : ℕ) :
    (occupancyF5 s r z i).toF = Payment.occupancy s r (fun k => (z k).toF) i := by
  unfold occupancyF5 Payment.occupancy
  split_ifs <;> simp [fMul_toF, fSub_toF, F5.toF_one, F5.toF_zero]

def pathF5 (z y : ℕ → F5) (i : ℕ) : F5 :=
  if i = 0 then fMul (z 0) (fSub (z 0) F5.one)
  else if i ≤ 10 then fMul (fSub F5.one (z 0)) (fSub (y (i - 1)) (z i))
  else if i ≤ 20 then fMul (z 0) (fSub (y (i - 1)) (z (i - 10)))
  else F5.zero

theorem pathF5_toF (z y : ℕ → F5) (i : ℕ) :
    (pathF5 z y i).toF = Payment.path (fun k => (z k).toF) (fun k => (y k).toF) i := by
  unfold pathF5 Payment.path
  split_ifs <;> simp [fMul_toF, fSub_toF, F5.toF_one, F5.toF_zero]

def bitsF5 (f : ℕ → F5) (i : ℕ) : F5 :=
  if i < 30 then fSub (fMul (f i) (f i)) (f i) else F5.zero

theorem bitsF5_toF (f : ℕ → F5) (i : ℕ) :
    (bitsF5 f i).toF = Payment.bits (fun k => (f k).toF) i := by
  unfold bitsF5 Payment.bits
  split_ifs <;> simp [fSub_toF, fMul_toF, sq, F5.toF_zero]

def binaryValueF5 (f : ℕ → F5) : F5 :=
  sumF5 fun i : Fin 30 => fMulM ((2 ^ i.val : ℕ) : M) (f i.val)

theorem binaryValueF5_toF (f : ℕ → F5) :
    (binaryValueF5 f).toF = Payment.binaryValue (fun k => (f k).toF) := by
  unfold binaryValueF5 Payment.binaryValue
  rw [sumF5_toF]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fMulM_toF, map_natCast, Nat.cast_pow, Nat.cast_ofNat]

def amountF5 (z y x : ℕ → F5) (i : ℕ) : F5 :=
  let v (j : ℕ) := if j < 10 then z j else if j < 20 then y (j - 10) else x (j - 20)
  if i = 30 then fSub (z 10) (binaryValueF5 v)
  else if i = 31 then y 10
  else if i = 32 then x 10
  else bitsF5 v i

theorem amountF5_toF (z y x : ℕ → F5) (i : ℕ) :
    (amountF5 z y x i).toF = Payment.amount (fun k => (z k).toF) (fun k => (y k).toF) (fun k => (x k).toF) i := by
  unfold amountF5 Payment.amount
  have hv : (fun j => (if j < 10 then z j else if j < 20 then y (j - 10) else x (j - 20)).toF) =
      fun j => if j < 10 then (z j).toF else if j < 20 then (y (j - 10)).toF else (x (j - 20)).toF := by
    funext j; split_ifs <;> rfl
  split_ifs
  · rw [fSub_toF, binaryValueF5_toF, hv]
  · rfl
  · rfl
  · rw [bitsF5_toF, hv]

def conservationF5 (s : Statement) (z y : ℕ → F5) (i : ℕ) : F5 :=
  let v (j : ℕ) := if j < 16 then z (3 + j) else y (j - 14)
  if i = 30 then fSub (z 2) (binaryValueF5 v)
  else if i = 33 then fSub (fSub (z 0) (z 1)) (z 2)
  else if i = 34 then fSub (fSub (y 0) (y 1)) (F5.ofM s.fee)
  else bitsF5 v i

theorem conservationF5_toF (s : Statement) (z y : ℕ → F5) (i : ℕ) :
    (conservationF5 s z y i).toF =
      Payment.conservation s (fun k => (z k).toF) (fun k => (y k).toF) i := by
  unfold conservationF5 Payment.conservation
  have hv : (fun j => (if j < 16 then z (3 + j) else y (j - 14)).toF) =
      fun j => if j < 16 then (z (3 + j)).toF else (y (j - 14)).toF := by
    funext j; split_ifs <;> rfl
  split_ifs
  · rw [fSub_toF, binaryValueF5_toF, hv]
  · simp [fSub_toF]
  · simp [fSub_toF, f5_ofM_toF]
  · rw [bitsF5_toF, hv]

def digestsF5 (s : Statement) (r : ℕ) (z : ℕ → F5) (k : Fin 10) : F5 :=
  let b := r / 16
  let l := r % 16
  let diff (d : Payment.Digest) := fSub (z k.val) (F5.ofM (d k))
  let level := b - 34
  let c := carryB s
  if l = 11 then
    fAdd (fAdd (fAdd (fAdd (fAdd
      (if b = 56 then diff s.anchor else F5.zero)
      (if b = 26 then diff s.nullifier else F5.zero))
      (if b = 28 ∧ s.transfer = true then diff s.recipient else F5.zero))
      (if b = 31 then diff s.change else F5.zero))
      (if b = 53 then diff s.nextRoot else F5.zero))
      (if c < 20 ∧ b = 33 + c then diff (s.after c) else F5.zero)
  else if 34 ≤ b ∧ b < 54 then
    if s.appendIndex.testBit level then
      if l = 12 then diff (s.frontier level) else F5.zero
    else if l = 0 then
      fSub (z (10 + k.val)) (F5.ofM (((emptyRoots[level]?.getD [])[k.val]?.getD 0 : ℕ) : M))
    else F5.zero
  else F5.zero

theorem digestsF5_toF (s : Statement) (r : ℕ) (z : ℕ → F5) (k : Fin 10) :
    (digestsF5 s r z k).toF = Payment.digests s r (fun m => (z m).toF) k := by
  unfold digestsF5 Payment.digests
  dsimp only
  rw [carryB_eq]
  have hd (d : Payment.Digest) (P : Prop) [Decidable P] :
      (if P then fSub (z k.val) (F5.ofM (d k)) else F5.zero).toF =
        if P then (z k.val).toF - algebraMap M F (d k) else 0 := by
    by_cases hP : P
    · rw [ite_eq_left hP, ite_eq_left hP, fSub_toF, f5_ofM_toF]
    · rw [ite_eq_right hP, ite_eq_right hP, F5.toF_zero]
  by_cases h11 : r % 16 = 11
  · rw [ite_eq_left h11, ite_eq_left h11]
    simp only [fAdd_toF, hd]
  · rw [ite_eq_right h11, ite_eq_right h11]
    by_cases hb : 34 ≤ r / 16 ∧ r / 16 < 54
    · rw [ite_eq_left hb, ite_eq_left hb]
      by_cases hbit : s.appendIndex.testBit (r / 16 - 34) = true
      · rw [ite_eq_left hbit, ite_eq_left hbit]
        by_cases h12 : r % 16 = 12
        · rw [ite_eq_left h12, ite_eq_left h12, fSub_toF, f5_ofM_toF]
        · rw [ite_eq_right h12, ite_eq_right h12, F5.toF_zero]
      · rw [ite_eq_right hbit, ite_eq_right hbit]
        by_cases h0 : r % 16 = 0
        · rw [ite_eq_left h0, ite_eq_left h0, fSub_toF, f5_ofNat_toF]
        · rw [ite_eq_right h0, ite_eq_right h0, F5.toF_zero]
    · rw [ite_eq_right hb, ite_eq_right hb, F5.toF_zero]

def scalarF5 (s : Statement) (r : ℕ) (z : ℕ → F5) (i : ℕ) : F5 :=
  if i = 94 then if r = 44 then fSub (z 7) (F5.ofM s.asset) else F5.zero
  else if r = 508 ∨ (s.transfer = true ∧ r = 460) then fSub (z 7) (F5.ofM s.asset)
  else if s.transfer = false ∧ r = 1010 then fSub (z 10) (F5.ofM s.amount)
  else F5.zero

theorem scalarF5_toF (s : Statement) (r : ℕ) (z : ℕ → F5) (i : ℕ) :
    (scalarF5 s r z i).toF = Payment.scalar s r (fun m => (z m).toF) i := by
  unfold scalarF5 Payment.scalar
  split_ifs <;> simp [fSub_toF, f5_ofM_toF, F5.toF_zero]

def sentinelF5 (z : ℕ → F5) (k : ℕ) : F5 :=
  if k = 14 then fSub (fMul (z 0) (z 1)) F5.one
  else if k = 15 then fSub (fMul (z 2) (z 3)) F5.one
  else F5.zero

theorem sentinelF5_toF (z : ℕ → F5) (k : ℕ) :
    (sentinelF5 z k).toF = Pin3.sentinel (fun m => (z m).toF) k := by
  unfold sentinelF5 Pin3.sentinel
  split_ifs <;> simp [fSub_toF, fMul_toF, F5.toF_one, F5.toF_zero]

def paymentPin3F5 (s : Statement) (r : ℕ) (z y x : ℕ → F5) (i : ℕ) : F5 :=
  if r = 1019 then sentinelF5 z i
  else if i < 24 then
    if r = 1017 ∨ r = 1018 then occupancyF5 s r z i
    else if r % 16 = 0 then initialD1F5 s (r / 16) z i else F5.zero
  else if i < 48 then
    if r / 16 < 57 ∧ r % 16 = 12 ∧ chunkB s (r / 16) ≤ i - 24 then
      fSub (z (i - 24)) (F5.ofM (domainWordB s (r / 16) (i - 24)))
    else if 57 ≤ r / 16 ∧ r / 16 < 63 ∧ r % 4 = 1 then pathF5 z y (i - 24) else F5.zero
  else if i < 84 then
    if r = 1008 ∨ r = 1010 ∨ r = 1012 then amountF5 z y x (i - 48)
    else if r = 1014 then conservationF5 s z y (i - 48) else F5.zero
  else if h : i < 94 then digestsF5 s r z ⟨i - 84, by omega⟩
  else scalarF5 s r z i

theorem paymentPin3F5_toF (s : Statement) (r : ℕ) (z y x : ℕ → F5) (i : ℕ) :
    (paymentPin3F5 s r z y x i).toF =
      Pin3.payment s r (fun m => (z m).toF) (fun m => (y m).toF) (fun m => (x m).toF) i := by
  unfold paymentPin3F5 Pin3.payment Payment.paymentD1
  rw [chunkB_eq, domainWordB_eq]
  by_cases h1019 : r = 1019
  · rw [ite_eq_left h1019, ite_eq_left h1019, sentinelF5_toF]
  · rw [ite_eq_right h1019, ite_eq_right h1019]
    split_ifs
    · exact occupancyF5_toF s r z i
    · exact initialD1F5_toF s (r / 16) z i
    · exact F5.toF_zero
    · simp [fSub_toF, f5_ofM_toF]
    · exact pathF5_toF z y (i - 24)
    · exact F5.toF_zero
    · exact amountF5_toF z y x (i - 48)
    · exact conservationF5_toF s z y (i - 48)
    · exact F5.toF_zero
    · exact digestsF5_toF s r z _
    · exact scalarF5_toF s r z i

/-- Sparse active-row filter for packed payment lane `g ∈ 0..23` on `(b, l)`. -/
def paymentActive (b l g : ℕ) : Bool :=
  if g < 6 then l == 0 || (b == 63 && (l == 9 || l == 10 || l == 11))
  else if g < 12 then (b < 57 && l == 12) || (57 ≤ b && b < 63 && l % 4 == 1)
  else if g < 21 then b == 63 && (l == 0 || l == 2 || l == 4 || l == 6)
  else if g < 23 then (l == 11 && b < 57) || (34 ≤ b && b < 54 && (l == 0 || l == 12))
  else (l == 11 && b < 57) || (34 ≤ b && b < 54 && (l == 0 || l == 12)) ||
       (b == 2 && l == 12) || (b == 31 && l == 12) || (b == 28 && l == 12) || (b == 63 && l == 2)

private theorem paymentPin3F5_eq_zero_of_not_active
    (s : Statement) (z y x : ℕ → F5) (b l g k : ℕ) (hl : l < 16) (hk : k < 4)
    (hg : g < 24) (hact : paymentActive b l g = false) :
    paymentPin3F5 s (16 * b + l) z y x (4 * g + k) = F5.zero := by
  have hdiv : (16 * b + l) / 16 = b := by omega
  have hmod : (16 * b + l) % 16 = l := by omega
  have hmod4 : (16 * b + l) % 4 = l % 4 := by omega
  unfold paymentActive at hact
  unfold paymentPin3F5
  by_cases hg6 : g < 6
  · simp only [hg6, ↓reduceIte, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hact
    have hlt24 : 4 * g + k < 24 := by omega
    have h1019 : ¬(16 * b + l = 1019) := by omega
    have h1017 : ¬(16 * b + l = 1017 ∨ 16 * b + l = 1018) := by omega
    have hl0 : ¬((16 * b + l) % 16 = 0) := by omega
    simp only [h1019, hlt24, h1017, hl0, ↓reduceIte]
  · by_cases hg12 : g < 12
    · simp only [hg6, hg12, ↓reduceIte, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        beq_eq_false_iff_ne, decide_eq_false_iff_not] at hact
      have hge24 : ¬(4 * g + k < 24) := by omega
      have hlt48 : 4 * g + k < 48 := by omega
      by_cases h1019 : 16 * b + l = 1019
      · simp [h1019, sentinelF5, show ¬(4 * g + k = 14) by omega, show ¬(4 * g + k = 15) by omega]
      · have hc1 : ¬(b < 57 ∧ l = 12) := by rcases hact.1 with h | h <;> omega
        have hc2 : ¬(57 ≤ b ∧ b < 63 ∧ l % 4 = 1) := by
          rcases hact.2 with (h | h) | h <;> omega
        simp [h1019, hge24, hlt48, hdiv, hmod, hmod4,
          show ¬(b < 57 ∧ l = 12 ∧ chunkB s b ≤ 4 * g + k - 24) by tauto, hc2]
    · by_cases hg21 : g < 21
      · simp only [hg6, hg12, hg21, ↓reduceIte, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          beq_eq_false_iff_ne] at hact
        have hge24 : ¬(4 * g + k < 24) := by omega
        have hge48 : ¬(4 * g + k < 48) := by omega
        have hlt84 : 4 * g + k < 84 := by omega
        by_cases h1019 : 16 * b + l = 1019
        · simp [h1019, sentinelF5, show ¬(4 * g + k = 14) by omega, show ¬(4 * g + k = 15) by omega]
        · have hc1 : ¬(16 * b + l = 1008 ∨ 16 * b + l = 1010 ∨ 16 * b + l = 1012) := by
            rcases hact with h | ⟨⟨⟨h0, h2⟩, h4⟩, h6⟩ <;> omega
          have hc2 : ¬(16 * b + l = 1014) := by
            rcases hact with h | ⟨⟨⟨h0, h2⟩, h4⟩, h6⟩ <;> omega
          simp [h1019, hge24, hge48, hlt84, hc1, hc2]
      · have hge24 : ¬(4 * g + k < 24) := by omega
        have hge48 : ¬(4 * g + k < 48) := by omega
        have hge84 : ¬(4 * g + k < 84) := by omega
        by_cases h1019 : 16 * b + l = 1019
        · simp [h1019, sentinelF5, show ¬(4 * g + k = 14) by omega, show ¬(4 * g + k = 15) by omega]
        · by_cases hg23 : g < 23
          · simp only [hg6, hg12, hg21, hg23, ↓reduceIte, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              beq_eq_false_iff_ne, decide_eq_false_iff_not] at hact
            have hlt94 : 4 * g + k < 94 := by omega
            simp only [h1019, hge24, hge48, hge84, hlt94, ↓reduceIte, ↓reduceDIte]
            unfold digestsF5
            dsimp only
            rw [hdiv, hmod]
            have hcarry : carryB s ≤ 20 := by
              unfold carryB; cases h : (List.range 20).find? _ <;> simp
              · exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some h))
            have hl11 : l = 11 → ¬(b < 57) := by rcases hact.1 with h | h <;> omega
            have hrng : 34 ≤ b ∧ b < 54 → l ≠ 0 ∧ l ≠ 12 := by
              rcases hact.2 with (h | h) | ⟨h0, h12⟩ <;> omega
            by_cases h11 : l = 11
            · have hb57 : ¬(b < 57) := hl11 h11
              simp only [h11, ↓reduceIte,
                show ¬(b = 56) by omega, show ¬(b = 26) by omega,
                show ¬(b = 28 ∧ s.transfer = true) by omega,
                show ¬(b = 31) by omega, show ¬(b = 53) by omega,
                show ¬(carryB s < 20 ∧ b = 33 + carryB s) by omega]
              rfl
            · rw [ite_eq_right h11]
              by_cases hb34 : 34 ≤ b ∧ b < 54
              · rw [ite_eq_left hb34]
                have ⟨h0, h12⟩ := hrng hb34
                split_ifs <;> simp_all
              · rw [ite_eq_right hb34]
          · simp only [hg6, hg12, hg21, hg23, ↓reduceIte, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              beq_eq_false_iff_ne, decide_eq_false_iff_not] at hact
            have hcarry : carryB s ≤ 20 := by
              unfold carryB; cases h : (List.range 20).find? _ <;> simp
              · exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some h))
            have hmain := hact.1.1.1.1
            have hl11 : l = 11 → ¬(b < 57) := by rcases hmain.1 with h | h <;> omega
            have hrng : 34 ≤ b ∧ b < 54 → l ≠ 0 ∧ l ≠ 12 := by
              rcases hmain.2 with (h | h) | ⟨h0, h12⟩ <;> omega
            have h44 : ¬(16 * b + l = 44) := by rcases hact.1.1.1.2 with h | h <;> omega
            have h508 : ¬(16 * b + l = 508) := by rcases hact.1.1.2 with h | h <;> omega
            have h460 : ¬(16 * b + l = 460) := by rcases hact.1.2 with h | h <;> omega
            have h1010 : ¬(16 * b + l = 1010) := by rcases hact.2 with h | h <;> omega
            simp only [h1019, hge24, hge48, hge84, ↓reduceIte]
            split
            · unfold digestsF5; dsimp only; rw [hdiv, hmod]
              by_cases h11 : l = 11
              · have hb57 : ¬(b < 57) := hl11 h11
                simp only [h11, ↓reduceIte,
                  show ¬(b = 56) by omega, show ¬(b = 26) by omega,
                  show ¬(b = 28 ∧ s.transfer = true) by omega,
                  show ¬(b = 31) by omega, show ¬(b = 53) by omega,
                  show ¬(carryB s < 20 ∧ b = 33 + carryB s) by omega]
                rfl
              · rw [ite_eq_right h11]
                by_cases hb34 : 34 ≤ b ∧ b < 54
                · rw [ite_eq_left hb34]
                  have ⟨h0, h12⟩ := hrng hb34
                  split_ifs <;> simp_all
                · rw [ite_eq_right hb34]
            · unfold scalarF5
              simp [h44, h508, h460, h1010]

def paymentSumF5 (s : Statement) (bs ls : Array F5) (z y x : ℕ → F5) (g : ℕ) : F5 :=
  sumF5 fun b : Fin 64 =>
    fMul (bs[b.val]?.getD F5.zero)
      (sumF5 fun l : Fin 16 =>
        if paymentActive b.val l.val g then
          fMul (ls[l.val]?.getD F5.zero) (packF5 (paymentPin3F5 s (16 * b.val + l.val) z y x) g)
        else F5.zero)

theorem paymentSumF5_toF (s : Statement) (pt : Fin 10 → F5) (z y x : ℕ → F5) (g : ℕ) (hg : g < 24) :
    (paymentSumF5 s (blockTableF5 pt) (localTableF5 pt) z y x g).toF =
      ∑ r : Fin 1024, Payment.selector (fun i => (pt i).toF) r.val *
        Payment.pack (Pin3.payment s r.val (fun m => (z m).toF) (fun m => (y m).toF) (fun m => (x m).toF)) g := by
  unfold paymentSumF5
  rw [sum_fin1024_eq_blocks (fun r => Payment.selector (fun i => (pt i).toF) r *
      Payment.pack (Pin3.payment s r (fun m => (z m).toF) (fun m => (y m).toF) (fun m => (x m).toF)) g),
    sumF5_toF]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [fMul_toF, sumF5_toF, Finset.mul_sum]
  have hbs : (blockTableF5 pt)[b.val]?.getD F5.zero = blockSelectorF5 pt b.val := by simp [blockTableF5]
  rw [hbs, blockSelectorF5_toF]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hls : (localTableF5 pt)[l.val]?.getD F5.zero = localSelectorF5 pt l.val := by simp [localTableF5]
  have hdiv : (16 * b.val + l.val) / 16 = b.val := by have := l.isLt; omega
  have hmod : (16 * b.val + l.val) % 16 = l.val := by have := l.isLt; omega
  rw [selector_eq_block_mul_local, hdiv, hmod, hls]
  cases hact : paymentActive b.val l.val g
  · simp only [Bool.false_eq_true, ↓reduceIte, F5.toF_zero, mul_zero]
    symm
    have hpz : Payment.pack (Pin3.payment s (16 * b.val + l.val)
        (fun m => (z m).toF) (fun m => (y m).toF) (fun m => (x m).toF)) g = 0 := by
      have hp : Pin3.payment s (16 * b.val + l.val) (fun m => (z m).toF) (fun m => (y m).toF) (fun m => (x m).toF) =
          fun k => (paymentPin3F5 s (16 * b.val + l.val) z y x k).toF :=
        (funext (paymentPin3F5_toF s (16 * b.val + l.val) z y x)).symm
      rw [hp, ← packF5_toF (paymentPin3F5 s (16 * b.val + l.val) z y x) g]
      unfold packF5
      have h0 : paymentPin3F5 s (16 * b.val + l.val) z y x (4 * g) = F5.zero := by
        simpa using paymentPin3F5_eq_zero_of_not_active s z y x b.val l.val g 0 l.isLt (by decide) hg hact
      rw [h0,
        paymentPin3F5_eq_zero_of_not_active s z y x b.val l.val g 1 l.isLt (by decide) hg hact,
        paymentPin3F5_eq_zero_of_not_active s z y x b.val l.val g 2 l.isLt (by decide) hg hact,
        paymentPin3F5_eq_zero_of_not_active s z y x b.val l.val g 3 l.isLt (by decide) hg hact]
      simp [fAdd_toF, fMul_toF, F5.toF_zero]
    rw [hpz, mul_zero]
  · simp only [↓reduceIte, fMul_toF, localSelectorF5_toF, packF5_toF]
    have hp : (fun k => (paymentPin3F5 s (16 * b.val + l.val) z y x k).toF) =
        Pin3.payment s (16 * b.val + l.val) (fun m => (z m).toF) (fun m => (y m).toF) (fun m => (x m).toF) :=
      funext (paymentPin3F5_toF s (16 * b.val + l.val) z y x)
    rw [hp, mul_assoc]

/-! ### `Pin3.atSlot` and `Pin3.helperAt` in `F5` -/

def patternEvalF5 (a0 : Col → F5) (i : Link3) (e : Endpoint) (z1 : F5) : F5 :=
  let tagF := F5.ofM ((0x44000000 + i.val : ℕ) : M)
  let tail := fEval (List.ofFn fun k : Fin e.width => a0 (baseCol ⟨(e.start + k.val) % 27, by omega⟩)) z1
  fAdd tagF (fMul z1 tail)

theorem patternEvalF5_toF (a : Fin 4 → Col → F5) (i : Link3) (e : Endpoint) (z1 : F5) :
    (patternEvalF5 (a 0) i e z1).toF =
      (Pin3.pattern (fun c _ => (a 0 (baseCol c)).toF) i e).eval z1.toF := by
  unfold patternEvalF5 Pin3.pattern
  rw [fAdd_toF, fMul_toF, fEval_ofFn, eval_ofFn_sum,
    eval_add, eval_C, eval_mul, eval_X, eval_finsetSum, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · exact f5_ofM_toF _
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Payment.cell, eval_mul, eval_C, eval_pow, eval_X]

def atSlotF5 (s : Statement) (bs ls : Array F5) (a0 : Col → F5)
    (side : Edge → Endpoint) (j : ℕ) (z1 z2 : F5) : F5 × F5 :=
  let denTerm (i : Link3) :=
    let e := side (Pin3.edge i)
    if e.slot = j then
      let atRow := fMul (bs[e.r / 16]?.getD F5.zero) (ls[e.r % 16]?.getD F5.zero)
      fMul atRow (patternEvalF5 a0 i e z1)
    else F5.zero
  let numTerm (i : Link3) :=
    let e := side (Pin3.edge i)
    if e.slot = j ∧ Pin3.enabled s i then
      fMul (bs[e.r / 16]?.getD F5.zero) (ls[e.r % 16]?.getD F5.zero)
    else F5.zero
  (fSub z2 (sumF5 denTerm), sumF5 numTerm)

private theorem edge_endpoints_lt (i : Link3) :
    (Pin3.edge i).src.r < 1024 ∧ (Pin3.edge i).dst.r < 1024 := by
  have h1 : ∀ e ∈ Pin3.edges, e.src.r < 1024 ∧ e.dst.r < 1024 := by decide
  exact h1 (Pin3.edge i) (List.getElem_mem _)

theorem atSlotF5_toF (s : Statement) (x : Fin 10 → F5) (a : Fin 4 → Col → F5)
    (side : Edge → Endpoint) (hside : ∀ i : Link3, (side (Pin3.edge i)).r < 1024)
    (j : ℕ) (z1 z2 : F5) :
    let res := atSlotF5 s (blockTableF5 x) (localTableF5 x) (a 0) side j z1 z2
    let spec := Pin3.atSlot s (fun i => (x i).toF) (fun b c => (a b c).toF) side j (z1.toF, z2.toF)
    res.1.toF = spec.1 ∧ res.2.toF = spec.2 := by
  unfold atSlotF5 Pin3.atSlot
  dsimp only
  have hrow (i : Link3) :
      (fMul ((blockTableF5 x)[(side (Pin3.edge i)).r / 16]?.getD F5.zero)
        ((localTableF5 x)[(side (Pin3.edge i)).r % 16]?.getD F5.zero)).toF =
      Payment.selector (fun k => (x k).toF) (side (Pin3.edge i)).r := by
    have hr := hside i
    have hb : (side (Pin3.edge i)).r / 16 < 64 := by omega
    have hl : (side (Pin3.edge i)).r % 16 < 16 := Nat.mod_lt _ (by decide)
    rw [fMul_toF, selector_eq_block_mul_local]
    simp only [blockTableF5, localTableF5, Array.getElem?_ofFn, hb, hl, ↓reduceDIte,
      Option.getD_some, blockSelectorF5_toF, localSelectorF5_toF]
  refine ⟨?_, ?_⟩
  · rw [fSub_toF, sumF5_toF, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rw [fMul_toF, hrow i, patternEvalF5_toF a i (side (Pin3.edge i)) z1]
    · exact F5.toF_zero
  · rw [sumF5_toF, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hs : (side (Pin3.edge i)).slot = j
    · by_cases he : Pin3.enabled s i = true
      · simp only [hs, he, and_self, ↓reduceIte, hrow i]
      · simp only [hs, he, and_false, ↓reduceIte, F5.toF_zero, Bool.false_eq_true]
    · simp only [hs, false_and, ↓reduceIte, F5.toF_zero]

def helperAtF5 (s : Statement) (bs ls : Array F5) (act : F5)
    (a0 : Col → F5) (z1 z2 h : F5) : F5 :=
  let u := atSlotF5 s bs ls a0 Edge.src 0 z1 z2
  let v := atSlotF5 s bs ls a0 Edge.src 1 z1 z2
  let w := atSlotF5 s bs ls a0 Edge.dst 0 z1 z2
  let y := atSlotF5 s bs ls a0 Edge.dst 1 z1 z2
  let pd := fMul u.1 v.1
  let cd := fMul w.1 y.1
  let pn := fAdd (fMul u.2 v.1) (fMul v.2 u.1)
  let cn := fAdd (fMul w.2 y.1) (fMul y.2 w.1)
  fMul act (fMul (fMul pd cd) (fSub (fMul pd (fAdd (fMul h cd) cn)) (fMul cd pn)))

theorem helperAtF5_toF (s : Statement) (x : Fin 10 → F5) (a : Fin 4 → Col → F5)
    (z1 z2 h : F5) :
    (helperAtF5 s (blockTableF5 x) (localTableF5 x) (activeAtF5 (blockTableF5 x) (localTableF5 x))
      (a 0) z1 z2 h).toF =
      Pin3.helperAt s (fun i => (x i).toF) (fun b c => (a b c).toF) (z1.toF, z2.toF) h.toF := by
  unfold helperAtF5 Pin3.helperAt
  have hu := atSlotF5_toF s x a Edge.src (fun i => (edge_endpoints_lt i).1) 0 z1 z2
  have hv := atSlotF5_toF s x a Edge.src (fun i => (edge_endpoints_lt i).1) 1 z1 z2
  have hw := atSlotF5_toF s x a Edge.dst (fun i => (edge_endpoints_lt i).2) 0 z1 z2
  have hy := atSlotF5_toF s x a Edge.dst (fun i => (edge_endpoints_lt i).2) 1 z1 z2
  dsimp only at hu hv hw hy ⊢
  simp only [fMul_toF, fAdd_toF, fSub_toF, activeAtF5_toF, hu.1, hu.2, hv.1, hv.2,
    hw.1, hw.2, hy.1, hy.2]

/-! ### Full `evalTerminalF5` -/

def evalTerminalF5 (s : Statement) (z00 z01 z10 z11 theta : F5)
    (y : Fin 10 → F5) (mu eta : F5) (x : Fin 10 → F5) (a : Fin 4 → Col → F5) : F5 :=
  let bs := blockTableF5 x
  let ls := localTableF5 x
  let act := activeAtF5 bs ls
  let st (b : Fin 4) (k : ℕ) := a b (baseCol ⟨k % 27, by omega⟩)
  let ps := mkPosStatesF5 ls bs (st 0) (st 2)
  let h31 := helperAtF5 s bs ls act (a 0) z00 z01 (a 0 27)
  let h32 := helperAtF5 s bs ls act (a 0) z10 z11 (a 0 28)
  let pts : Fin 33 → F5 := fun j =>
    if j.val < 7 then evalPosF5 ps (st 1) j.val
    else if j.val < 31 then paymentSumF5 s bs ls (st 0) (st 1) (st 2) (j.val - 7)
    else if j.val = 31 then h31
    else h32
  let comp := fEval (List.ofFn pts) theta
  let eqF := (List.ofFn fun i : Fin 10 =>
    fAdd (fMul (fSub F5.one (y i)) (fSub F5.one (x i))) (fMul (y i) (x i))).foldl fMul F5.one
  let mu2 := fMul mu mu
  fAdd (a 3 29) (fMul eta (fAdd (fMul eqF comp)
    (fMul (fAdd mu (fMul mu2 (fSub F5.one act))) (fAdd (a 0 27) (fMul mu2 (a 0 28))))))

private theorem foldl_fMul_toF' (l : List F5) (init : F5) :
    (l.foldl fMul init).toF = init.toF * (l.map F5.toF).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, fMul_toF, List.map_cons, List.prod_cons]
    ring

theorem evalTerminalF5_toF (s : Statement) (z00 z01 z10 z11 theta : F5)
    (y : Fin 10 → F5) (mu eta : F5) (x : Fin 10 → F5) (a : Fin 4 → Col → F5) :
    (evalTerminalF5 s z00 z01 z10 z11 theta y mu eta x a).toF =
      Pin3.terminalAt s ((z00.toF, z01.toF), (z10.toF, z11.toF)) theta.toF
        (fun i => (y i).toF) mu.toF eta.toF (fun i => (x i).toF) (fun b c => (a b c).toF) := by
  unfold evalTerminalF5 Pin3.terminalAt
  dsimp only
  have hpts : (fun j : Fin 33 =>
      (if j.val < 7 then
        evalPosF5 (mkPosStatesF5 (localTableF5 x) (blockTableF5 x)
          (fun k => a 0 (baseCol ⟨k % 27, by omega⟩))
          (fun k => a 2 (baseCol ⟨k % 27, by omega⟩)))
          (fun k => a 1 (baseCol ⟨k % 27, by omega⟩)) j.val
      else if j.val < 31 then
        paymentSumF5 s (blockTableF5 x) (localTableF5 x)
          (fun k => a 0 (baseCol ⟨k % 27, by omega⟩))
          (fun k => a 1 (baseCol ⟨k % 27, by omega⟩))
          (fun k => a 2 (baseCol ⟨k % 27, by omega⟩)) (j.val - 7)
      else if j.val = 31 then
        helperAtF5 s (blockTableF5 x) (localTableF5 x)
          (activeAtF5 (blockTableF5 x) (localTableF5 x)) (a 0) z00 z01 (a 0 27)
      else
        helperAtF5 s (blockTableF5 x) (localTableF5 x)
          (activeAtF5 (blockTableF5 x) (localTableF5 x)) (a 0) z10 z11 (a 0 28)).toF) =
      Pin3.atPoint s ((z00.toF, z01.toF), (z10.toF, z11.toF))
        (fun i => (x i).toF) (fun b c => (a b c).toF) := by
    funext j
    unfold Pin3.atPoint
    by_cases h7 : j.val < 7
    · rw [ite_eq_left h7, ite_eq_left h7]
      exact evalPosF5_toF x _ _ _ j.val
    · rw [ite_eq_right h7, ite_eq_right h7]
      by_cases h31 : j.val < 31
      · rw [ite_eq_left h31, ite_eq_left h31]
        exact paymentSumF5_toF s x _ _ _ (j.val - 7) (by omega)
      · rw [ite_eq_right h31, ite_eq_right h31]
        by_cases heq : j.val = 31
        · rw [ite_eq_left heq, ite_eq_left heq]
          exact helperAtF5_toF s x a z00 z01 (a 0 27)
        · rw [ite_eq_right heq, ite_eq_right heq]
          exact helperAtF5_toF s x a z10 z11 (a 0 28)
  have heq :
      ((List.ofFn fun i : Fin 10 =>
        fAdd (fMul (fSub F5.one (y i)) (fSub F5.one (x i))) (fMul (y i) (x i))).foldl fMul F5.one).toF =
      ∏ i : Fin 10, ((1 - (y i).toF) * (1 - (x i).toF) + (y i).toF * (x i).toF) := by
    rw [foldl_fMul_toF', F5.toF_one, one_mul, List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [fAdd_toF, fMul_toF, fSub_toF, F5.toF_one]
  simp only [fAdd_toF, fMul_toF, fSub_toF, F5.toF_one, fEval_ofFn, hpts, heq, activeAtF5_toF]
  ring

#print axioms activeAtF5_toF
#print axioms evalPosF5_toF
#print axioms paymentSumF5_toF
#print axioms helperAtF5_toF
#print axioms evalTerminalF5_toF
end V2Model.D1Replay
