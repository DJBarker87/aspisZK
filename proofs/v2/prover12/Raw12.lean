import Num12

namespace V2.Prover12.Num
open V2.Sound V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem oneF : evalF fOne = 1 := by simp [evalF,fOne,eval5]
theorem ofM (n : ℕ) : evalF (fOfM n) = algebraMap M F (n : M) := by
  simp [evalF,fOfM,eval5,cast_mod_pNat]
theorem oneG : evalG gOne = 1 := by simp [evalG,gOne,oneF,evalF_fZero]

theorem powerF (a : FNat) (n : ℕ) : evalF (fPow a n) = evalF a ^ n := by
  induction n with
  | zero => rw [fPow,oneF,pow_zero]
  | succ n ih => rw [fPow,evalF_fMul,ih,pow_succ]

def gPow (a : GNat) : ℕ → GNat
  | 0 => gOne
  | n+1 => gMul (gPow a n) a

theorem powerG (a : GNat) (n : ℕ) : evalG (gPow a n) = evalG a ^ n := by
  induction n with
  | zero => rw [gPow,oneG,pow_zero]
  | succ n ih => rw [gPow,evalG_gMul,ih,pow_succ]

def productF {n : ℕ} (f : Fin n → FNat) := (List.ofFn f).foldr fMul fOne
def sumF {n : ℕ} (f : Fin n → FNat) := (List.ofFn f).foldr fAdd fZero
def sumG {n : ℕ} (f : Fin n → GNat) := (List.ofFn f).foldr gAdd gZero

theorem evalProd {n : ℕ} (f : Fin n → FNat) : evalF (productF f) = ∏ i, evalF (f i) := by
  induction n with
  | zero => simp [productF,oneF]
  | succ n ih =>
    rw [productF,List.ofFn_succ,List.foldr_cons,evalF_fMul,Fin.prod_univ_succ]
    exact congrArg (evalF (f 0) * ·) (ih _)

theorem evalSumF {n : ℕ} (f : Fin n → FNat) : evalF (sumF f) = ∑ i, evalF (f i) := by
  induction n with
  | zero => simp [sumF,evalF_fZero]
  | succ n ih =>
    rw [sumF,List.ofFn_succ,List.foldr_cons,evalF_fAdd,Fin.sum_univ_succ]
    exact congrArg (evalF (f 0) + ·) (ih _)

theorem evalSumG {n : ℕ} (f : Fin n → GNat) : evalG (sumG f) = ∑ i, evalG (f i) := by
  induction n with
  | zero => simp [sumG,evalG_gZero]
  | succ n ih =>
    rw [sumG,List.ofFn_succ,List.foldr_cons,evalG_gAdd,Fin.sum_univ_succ]
    exact congrArg (evalG (f 0) + ·) (ih _)

abbrev Point := Fin 10 → FNat
abbrev Circles := Fin 3 → FNat × FNat
def unpack (a : Point) := fun i => evalF (a i)
def coords (b : Circles) := fun i => (evalF (b i).1,evalF (b i).2)

def carry (a : Point) : ℕ → FNat
  | 0 => fOne
  | k+1 => if h : k < 10 then fMul (a ⟨9-k,by omega⟩) (carry a k) else fZero

def nextPt (a : Point) : Point := fun i =>
  let c := carry a (9-i.val)
  let t := fMul (a i) c
  fSub (fAdd (a i) c) (fAdd t t)

def flip (a : Point) : Point := fun i =>
  if i.val = 6 ∨ i.val = 7 then fSub fOne (a i) else a i

def mle (a : Point) (r : ℕ) :=
  productF fun i : Fin 10 => if r.testBit (9-i.val) then a i else fSub fOne (a i)

theorem carry_ok (a : Point) (k : ℕ) : evalF (carry a k) = succCarry (unpack a) k := by
  induction k with
  | zero => rw [carry,succCarry,oneF]
  | succ k ih =>
    rw [carry,succCarry]
    split
    · rw [evalF_fMul,ih]; rfl
    · exact evalF_fZero

theorem next_ok (a : Point) : unpack (nextPt a) = succPointF (unpack a) := by
  funext i
  change evalF (nextPt a i) = _
  simp only [nextPt,evalF_fAdd,evalF_fSub,evalF_fMul,carry_ok,succPointF,two_mul]
  rfl

theorem flip_ok (a : Point) : unpack (flip a) = xor12PointF (unpack a) := by
  funext i
  simp only [unpack,flip,xor12PointF,apply_ite evalF,evalF_fSub,oneF]

theorem mle_ok (a : Point) (r : ℕ) : evalF (mle a r) = mleWeight (unpack a) r := by
  simp only [mle,evalProd,mleWeight,unpack,apply_ite evalF,evalF_fSub,oneF]

def dbl (x : FNat) : ℕ → FNat
  | 0 => x
  | n+1 =>
    let u := dbl x n
    let t := fMul u u
    fSub (fAdd t t) fOne

theorem dbl_ok (x : FNat) (n : ℕ) : evalF (dbl x n) = iterDoubleF n (evalF x) := by
  induction n with
  | zero => rw [dbl,iterDoubleF]
  | succ k ih =>
    rw [dbl,iterDoubleF]
    simp only [evalF_fSub,oneF,evalF_fAdd,evalF_fMul,ih,pow_two,two_mul]

def basis (x y : FNat) (j : ℕ) := fMul (if j % 2 = 0 then fOne else y)
  (productF fun k : Fin 9 => if (j / 2).testBit k.val then dbl x k.val else fOne)

theorem basis_ok (x y : FNat) (j : ℕ) :
    evalF (basis x y j) = circleBasisF (evalF x) (evalF y) j := by
  simp only [basis,circleBasisF,evalF_fMul,evalProd,apply_ite evalF,dbl_ok,oneF]

def weight (a : Point) (b : Circles) (k j : ℕ) :=
  if k = 0 then if s2InactiveBit j then fOne else fZero
  else if k = 1 then mle a (tauRowNat j)
  else if k = 2 then mle (nextPt a) (tauRowNat j)
  else if k = 3 then mle (flip a) (tauRowNat j)
  else if k = 4 then
    if h : j % 16 < 14 ∧ ((64 ≤ j ∧ j ≤ 319) ∨ (960 ≤ j ∧ j ≤ 1023)) then
      let i : Fin 10 := ⟨if j < 320 then (j-64)/32 else 8+(j-960)/32,by split <;> omega⟩
      fPow (a i) (j%16 + 14*((j/16)%2))
    else fZero
  else if h : 5 ≤ k ∧ k ≤ 7 then
    let p := b ⟨k-5,by omega⟩
    basis p.1 p.2 j
  else fZero

theorem weight_ok (a : Point) (b : Circles) (k j : ℕ) :
    evalF (weight a b k j) = rawWeightF (unpack a) (coords b) k j := by
  simp only [weight,rawWeightF,apply_ite evalF,apply_dite evalF,oneF,evalF_fZero,
    mle_ok,next_ok,flip_ok,powerF,basis_ok,coords]
  rfl

#print axioms weight_ok
end
end V2.Prover12.Num
