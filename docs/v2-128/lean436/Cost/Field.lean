import Cost.Monad
import P6.Payload

/-!
# Computable metered `F = M[X]/(X^5 - X - 6)` and `G = F[Y]/(Y^2 + 1)` arithmetic

Implements `F5` and `G10` directly as tuples of `M = ZMod (2^31 - 1)` limbs
inside `CostM`, proves exact `OpCost` counts (`53` `M`-ops for `F5` mul,
`222` `M`-ops for `G10` mul, `10` `M`-ops for `G10` add/sub/scalar-mul),
and proves exact field-operation correspondence with `V2.Sound.F` and `V2.Sound.G`.
-/

namespace V2.Cost

open V2.Sound V2.Cost.CostM Polynomial
open scoped V2.Sound.Concrete

/-- Concrete 5-limb representation of `F = M[X]/(X^5 - X - 6)`. -/
structure F5 where
  c0 : M
  c1 : M
  c2 : M
  c3 : M
  c4 : M
  deriving DecidableEq, Repr

/-- Concrete 10-limb representation of `G = F[Y]/(Y^2 + 1)`. -/
structure G10 where
  lo : F5
  hi : F5
  deriving DecidableEq, Repr

namespace F5

def zero : F5 := ⟨0, 0, 0, 0, 0⟩
def one  : F5 := ⟨1, 0, 0, 0, 0⟩
def ofM (x : M) : F5 := ⟨x, 0, 0, 0, 0⟩

def toVec (a : F5) : Fin 5 → M
  | ⟨0, _⟩ => a.c0
  | ⟨1, _⟩ => a.c1
  | ⟨2, _⟩ => a.c2
  | ⟨3, _⟩ => a.c3
  | ⟨4, _⟩ => a.c4

def ofVec (v : Fin 5 → M) : F5 := ⟨v 0, v 1, v 2, v 3, v 4⟩

theorem ofVec_toVec (a : F5) : ofVec (toVec a) = a := by
  cases a; rfl

theorem toVec_ofVec (v : Fin 5 → M) : toVec (ofVec v) = v := by
  funext i; fin_cases i <;> rfl

/-- Metered addition in `F5`: `5` base-field additions. -/
def addM (a b : F5) : CostM F5 := do
  let r0 ← mAdd a.c0 b.c0
  let r1 ← mAdd a.c1 b.c1
  let r2 ← mAdd a.c2 b.c2
  let r3 ← mAdd a.c3 b.c3
  let r4 ← mAdd a.c4 b.c4
  CostM.pure ⟨r0, r1, r2, r3, r4⟩

/-- Metered subtraction in `F5`: `5` base-field subtractions. -/
def subM (a b : F5) : CostM F5 := do
  let r0 ← mSub a.c0 b.c0
  let r1 ← mSub a.c1 b.c1
  let r2 ← mSub a.c2 b.c2
  let r3 ← mSub a.c3 b.c3
  let r4 ← mSub a.c4 b.c4
  CostM.pure ⟨r0, r1, r2, r3, r4⟩

/-- Metered scalar multiplication by `M`: `5` base-field multiplications. -/
def mulMM (s : M) (a : F5) : CostM F5 := do
  let r0 ← mMul s a.c0
  let r1 ← mMul s a.c1
  let r2 ← mMul s a.c2
  let r3 ← mMul s a.c3
  let r4 ← mMul s a.c4
  CostM.pure ⟨r0, r1, r2, r3, r4⟩

private def dot2M (a0 b0 a1 b1 : M) : CostM M := do
  let p0 ← mMul a0 b0
  let p1 ← mMul a1 b1
  mAdd p0 p1

private def dot3M (a0 b0 a1 b1 a2 b2 : M) : CostM M := do
  let s ← dot2M a0 b0 a1 b1
  let p2 ← mMul a2 b2
  mAdd s p2

private def dot4M (a0 b0 a1 b1 a2 b2 a3 b3 : M) : CostM M := do
  let s ← dot3M a0 b0 a1 b1 a2 b2
  let p3 ← mMul a3 b3
  mAdd s p3

private def dot5M (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : M) : CostM M := do
  let s ← dot4M a0 b0 a1 b1 a2 b2 a3 b3
  let p4 ← mMul a4 b4
  mAdd s p4

private theorem dot2M_cost (a0 b0 a1 b1 : M) : (dot2M a0 b0 a1 b1).cost = ⟨1, 2, 0, 0, 0, 0⟩ := rfl
private theorem dot3M_cost (a0 b0 a1 b1 a2 b2 : M) :
    (dot3M a0 b0 a1 b1 a2 b2).cost = ⟨2, 3, 0, 0, 0, 0⟩ := by
  simp only [dot3M, bind_cost, dot2M_cost, mMul, mAdd]; rfl
private theorem dot4M_cost (a0 b0 a1 b1 a2 b2 a3 b3 : M) :
    (dot4M a0 b0 a1 b1 a2 b2 a3 b3).cost = ⟨3, 4, 0, 0, 0, 0⟩ := by
  simp only [dot4M, bind_cost, dot3M_cost, mMul, mAdd]; rfl
private theorem dot5M_cost (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : M) :
    (dot5M a0 b0 a1 b1 a2 b2 a3 b3 a4 b4).cost = ⟨4, 5, 0, 0, 0, 0⟩ := by
  simp only [dot5M, bind_cost, dot4M_cost, mMul, mAdd]; rfl

private theorem dot2M_val (a0 b0 a1 b1 : M) :
    (dot2M a0 b0 a1 b1).val = a0 * b0 + a1 * b1 := rfl
private theorem dot3M_val (a0 b0 a1 b1 a2 b2 : M) :
    (dot3M a0 b0 a1 b1 a2 b2).val = a0 * b0 + a1 * b1 + a2 * b2 := rfl
private theorem dot4M_val (a0 b0 a1 b1 a2 b2 a3 b3 : M) :
    (dot4M a0 b0 a1 b1 a2 b2 a3 b3).val = a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 := rfl
private theorem dot5M_val (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : M) :
    (dot5M a0 b0 a1 b1 a2 b2 a3 b3 a4 b4).val =
      a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 := rfl

private def reduceDeg5to8M (d0 d1 d2 d3 d4 d5 d6 d7 d8 : M) : CostM F5 := do
  let s5 ← mMul 6 d5; let r0 ← mAdd d0 s5
  let s6 ← mMul 6 d6; let u1 ← mAdd d1 d5; let r1 ← mAdd u1 s6
  let s7 ← mMul 6 d7; let u2 ← mAdd d2 d6; let r2 ← mAdd u2 s7
  let s8 ← mMul 6 d8; let u3 ← mAdd d3 d7; let r3 ← mAdd u3 s8
  let r4 ← mAdd d4 d8
  CostM.pure ⟨r0, r1, r2, r3, r4⟩

private theorem reduceDeg5to8M_cost (d0 d1 d2 d3 d4 d5 d6 d7 d8 : M) :
    (reduceDeg5to8M d0 d1 d2 d3 d4 d5 d6 d7 d8).cost = ⟨8, 4, 0, 0, 0, 0⟩ := by
  simp only [reduceDeg5to8M, bind_cost, mk_pure_cost, mMul, mAdd]
  rfl

/-- Metered schoolbook multiplication in `F5` modulo `X^5 - X - 6`:
`25` products + `16` additions for degrees `0..8`, plus `4` products by `6` and
`8` additions reducing degrees `5..8` (`29` muls + `24` adds = `53` `M`-ops). -/
def mulM (a b : F5) : CostM F5 := do
  let d0 ← mMul a.c0 b.c0
  let d1 ← dot2M a.c0 b.c1 a.c1 b.c0
  let d2 ← dot3M a.c0 b.c2 a.c1 b.c1 a.c2 b.c0
  let d3 ← dot4M a.c0 b.c3 a.c1 b.c2 a.c2 b.c1 a.c3 b.c0
  let d4 ← dot5M a.c0 b.c4 a.c1 b.c3 a.c2 b.c2 a.c3 b.c1 a.c4 b.c0
  let d5 ← dot4M a.c1 b.c4 a.c2 b.c3 a.c3 b.c2 a.c4 b.c1
  let d6 ← dot3M a.c2 b.c4 a.c3 b.c3 a.c4 b.c2
  let d7 ← dot2M a.c3 b.c4 a.c4 b.c3
  let d8 ← mMul a.c4 b.c4
  reduceDeg5to8M d0 d1 d2 d3 d4 d5 d6 d7 d8

/-- Metered equality test in `F5`: `5` base-field comparisons. -/
def eqM (a b : F5) : CostM Bool := do
  let b0 ← mEq a.c0 b.c0
  let b1 ← mEq a.c1 b.c1
  let b2 ← mEq a.c2 b.c2
  let b3 ← mEq a.c3 b.c3
  let b4 ← mEq a.c4 b.c4
  CostM.pure (b0 && b1 && b2 && b3 && b4)

theorem addM_cost (a b : F5) : (addM a b).cost = ⟨5, 0, 0, 0, 0, 0⟩ := by
  simp only [addM, bind_cost, mk_pure_cost, mAdd]; rfl

theorem subM_cost (a b : F5) : (subM a b).cost = ⟨5, 0, 0, 0, 0, 0⟩ := by
  simp only [subM, bind_cost, mk_pure_cost, mSub]; rfl

theorem mulMM_cost (s : M) (a : F5) : (mulMM s a).cost = ⟨0, 5, 0, 0, 0, 0⟩ := by
  simp only [mulMM, bind_cost, mk_pure_cost, mMul]; rfl

theorem mulM_cost (a b : F5) : (mulM a b).cost = ⟨24, 29, 0, 0, 0, 0⟩ := by
  simp only [mulM, bind_cost, mMul, dot2M_cost, dot3M_cost, dot4M_cost, dot5M_cost,
    reduceDeg5to8M_cost]
  rfl

theorem mulM_fieldOps (a b : F5) : (mulM a b).cost.fieldOps = 53 := by
  rw [mulM_cost]; rfl

theorem eqM_cost (a b : F5) : (eqM a b).cost = ⟨0, 0, 0, 5, 0, 0⟩ := by
  simp only [eqM, bind_cost, mk_pure_cost, mEq]; rfl

theorem eqM_val (a b : F5) : (eqM a b).val = decide (a = b) := by
  cases a; cases b
  simp [eqM, mEq, Bool.and_assoc]

end F5

namespace G10

def zero : G10 := ⟨F5.zero, F5.zero⟩
def one  : G10 := ⟨F5.one, F5.zero⟩
def ofM (x : M) : G10 := ⟨F5.ofM x, F5.zero⟩
def ofF5 (x : F5) : G10 := ⟨x, F5.zero⟩

def addM (a b : G10) : CostM G10 := do
  let lo ← F5.addM a.lo b.lo
  let hi ← F5.addM a.hi b.hi
  CostM.pure ⟨lo, hi⟩

def subM (a b : G10) : CostM G10 := do
  let lo ← F5.subM a.lo b.lo
  let hi ← F5.subM a.hi b.hi
  CostM.pure ⟨lo, hi⟩

def mulMM (s : M) (a : G10) : CostM G10 := do
  let lo ← F5.mulMM s a.lo
  let hi ← F5.mulMM s a.hi
  CostM.pure ⟨lo, hi⟩

def mulF5M (s : F5) (a : G10) : CostM G10 := do
  let lo ← F5.mulM s a.lo
  let hi ← F5.mulM s a.hi
  CostM.pure ⟨lo, hi⟩

/-- Metered multiplication in `G10` modulo `Y^2 + 1`:
`4` `F5`-muls + `2` `F5`-adds/subs = `116` `M`-muls + `106` `M`-adds = `222` `M`-ops. -/
def mulM (a b : G10) : CostM G10 := do
  let ac ← F5.mulM a.lo b.lo
  let bd ← F5.mulM a.hi b.hi
  let ad ← F5.mulM a.lo b.hi
  let bc ← F5.mulM a.hi b.lo
  let lo ← F5.subM ac bd
  let hi ← F5.addM ad bc
  CostM.pure ⟨lo, hi⟩

def eqM (a b : G10) : CostM Bool := do
  let b0 ← F5.eqM a.lo b.lo
  let b1 ← F5.eqM a.hi b.hi
  CostM.pure (b0 && b1)

def isZeroM (a : G10) : CostM Bool := eqM a zero

theorem addM_cost (a b : G10) : (addM a b).cost = ⟨10, 0, 0, 0, 0, 0⟩ := by
  simp only [addM, bind_cost, mk_pure_cost, F5.addM_cost]; rfl

theorem subM_cost (a b : G10) : (subM a b).cost = ⟨10, 0, 0, 0, 0, 0⟩ := by
  simp only [subM, bind_cost, mk_pure_cost, F5.subM_cost]; rfl

theorem mulMM_cost (s : M) (a : G10) : (mulMM s a).cost = ⟨0, 10, 0, 0, 0, 0⟩ := by
  simp only [mulMM, bind_cost, mk_pure_cost, F5.mulMM_cost]; rfl

theorem mulF5M_cost (s : F5) (a : G10) : (mulF5M s a).cost = ⟨48, 58, 0, 0, 0, 0⟩ := by
  simp only [mulF5M, bind_cost, mk_pure_cost, F5.mulM_cost]; rfl

theorem mulM_cost (a b : G10) : (mulM a b).cost = ⟨106, 116, 0, 0, 0, 0⟩ := by
  simp only [mulM, bind_cost, mk_pure_cost, F5.mulM_cost, F5.subM_cost, F5.addM_cost]; rfl

theorem mulM_fieldOps (a b : G10) : (mulM a b).cost.fieldOps = 222 := by
  rw [mulM_cost]; rfl

theorem eqM_cost (a b : G10) : (eqM a b).cost = ⟨0, 0, 0, 10, 0, 0⟩ := by
  simp only [eqM, bind_cost, mk_pure_cost, F5.eqM_cost]; rfl

theorem eqM_val (a b : G10) : (eqM a b).val = decide (a = b) := by
  cases a; cases b
  simp [eqM, F5.eqM_val]

end G10

/-! ### Exact field-operation correspondence with `V2.Sound.F` and `V2.Sound.G` -/

noncomputable section

private def αF : F := AdjoinRoot.root quintic
private def βG : G := AdjoinRoot.root (quadratic F)

private theorem αF_pow5 : αF ^ 5 = αF + 6 := by
  have h : aeval αF quintic = 0 := by
    rw [αF, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [quintic, map_sub, map_pow, aeval_X, map_ofNat] at h
  linear_combination h

private theorem βG_sq : βG ^ 2 = -1 := by
  have h : aeval βG (quadratic F) = 0 := by
    rw [βG, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [quadratic, map_sub, map_pow, aeval_X, aeval_C, map_neg, map_one] at h
  linear_combination h

def F5.toF (a : F5) : F :=
  algebraMap M F a.c0 + algebraMap M F a.c1 * αF + algebraMap M F a.c2 * αF ^ 2 +
    algebraMap M F a.c3 * αF ^ 3 + algebraMap M F a.c4 * αF ^ 4

def G10.toG (a : G10) : G :=
  algebraMap F G a.lo.toF + algebraMap F G a.hi.toF * βG

private def pbF : PowerBasis M F := AdjoinRoot.powerBasis quintic_irreducible.ne_zero
private theorem pbF_dim : pbF.dim = 5 := (AdjoinRoot.powerBasis_dim _).trans degree_f

private def pbG : PowerBasis F G := AdjoinRoot.powerBasis field_tower.1.ne_zero
private theorem pbG_dim : pbG.dim = 2 := by
  rw [pbG, AdjoinRoot.powerBasis_dim, quadratic, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]

/-- Noncomputable inverse `fromF : F → F5`. -/
def F5.fromF (x : F) : F5 :=
  let c := pbF.basis.repr x
  ⟨c (Fin.cast pbF_dim.symm 0), c (Fin.cast pbF_dim.symm 1),
   c (Fin.cast pbF_dim.symm 2), c (Fin.cast pbF_dim.symm 3),
   c (Fin.cast pbF_dim.symm 4)⟩

/-- Noncomputable inverse `fromG : G → G10`. -/
def G10.fromG (z : G) : G10 :=
  let c := pbG.basis.repr z
  ⟨F5.fromF (c (Fin.cast pbG_dim.symm 0)), F5.fromF (c (Fin.cast pbG_dim.symm 1))⟩

private theorem pbF_basis_cast (j : Fin 5) :
    pbF.basis (Fin.cast pbF_dim.symm j) = αF ^ j.val := by
  rw [pbF.basis_eq_pow]
  rfl

private theorem pbG_basis_cast (j : Fin 2) :
    pbG.basis (Fin.cast pbG_dim.symm j) = βG ^ j.val := by
  rw [pbG.basis_eq_pow]
  rfl

private theorem F5.toF_sum (a : F5) :
    a.toF = ∑ i : Fin pbF.dim, a.toVec (Fin.cast pbF_dim i) • pbF.basis i := by
  rw [← (finCongr pbF_dim).symm.sum_comp, Fin.sum_univ_five]
  have heq : ∀ j : Fin 5, (finCongr pbF_dim).symm j = Fin.cast pbF_dim.symm j := fun _ => rfl
  simp only [heq, Fin.cast_cast, Fin.cast_eq_self, pbF_basis_cast, Algebra.smul_def,
    F5.toVec, F5.toF, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
  rfl

theorem F5.fromF_toF (a : F5) : F5.fromF a.toF = a := by
  have hrepr : ∀ j : Fin 5, pbF.basis.repr a.toF (Fin.cast pbF_dim.symm j) = a.toVec j := by
    intro j
    rw [F5.toF_sum a, map_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (Fin.cast pbF_dim.symm j)]
    · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
      rfl
    · intro k _ hne
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (Ne.symm hne), smul_eq_mul, mul_zero]
    · simp
  cases a
  simp only [F5.fromF, hrepr]
  rfl

theorem F5.toF_fromF (x : F) : (F5.fromF x).toF = x := by
  have hsum := pbF.basis.sum_repr x
  rw [F5.toF_sum (F5.fromF x)]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum
  congr 1
  have hcast : ∀ j : Fin 5, (F5.fromF x).toVec j = pbF.basis.repr x (Fin.cast pbF_dim.symm j) := by
    intro j; fin_cases j <;> rfl
  rw [hcast, Fin.cast_cast, Fin.cast_eq_self]

theorem F5.toF_injective : Function.Injective F5.toF :=
  Function.LeftInverse.injective F5.fromF_toF

theorem F5.toF_surjective : Function.Surjective F5.toF :=
  Function.RightInverse.surjective F5.toF_fromF

private theorem G10.toG_sum (a : G10) :
    a.toG = ∑ i : Fin pbG.dim,
      (if (Fin.cast pbG_dim i).val = 0 then a.lo.toF else a.hi.toF) • pbG.basis i := by
  rw [← (finCongr pbG_dim).symm.sum_comp, Fin.sum_univ_two]
  have heq : ∀ j : Fin 2, (finCongr pbG_dim).symm j = Fin.cast pbG_dim.symm j := fun _ => rfl
  simp only [heq, Fin.cast_cast, Fin.cast_eq_self, pbG_basis_cast, Algebra.smul_def,
    G10.toG, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, pow_zero, pow_one, mul_one]

theorem G10.fromG_toG (a : G10) : G10.fromG a.toG = a := by
  have hrepr : ∀ j : Fin 2,
      pbG.basis.repr a.toG (Fin.cast pbG_dim.symm j) =
        if j.val = 0 then a.lo.toF else a.hi.toF := by
    intro j
    rw [G10.toG_sum a, map_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (Fin.cast pbG_dim.symm j)]
    · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
      rfl
    · intro k _ hne
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (Ne.symm hne), smul_eq_mul, mul_zero]
    · simp
  cases a
  simp only [G10.fromG, hrepr, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, F5.fromF_toF]

theorem G10.toG_fromG (z : G) : (G10.fromG z).toG = z := by
  have hsum := pbG.basis.sum_repr z
  rw [G10.toG_sum (G10.fromG z)]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum
  congr 1
  have hcast : ∀ j : Fin 2,
      (if j.val = 0 then (G10.fromG z).lo.toF else (G10.fromG z).hi.toF) =
        pbG.basis.repr z (Fin.cast pbG_dim.symm j) := by
    intro j; fin_cases j <;> simp [G10.fromG, F5.toF_fromF]
  rw [hcast, Fin.cast_cast, Fin.cast_eq_self]

theorem G10.toG_injective : Function.Injective G10.toG :=
  Function.LeftInverse.injective G10.fromG_toG

theorem G10.toG_surjective : Function.Surjective G10.toG :=
  Function.RightInverse.surjective G10.toG_fromG

theorem F5.toF_zero : F5.zero.toF = 0 := by simp [F5.toF, F5.zero]
theorem F5.toF_one : F5.one.toF = 1 := by simp [F5.toF, F5.one]
theorem F5.toF_ofM (x : M) : (F5.ofM x).toF = algebraMap M F x := by simp [F5.toF, F5.ofM]

theorem F5.toF_addM (a b : F5) : (F5.addM a b).val.toF = a.toF + b.toF := by
  simp only [F5.addM, mAdd, bind_val, mk_pure_val, F5.toF, map_add]
  ring

theorem F5.toF_subM (a b : F5) : (F5.subM a b).val.toF = a.toF - b.toF := by
  simp only [F5.subM, mSub, bind_val, mk_pure_val, F5.toF, map_sub]
  ring

theorem F5.toF_mulMM (s : M) (a : F5) :
    (F5.mulMM s a).val.toF = algebraMap M F s * a.toF := by
  simp only [F5.mulMM, mMul, bind_val, mk_pure_val, F5.toF, map_mul]
  ring

theorem F5.toF_mulM (a b : F5) : (F5.mulM a b).val.toF = a.toF * b.toF := by
  simp only [F5.mulM, reduceDeg5to8M, mMul, mAdd, bind_val, mk_pure_val,
    dot2M_val, dot3M_val, dot4M_val, dot5M_val, F5.toF, map_add, map_mul, map_ofNat]
  have h5 : αF ^ 5 = αF + 6 := αF_pow5
  have h6 : αF ^ 6 = αF ^ 2 + 6 * αF := by linear_combination αF * h5
  have h7 : αF ^ 7 = αF ^ 3 + 6 * αF ^ 2 := by linear_combination αF ^ 2 * h5
  have h8 : αF ^ 8 = αF ^ 4 + 6 * αF ^ 3 := by linear_combination αF ^ 3 * h5
  linear_combination
    -(algebraMap M F a.c1 * algebraMap M F b.c4 + algebraMap M F a.c2 * algebraMap M F b.c3 +
      algebraMap M F a.c3 * algebraMap M F b.c2 + algebraMap M F a.c4 * algebraMap M F b.c1) * h5 -
    (algebraMap M F a.c2 * algebraMap M F b.c4 + algebraMap M F a.c3 * algebraMap M F b.c3 +
      algebraMap M F a.c4 * algebraMap M F b.c2) * h6 -
    (algebraMap M F a.c3 * algebraMap M F b.c4 + algebraMap M F a.c4 * algebraMap M F b.c3) * h7 -
    (algebraMap M F a.c4 * algebraMap M F b.c4) * h8

theorem G10.toG_zero : G10.zero.toG = 0 := by simp [G10.toG, G10.zero, F5.toF_zero]
theorem G10.toG_one : G10.one.toG = 1 := by simp [G10.toG, G10.one, F5.toF_one, F5.toF_zero]
theorem G10.toG_ofF5 (x : F5) : (G10.ofF5 x).toG = algebraMap F G x.toF := by
  simp [G10.toG, G10.ofF5, F5.toF_zero]
theorem G10.toG_ofM (x : M) : (G10.ofM x).toG = algebraMap F G (algebraMap M F x) := by
  simp [G10.toG, G10.ofM, F5.toF_ofM, F5.toF_zero]

theorem G10.toG_addM (a b : G10) : (G10.addM a b).val.toG = a.toG + b.toG := by
  simp only [G10.addM, bind_val, mk_pure_val, G10.toG, F5.toF_addM, map_add]
  ring

theorem G10.toG_subM (a b : G10) : (G10.subM a b).val.toG = a.toG - b.toG := by
  simp only [G10.subM, bind_val, mk_pure_val, G10.toG, F5.toF_subM, map_sub]
  ring

theorem G10.toG_mulMM (s : M) (a : G10) :
    (G10.mulMM s a).val.toG = algebraMap F G (algebraMap M F s) * a.toG := by
  simp only [G10.mulMM, bind_val, mk_pure_val, G10.toG, F5.toF_mulMM, map_mul]
  ring

theorem G10.toG_mulF5M (s : F5) (a : G10) :
    (G10.mulF5M s a).val.toG = algebraMap F G s.toF * a.toG := by
  simp only [G10.mulF5M, bind_val, mk_pure_val, G10.toG, F5.toF_mulM, map_mul]
  ring

theorem G10.toG_mulM (a b : G10) : (G10.mulM a b).val.toG = a.toG * b.toG := by
  simp only [G10.mulM, bind_val, mk_pure_val, G10.toG, F5.toF_mulM, F5.toF_subM, F5.toF_addM,
    map_sub, map_add, map_mul]
  have h := βG_sq
  linear_combination -(algebraMap F G a.hi.toF * algebraMap F G b.hi.toF) * h

theorem G10.eqM_iff_toG (a b : G10) : (G10.eqM a b).val = true ↔ a.toG = b.toG := by
  rw [G10.eqM_val, decide_eq_true_eq]
  exact ⟨fun h => congrArg G10.toG h, fun h => G10.toG_injective h⟩

theorem G10.isZeroM_iff_toG (a : G10) : (G10.isZeroM a).val = true ↔ a.toG = 0 := by
  rw [G10.isZeroM, G10.eqM_iff_toG, G10.toG_zero]

end

#print axioms F5.addM_cost
#print axioms F5.mulM_cost
#print axioms F5.mulM_fieldOps
#print axioms F5.toF_mulM
#print axioms G10.mulM_cost
#print axioms G10.mulM_fieldOps
#print axioms G10.toG_mulM
#print axioms G10.toG_fromG
#print axioms G10.isZeroM_iff_toG
end V2.Cost
