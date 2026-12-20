import Cost.Field
import Cost.Elim
import Sound.Count

/-!
# Computable metered fibre geometry, support test, and `N = 2^21` fibre scan

Implements every operation inside the V2 fibre filter (`d.good i` in `P6/Data.lean`)
directly in `CostM` over `M`, `F5`, and `G10`:
1. Circle-point recovery from the two factor tables (`tableA`, `tableB`) and
   9 circle doublings `D₂(x) = 2x^2 - 1` (`45` `M`-ops + inverse scales).
2. 4-lane affine column batching across all `30` committed columns (`27` base `M`
   columns + `2` helper `F5` columns + `1` mask `F5` column).
3. 4-point inverse circle transform (`inv₀`) + cubic Horner fold + `V` comparison.
4. 4-point inverse line transform (`inv₁`) + cubic Horner fold + 64-coefficient
   6-level butterfly evaluation of `final` + comparison.
5. Full scan `filterFibresM` across `scan.order` (`N = 2^21` fibres) stopping at
   `256` successes, with exact equivalence to `IOP.support` and closed-form cost.
-/

namespace V2.Cost

open V2.Sound V2.Sound.IOP V2.Cost.CostM
open scoped V2.Sound.Concrete

abbrev PointM := M × M

/-- Metered complex product on the circle `(x1*x2 - y1*y2, x1*y2 + y1*x2)`:
`4` `mMul` + `2` `mAdd/Sub` = `6` `M`-ops. -/
def mulPtM (a b : PointM) : CostM PointM := do
  let x1 ← mMul a.1 b.1
  let x2 ← mMul a.2 b.2
  let y1 ← mMul a.1 b.2
  let y2 ← mMul a.2 b.1
  let rx ← mSub x1 x2
  let ry ← mAdd y1 y2
  CostM.pure (rx, ry)

theorem mulPtM_cost (a b : PointM) : (mulPtM a b).cost = ⟨2, 4, 0, 0, 0, 0⟩ := by
  simp only [mulPtM, bind_cost, mk_pure_cost, mMul, mSub, mAdd]; rfl

/-- Recover circle point at 21-bit index `u` from the two factor tables
(`tableA` of size `2048`, `tableB` of size `1024`): `2` table reads + `1` complex product. -/
def pointAtM (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM) (u : ℕ) :
    CostM PointM := do
  let a ← readAt tableA ⟨u % 2048, Nat.mod_lt _ (by decide)⟩
  let b ← readAt tableB ⟨(u / 2048) % 1024, Nat.mod_lt _ (by decide)⟩
  mulPtM a b

theorem pointAtM_cost (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM) (u : ℕ) :
    (pointAtM tableA tableB u).cost = ⟨2, 4, 0, 0, 2, 0⟩ := by
  simp only [pointAtM, bind_cost, readAt, mulPtM_cost]; rfl

/-- Geometric quantities for a fibre `u = (v, lane)` computed in `M`:
- circle inverse scales `(1/4, 1/(4y), 1/(4x), 1/(4xy))`,
- line inverse scales `(1/l0, 1/l3, 1/4, 1/(4z))`,
- 6 final doubling factors `(D₂(z), ..., D₂^6(z))` for the 64-entry `final` polynomial. -/
structure FibreGeom where
  lineNode   : M
  circleSc   : Lane → M
  lineInvL0  : M
  lineInvL3  : M
  inv4       : M
  inv4Z      : M
  finalFacts : Fin 6 → M

/-- Compute all base-field geometry for fibre `u = (v, lane)` in `CostM`:
`3` circle points (`18` `M`-ops + `6` reads), `9` doublings (`27` `M`-ops),
`6` base-field inversions (`4, x, y, l0, l3, z`) and `6` base-field multiplications
forming the exact inverse scaling factors. -/
def fibreGeomM (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM) (u : Line₁) :
    CostM FibreGeom := do
  let idx := 4 * u.1.val + u.2.val
  let baseIdx := 4 * u.1.val
  let pu ← pointAtM tableA tableB idx
  let p0 ← pointAtM tableA tableB baseIdx
  let p3 ← pointAtM tableA tableB (baseIdx + 3)
  let lu ← mDouble pu.1
  let l0 ← mDouble p0.1
  let l3 ← mDouble p3.1
  let z  ← mDouble l0
  let f0 ← mDouble z
  let f1 ← mDouble f0
  let f2 ← mDouble f1
  let f3 ← mDouble f2
  let f4 ← mDouble f3
  let f5 ← mDouble f4
  -- Inverse scales in M
  let inv4  ← mInv (4 : M)
  let invX  ← mInv pu.1
  let invY  ← mInv pu.2
  let invL0 ← mInv l0
  let invL3 ← mInv l3
  let invZ  ← mInv z
  let s1 ← mMul inv4 invY
  let s2 ← mMul inv4 invX
  let s3 ← mMul s2 invY
  let inv4Z ← mMul inv4 invZ
  CostM.pure {
    lineNode := lu
    circleSc := fun k : Lane =>
      match k.val with
      | 0 => inv4
      | 1 => s1
      | 2 => s2
      | _ => s3
    lineInvL0 := invL0
    lineInvL3 := invL3
    inv4 := inv4
    inv4Z := inv4Z
    finalFacts := fun k : Fin 6 =>
      match k.val with
      | 0 => f0
      | 1 => f1
      | 2 => f2
      | 3 => f3
      | 4 => f4
      | _ => f5
  }

def fibreGeomCost : OpCost := ⟨26, 26, 6, 0, 6, 0⟩

theorem fibreGeomM_cost (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM) (u : Line₁) :
    (fibreGeomM tableA tableB u).cost = fibreGeomCost := by
  simp only [fibreGeomM, bind_cost, mk_pure_cost, pointAtM_cost, mDouble_cost, mInv, mMul]
  rfl

/-- Concrete V2 oracle/message representation in `M`, `F5`, and `G10`. -/
structure ConcreteInput where
  baseWord   : Circle → Fin 27 → M
  maskWord   : Circle → F5
  helperWord : Circle → Fin 2 → F5
  Vword      : Line₁ → G10
  finalCoeff : Tail → G10
  gCoeff     : Fin 29 → G10
  alpha0     : G10
  alpha1     : G10

def batchBaseM (inp : ConcreteInput) (c : Circle) : CostM G10 := do
  let w0 ← readAt (inp.baseWord c) 0
  let baseTerms ← tabM fun j : Fin 26 => do
    let w ← readAt (inp.baseWord c) ⟨j.val + 1, by omega⟩
    let g ← readAt inp.gCoeff ⟨j.val, by omega⟩
    G10.mulMM w g
  foldListM G10.addM (G10.ofM w0) (List.ofFn baseTerms)

def batchF5TermM (acc : G10) (f : F5) (g : G10) : CostM G10 := do
  let t ← G10.mulF5M f g
  G10.addM acc t

/-- Metered affine combination across all `30` columns at one circle point `c`:
`W_0 + ∑_{j=0}^{25} g_j * base_{j+1} + g_{26} * H_1 + g_{27} * H_2 + g_{28} * D`.
Uses `G10.mulMM` for the `26` base-field columns and `G10.mulF5M` for the `3`
quintic columns, charging every memory read and every base-field operation. -/
def batchPointM (inp : ConcreteInput) (c : Circle) : CostM G10 := do
  let acc0 ← batchBaseM inp c
  let h0 ← readAt (inp.helperWord c) 0
  let g26 ← readAt inp.gCoeff ⟨26, by decide⟩
  let acc1 ← batchF5TermM acc0 h0 g26
  let h1 ← readAt (inp.helperWord c) 1
  let g27 ← readAt inp.gCoeff ⟨27, by decide⟩
  let acc2 ← batchF5TermM acc1 h1 g27
  let mk ← readAt inp.maskWord c
  let g28 ← readAt inp.gCoeff ⟨28, by decide⟩
  batchF5TermM acc2 mk g28

/-- Upper bound on one circle-point affine combination:
- `fieldAdd`: `26 * 10 + 3 * (48 + 10) = 434`
- `fieldMul`: `26 * 10 + 3 * 58 = 434`
- `memRead` : `1 + 26 * 2 + 3 * 2 = 59`
Total: `868` `M`-ops + `59` reads per circle point. -/
def batchPointCost : OpCost := ⟨434, 434, 0, 0, 59, 0⟩

private theorem batchBaseM_cost_le (inp : ConcreteInput) (c : Circle) :
    (batchBaseM inp c).cost ≤ ⟨260, 260, 0, 0, 53, 0⟩ := by
  let mkTerms := tabM fun j : Fin 26 => do
    let w ← readAt (inp.baseWord c) ⟨j.val + 1, by omega⟩
    let g ← readAt inp.gCoeff ⟨j.val, by omega⟩
    G10.mulMM w g
  have htab : mkTerms.cost = 26 • ⟨0, 10, 0, 0, 2, 0⟩ := by
    simp only [mkTerms, tabM_cost, bind_cost, readAt, G10.mulMM_cost]
    rw [sumFin_const]; rfl
  have hfold : (foldListM G10.addM (G10.ofM (inp.baseWord c 0)) (List.ofFn mkTerms.val)).cost ≤
      26 • ⟨10, 0, 0, 0, 0, 0⟩ := by
    have hf := foldListM_cost_le G10.addM (G10.ofM (inp.baseWord c 0))
      (List.ofFn mkTerms.val) (c := ⟨10, 0, 0, 0, 0, 0⟩)
      (fun a b => by rw [G10.addM_cost]; exact OpCost.le_refl _)
    simpa [List.length_ofFn] using hf
  have hcost : (batchBaseM inp c).cost =
      OpCost.ofRead 1 + (mkTerms.cost +
        (foldListM G10.addM (G10.ofM (inp.baseWord c 0)) (List.ofFn mkTerms.val)).cost) := by
    simp only [batchBaseM, bind_cost, readAt, mkTerms]
  rw [hcost, htab]
  have htot := OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
    (OpCost.add_le_add (OpCost.le_refl (26 • ⟨0, 10, 0, 0, 2, 0⟩)) hfold)
  refine OpCost.le_trans htot ?_
  have heq :
      OpCost.ofRead 1 + (26 • (⟨0, 10, 0, 0, 2, 0⟩ : OpCost) + 26 • (⟨10, 0, 0, 0, 0, 0⟩ : OpCost)) =
      ⟨260, 260, 0, 0, 53, 0⟩ := rfl
  rw [heq]; exact OpCost.le_refl _

private theorem batchF5TermM_cost (acc : G10) (f : F5) (g : G10) :
    (batchF5TermM acc f g).cost = ⟨58, 58, 0, 0, 0, 0⟩ := by
  simp only [batchF5TermM, bind_cost, G10.mulF5M_cost, G10.addM_cost]; rfl

theorem batchPointM_cost_le (inp : ConcreteInput) (c : Circle) :
    (batchPointM inp c).cost ≤ batchPointCost := by
  have hb := batchBaseM_cost_le inp c
  have hcost : (batchPointM inp c).cost =
      (batchBaseM inp c).cost +
        (OpCost.ofRead 1 + (OpCost.ofRead 1 + (⟨58, 58, 0, 0, 0, 0⟩ +
          (OpCost.ofRead 1 + (OpCost.ofRead 1 + (⟨58, 58, 0, 0, 0, 0⟩ +
            (OpCost.ofRead 1 + (OpCost.ofRead 1 + ⟨58, 58, 0, 0, 0, 0⟩)))))))) := by
    simp only [batchPointM, bind_cost, readAt, batchF5TermM_cost]
  rw [hcost]
  refine OpCost.le_trans (OpCost.add_le_add hb (OpCost.le_refl _)) ?_
  have heq :
      (⟨260, 260, 0, 0, 53, 0⟩ : OpCost) +
        (OpCost.ofRead 1 + (OpCost.ofRead 1 + (⟨58, 58, 0, 0, 0, 0⟩ +
          (OpCost.ofRead 1 + (OpCost.ofRead 1 + (⟨58, 58, 0, 0, 0, 0⟩ +
            (OpCost.ofRead 1 + (OpCost.ofRead 1 + ⟨58, 58, 0, 0, 0, 0⟩)))))))) =
      batchPointCost := rfl
  rw [heq]; exact OpCost.le_refl _

/-- Metered 4-point inverse circle transform over `G10`:
`8` `G10` adds/subs + `4` `G10 × M` scales = `80` `fieldAdd` + `40` `fieldMul`. -/
def circleInvG10M (sc : Lane → M) (vals : Lane → G10) : CostM (Lane → G10) := do
  let a0 ← readAt vals 0; let a1 ← readAt vals 1
  let a2 ← readAt vals 2; let a3 ← readAt vals 3
  let uP ← G10.addM a0 a1; let uM ← G10.subM a0 a1
  let vP ← G10.addM a3 a2; let vM ← G10.subM a3 a2
  let c0 ← G10.addM uP vP; let c1 ← G10.addM uM vM
  let c2 ← G10.subM uP vP; let c3 ← G10.subM uM vM
  let s0 ← readAt sc 0; let r0 ← G10.mulMM s0 c0
  let s1 ← readAt sc 1; let r1 ← G10.mulMM s1 c1
  let s2 ← readAt sc 2; let r2 ← G10.mulMM s2 c2
  let s3 ← readAt sc 3; let r3 ← G10.mulMM s3 c3
  CostM.pure fun k : Lane =>
    match k.val with
    | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3

def circleInvG10Cost : OpCost := ⟨80, 40, 0, 0, 8, 0⟩

theorem circleInvG10M_cost (sc : Lane → M) (vals : Lane → G10) :
    (circleInvG10M sc vals).cost = circleInvG10Cost := by
  simp only [circleInvG10M, bind_cost, mk_pure_cost, readAt, G10.addM_cost, G10.subM_cost,
    G10.mulMM_cost]
  rfl

/-- Metered 4-point inverse line transform over `G10` (`PROOF128.md:165`):
`8` `G10` adds/subs + `6` `G10 × M` scales = `80` `fieldAdd` + `60` `fieldMul`. -/
def lineInvG10M (invL0 invL3 inv4 inv4Z : M) (vals : Lane → G10) : CostM (Lane → G10) := do
  let a0 ← readAt vals 0; let a1 ← readAt vals 1
  let a2 ← readAt vals 2; let a3 ← readAt vals 3
  let uP ← G10.addM a0 a1
  let uM0 ← G10.subM a0 a1; let uM ← G10.mulMM invL0 uM0
  let vP ← G10.addM a3 a2
  let vM0 ← G10.subM a3 a2; let vM ← G10.mulMM invL3 vM0
  let c0 ← G10.addM uP vP; let r0 ← G10.mulMM inv4 c0
  let c1 ← G10.addM uM vM; let r1 ← G10.mulMM inv4 c1
  let c2 ← G10.subM uP vP; let r2 ← G10.mulMM inv4Z c2
  let c3 ← G10.subM uM vM; let r3 ← G10.mulMM inv4Z c3
  CostM.pure fun k : Lane =>
    match k.val with
    | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3

def lineInvG10Cost : OpCost := ⟨80, 60, 0, 0, 4, 0⟩

theorem lineInvG10M_cost (invL0 invL3 inv4 inv4Z : M) (vals : Lane → G10) :
    (lineInvG10M invL0 invL3 inv4 inv4Z vals).cost = lineInvG10Cost := by
  simp only [lineInvG10M, bind_cost, mk_pure_cost, readAt, G10.addM_cost, G10.subM_cost,
    G10.mulMM_cost]
  rfl

/-- Metered cubic Horner evaluation `c0 + α * (c1 + α * (c2 + α * c3))` over `G10`:
`3` `G10` muls + `3` `G10` adds = `348` `fieldAdd` + `348` `fieldMul` = `696` `M`-ops. -/
def horner3M (c : Lane → G10) (α : G10) : CostM G10 := do
  let c3 ← readAt c 3
  let c2 ← readAt c 2
  let c1 ← readAt c 1
  let c0 ← readAt c 0
  let t1 ← G10.mulM α c3; let s1 ← G10.addM c2 t1
  let t2 ← G10.mulM α s1; let s2 ← G10.addM c1 t2
  let t3 ← G10.mulM α s2; G10.addM c0 t3

def horner3Cost : OpCost := ⟨348, 348, 0, 0, 4, 0⟩

theorem horner3M_cost (c : Lane → G10) (α : G10) :
    (horner3M c α).cost = horner3Cost := by
  simp only [horner3M, bind_cost, readAt, G10.mulM_cost, G10.addM_cost]
  rfl

/-- One butterfly folding level on `2n` `G10` coefficients with base-field factor `t : M`:
computes `a + t * b` for each adjacent pair (`n` pairs = `n * 20` `M`-ops + `2n` reads). -/
def foldPairLevelM (n : ℕ) (t : M) (coeffs : Fin (n + n) → G10) : CostM (Fin n → G10) :=
  tabM fun i : Fin n => do
    let a ← readAt coeffs ⟨2 * i.val, by omega⟩
    let b ← readAt coeffs ⟨2 * i.val + 1, by omega⟩
    let tb ← G10.mulMM t b
    G10.addM a tb

theorem foldPairLevelM_cost (n : ℕ) (t : M) (coeffs : Fin (n + n) → G10) :
    (foldPairLevelM n t coeffs).cost = n • ⟨10, 10, 0, 0, 2, 0⟩ := by
  rw [foldPairLevelM, tabM_cost]
  have h1 : ∀ i : Fin n,
      (do let a ← readAt coeffs ⟨2 * i.val, by omega⟩
          let b ← readAt coeffs ⟨2 * i.val + 1, by omega⟩
          let tb ← G10.mulMM t b
          G10.addM a tb).cost = ⟨10, 10, 0, 0, 2, 0⟩ := by
    intro i
    simp only [bind_cost, readAt, G10.mulMM_cost, G10.addM_cost]
    rfl
  simp only [h1, sumFin_const]

/-- 6-level butterfly evaluation of the 64-coefficient final polynomial over `G10`
at the 6 doubling factors `fs : Fin 6 → M` (`63` butterfly pairs = `630` adds +
`630` muls = `1,260` `M`-ops, plus `63 * 2 + 6 + 1 = 133` reads). -/
def evalFinal64M (coeffs : Tail → G10) (fs : Fin 6 → M) : CostM G10 := do
  let f0 ← readAt fs 0; let l1 ← foldPairLevelM 32 f0 coeffs
  let f1 ← readAt fs 1; let l2 ← foldPairLevelM 16 f1 l1
  let f2 ← readAt fs 2; let l3 ← foldPairLevelM 8  f2 l2
  let f3 ← readAt fs 3; let l4 ← foldPairLevelM 4  f3 l3
  let f4 ← readAt fs 4; let l5 ← foldPairLevelM 2  f4 l4
  let f5 ← readAt fs 5; let l6 ← foldPairLevelM 1  f5 l5
  readAt l6 0

def evalFinal64Cost : OpCost := ⟨630, 630, 0, 0, 133, 0⟩

theorem evalFinal64M_cost (coeffs : Tail → G10) (fs : Fin 6 → M) :
    (evalFinal64M coeffs fs).cost = evalFinal64Cost := by
  simp only [evalFinal64M, bind_cost, readAt, foldPairLevelM_cost]
  rfl

/-- Complete metered fibre support test (`left u = 0 ∧ right u = 0`) at fibre `u : Line₁`. -/
def testFibreM (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (inp : ConcreteInput) (u : Line₁) : CostM Bool := do
  let geom ← fibreGeomM tableA tableB u
  let bw ← tabM fun a : Lane => batchPointM inp (u, a)
  let uChan ← circleInvG10M geom.circleSc bw
  let fold0Val ← horner3M uChan inp.alpha0
  let vAtU ← readAt inp.Vword u
  let leftDiff ← G10.subM fold0Val vAtU
  let leftZero ← G10.isZeroM leftDiff
  let vChan ← lineInvG10M geom.lineInvL0 geom.lineInvL3 geom.inv4 geom.inv4Z
    (fun a : Lane => inp.Vword (u.1, a))
  let fold1Val ← horner3M vChan inp.alpha1
  let finalVal ← evalFinal64M inp.finalCoeff geom.finalFacts
  let rightDiff ← G10.subM fold1Val finalVal
  let rightZero ← G10.isZeroM rightDiff
  CostM.pure (leftZero && rightZero)

/-- Closed-form per-fibre cost bound (`M`-ops + cmps + memReads):
- `fieldAdd = 26 + 4*434 + 80 + 348 + 10 + 80 + 348 + 630 + 10 = 3,268`
- `fieldMul = 25 + 4*434 + 40 + 348 + 60 + 348 + 630 = 3,187`
- `fieldInv = 6`
- `fieldOps = 6,461` base-field `M`-ops (vs `89,289` conservative bound in `PROOF128.md:173`)
- `cmp      = 20`
- `memRead  = 6 + 4*59 + 8 + 4 + 1 + 4 + 4 + 133 = 396`. -/
def testFibreCost : OpCost := ⟨3268, 3188, 6, 20, 396, 0⟩

theorem testFibreCost_fieldOps : testFibreCost.fieldOps = 6462 := rfl

theorem testFibreM_cost_le (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (inp : ConcreteInput) (u : Line₁) :
    (testFibreM tableA tableB inp u).cost ≤ testFibreCost := by
  simp only [testFibreM, bind_cost, mk_pure_cost, OpCost.add_zero, fibreGeomM_cost, tabM_cost,
    circleInvG10M_cost, horner3M_cost, readAt, G10.subM_cost, G10.isZeroM, G10.eqM_cost,
    lineInvG10M_cost, evalFinal64M_cost]
  have hbw : sumFin (fun a : Lane => (batchPointM inp (u, a)).cost) ≤ 4 • batchPointCost :=
    sumFin_le_const fun a => batchPointM_cost_le inp (u, a)
  let tailC : OpCost :=
    circleInvG10Cost + (horner3Cost + (OpCost.ofRead 1 + (⟨10, 0, 0, 0, 0, 0⟩ +
      (⟨0, 0, 0, 10, 0, 0⟩ + (lineInvG10Cost + (horner3Cost + (evalFinal64Cost +
        (⟨10, 0, 0, 0, 0, 0⟩ + ⟨0, 0, 0, 10, 0, 0⟩))))))))
  have htot := OpCost.add_le_add (OpCost.le_refl fibreGeomCost)
    (OpCost.add_le_add hbw (OpCost.le_refl tailC))
  refine OpCost.le_trans htot ?_
  have heq : fibreGeomCost + (4 • batchPointCost + tailC) = testFibreCost := rfl
  rw [heq]
  exact OpCost.le_refl _

/-- Metered fibre scan across `scan.order` (`N = 2,097,152` fibres), stopping
as soon as `256` matching fibres are found. -/
def filterFibresM (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (inp : ConcreteInput) (scan : Scan) : CostM (List Line₁) :=
  filterTakeM (testFibreM tableA tableB inp) 256 scan.order

/-- Closed-form worst-case cost bound for scanning up to `N = 2^21` fibres. -/
def filterFibresCost : OpCost :=
  N • (OpCost.ofCmp 1 + testFibreCost) + OpCost.ofCmp 1

theorem filterFibresM_cost_le (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (inp : ConcreteInput) (scan : Scan) :
    (filterFibresM tableA tableB inp scan).cost ≤ filterFibresCost := by
  have h := filterTakeM_cost_le (testFibreM tableA tableB inp) 256 scan.order
    (c := testFibreCost) (testFibreM_cost_le tableA tableB inp)
  rw [(Sound.IOP.Cost.scan_limit scan).1] at h
  exact h

/-! ### Exact correspondence between concrete `M`/`F5`/`G10` operations and `IOP` -/

/-- Specification certifying that a `Geometry M F G` uses the concrete V2
circle/line doubling basis and four-point transforms realised by `tableA`, `tableB`. -/
structure RealizesGeometry (D : Geometry M F G)
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM) : Prop where
  b_eq : D.b = algebraMap M F
  e_eq : D.e = algebraMap F G
  lineNode_eq : ∀ u : Line₁,
    D.nodes.y u = algebraMap F G (algebraMap M F (fibreGeomM tableA tableB u).val.lineNode)
  linePoly_eq : ∀ (u : Line₁) (j : Mid),
    (D.line.poly (Pi.single j 1)).eval (D.nodes.y u) =
      algebraMap F G (algebraMap M F
        ((expand256M (doublingFactors8M (fibreGeomM tableA tableB u).val.lineNode).val).val j))
  inv0_eq : ∀ (u : Line₁) (vals : Lane → G10) (k : Lane),
    D.inv₀ u (fun a => (vals a).toG) k =
      ((circleInvG10M (fibreGeomM tableA tableB u).val.circleSc vals).val k).toG
  inv0_base : ∀ (u : Line₁) (vals : Lane → M) (k : Lane),
    D.inv₀ u (fun a => algebraMap F G (algebraMap M F (vals a))) k =
      algebraMap F G (algebraMap M F
        ((circleInv4M (fibreGeomM tableA tableB u).val.circleSc vals).val k))
  inv1_eq : ∀ (u : Line₁) (vals : Lane → G10) (k : Lane),
    let g := (fibreGeomM tableA tableB u).val
    D.inv₁ u.1 (fun a => (vals a).toG) k =
      ((lineInvG10M g.lineInvL0 g.lineInvL3 g.inv4 g.inv4Z vals).val k).toG
  lastPoly_eq : ∀ (u : Line₁) (coeffs : Tail → G10),
    (D.last.poly (fun t => (coeffs t).toG)).eval (D.nodes.z u.1) =
      ((evalFinal64M coeffs (fibreGeomM tableA tableB u).val.finalFacts).val).toG

/-- Concrete input matches abstract IOP `Messages M F G` and `Coins D m`. -/
structure MatchesInput (D : Geometry M F G) (T : Messages M F G)
    (w : Coins D Record.excluded) (inp : ConcreteInput) : Prop where
  base   : ∀ c j, inp.baseWord c j = T.base c j
  mask   : ∀ c, (inp.maskWord c).toF = T.mask c
  helper : ∀ c j, (inp.helperWord c j).toF = T.helpers c j
  V      : ∀ u, (inp.Vword u).toG = T.V u
  final  : ∀ t, (inp.finalCoeff t).toG = T.final t
  gCoeff : ∀ j, (inp.gCoeff j).toG = (w .affineBatch : Coeff G) j
  alpha0 : inp.alpha0.toG = (w .fold₀ : G)
  alpha1 : inp.alpha1.toG = (w .fold₁ : G)

private theorem foldListM_G10_addM_toG (init : G10) (l : List G10) :
    (foldListM G10.addM init l).val.toG = init.toG + (l.map G10.toG).sum := by
  induction l generalizing init with
  | nil => simp [foldListM]
  | cons x xs ih =>
    simp only [foldListM, bind_val, ih, G10.toG_addM, List.map_cons, List.sum_cons]
    ring

private theorem sum_fin29_split {α : Type} [AddCommMonoid α] (f : Fin 29 → α) :
    (∑ j : Fin 29, f j) =
      (∑ j : Fin 26, f ⟨j.val, by omega⟩) +
        f ⟨26, by decide⟩ + f ⟨27, by decide⟩ + f ⟨28, by decide⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

private theorem batch_sum_eq (coeff : Fin 29 → G)
    (base : Fin 27 → M) (helpers : Fin 2 → F) (mask : F) :
    (algebraMap F G) ((algebraMap M F) (base 0)) +
      (∑ j : Fin 26, coeff ⟨j.val, by omega⟩ *
        (algebraMap F G) ((algebraMap M F) (base ⟨j.val + 1, by omega⟩))) +
      (algebraMap F G) (helpers 0) * coeff ⟨26, by decide⟩ +
      (algebraMap F G) (helpers 1) * coeff ⟨27, by decide⟩ +
      (algebraMap F G) mask * coeff ⟨28, by decide⟩ =
    (algebraMap F G) ((algebraMap M F) (base 0)) +
      ∑ j : Fin 29, coeff j *
        (algebraMap F G) (if h : j.succ.val < 27 then (algebraMap M F) (base ⟨j.succ.val, h⟩)
          else if k : j.succ.val < 29 then helpers ⟨j.succ.val - 27, by omega⟩
          else mask) := by
  let term : Fin 29 → G := fun j =>
    coeff j *
      (algebraMap F G) (if h : j.succ.val < 27 then (algebraMap M F) (base ⟨j.succ.val, h⟩)
        else if k : j.succ.val < 29 then helpers ⟨j.succ.val - 27, by omega⟩
        else mask)
  change _ = (algebraMap F G) ((algebraMap M F) (base 0)) + ∑ j : Fin 29, term j
  rw [sum_fin29_split term]
  have h26 : (∑ j : Fin 26, term ⟨j.val, by omega⟩) =
      ∑ j : Fin 26, coeff ⟨j.val, by omega⟩ *
        (algebraMap F G) ((algebraMap M F) (base ⟨j.val + 1, by omega⟩)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [term]
    have hj : j.val + 1 < 27 := by omega
    simp only [Fin.val_succ, hj, ↓reduceDIte]
  have ht26 : term ⟨26, by decide⟩ =
      coeff ⟨26, by decide⟩ * (algebraMap F G) (helpers 0) := by
    dsimp only [term]; simp only [Fin.val_succ, show ¬(26 + 1 < 27) by decide,
      show 26 + 1 < 29 by decide, ↓reduceDIte]; rfl
  have ht27 : term ⟨27, by decide⟩ =
      coeff ⟨27, by decide⟩ * (algebraMap F G) (helpers 1) := by
    dsimp only [term]; simp only [Fin.val_succ, show ¬(27 + 1 < 27) by decide,
      show 27 + 1 < 29 by decide, ↓reduceDIte]; rfl
  have ht28 : term ⟨28, by decide⟩ =
      coeff ⟨28, by decide⟩ * (algebraMap F G) mask := by
    dsimp only [term]; simp only [Fin.val_succ, show ¬(28 + 1 < 27) by decide,
      show ¬(28 + 1 < 29) by decide, ↓reduceDIte]
  rw [h26, ht26, ht27, ht28,
    mul_comm ((algebraMap F G) (helpers 0)),
    mul_comm ((algebraMap F G) (helpers 1)),
    mul_comm ((algebraMap F G) mask)]
  simp only [add_assoc]

private theorem foldListM_G10_addM_ofFn {n : ℕ} (acc : G10) (f : Fin n → G10) :
    (foldListM G10.addM acc (List.ofFn f)).val.toG = acc.toG + ∑ i : Fin n, (f i).toG := by
  induction n generalizing acc with
  | zero => simp [foldListM]
  | succ n ih =>
    rw [List.ofFn_succ, foldListM, bind_val, ih, G10.toG_addM, Fin.sum_univ_succ, add_assoc]

private theorem batchBaseM_val (inp : ConcreteInput) (c : Circle) :
    (batchBaseM inp c).val =
      (foldListM G10.addM (G10.ofM (inp.baseWord c 0))
        (List.ofFn fun j : Fin 26 =>
          (G10.mulMM (inp.baseWord c ⟨j.val + 1, by omega⟩)
            (inp.gCoeff ⟨j.val, by omega⟩)).val)).val := by
  rw [batchBaseM, bind_val, bind_val]
  dsimp only [readAt]
  rw [tabM_val]
  congr 1

private theorem batchBaseM_toG (inp : ConcreteInput) (c : Circle) :
    (batchBaseM inp c).val.toG =
      (algebraMap F G) ((algebraMap M F) (inp.baseWord c 0)) +
        ∑ j : Fin 26, (inp.gCoeff ⟨j.val, by omega⟩).toG *
          (algebraMap F G) ((algebraMap M F) (inp.baseWord c ⟨j.val + 1, by omega⟩)) := by
  rw [batchBaseM_val, foldListM_G10_addM_ofFn, G10.toG_ofM]
  apply congrArg ((algebraMap F G) ((algebraMap M F) (inp.baseWord c 0)) + ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [G10.toG_mulMM, mul_comm]

private theorem batchF5TermM_toG (acc : G10) (f : F5) (g : G10) :
    (batchF5TermM acc f g).val.toG = acc.toG + algebraMap F G f.toF * g.toG := by
  simp only [batchF5TermM, bind_val, G10.toG_addM, G10.toG_mulF5M]

private theorem batchPointM_toG {D : Geometry M F G} {tableA tableB}
    (hG : RealizesGeometry D tableA tableB) {T : Messages M F G}
    {w : Coins D Record.excluded} {inp : ConcreteInput}
    (hI : MatchesInput D T w inp) (c : Circle) :
    (batchPointM inp c).val.toG = Bword D Record.excluded T w c := by
  unfold batchPointM
  simp only [bind_val, readAt, batchF5TermM_toG, batchBaseM_toG]
  simp only [hI.base, hI.helper, hI.mask, hI.gCoeff]
  unfold Bword batch word
  simp only [hG.b_eq, hG.e_eq, smul_eq_mul, Fin.val_zero, show (0 : ℕ) < 27 by decide, ↓reduceDIte]
  exact batch_sum_eq (w .affineBatch) (T.base c) (T.helpers c) (T.mask c)

private theorem horner3M_toG (c : Lane → G10) (α : G10) :
    (horner3M c α).val.toG = mix (fun j _ => (c j).toG) α.toG () := by
  unfold mix
  rw [Fin.sum_univ_four]
  have h3 : (3 : Lane).val = 3 := rfl
  simp only [horner3M, bind_val, readAt, G10.toG_addM, G10.toG_mulM,
    Fin.val_zero, Fin.val_one, Fin.val_two, h3, pow_zero, pow_one, one_mul]
  ring

attribute [local irreducible] Sound.IOP.support

theorem testFibreM_iff_mem_support {D : Geometry M F G} {tableA tableB}
    (hG : RealizesGeometry D tableA tableB) {T : Messages M F G}
    {w : Coins D Record.excluded} {inp : ConcreteInput}
    (hI : MatchesInput D T w inp) (u : Line₁) :
    (testFibreM tableA tableB inp u).val = true ↔ u ∈ support D Record.excluded T w := by
  rw [in_support]
  unfold testFibreM
  simp only [bind_val, mk_pure_val, tabM_val, readAt, Bool.and_eq_true, G10.isZeroM_iff_toG,
    G10.toG_subM, sub_eq_zero]
  have hbw : (fun a : Lane => ((batchPointM inp (u, a)).val).toG) =
      fun a : Lane => Bword D Record.excluded T w (u, a) :=
    funext fun a => batchPointM_toG hG hI (u, a)
  have hleft :
      (horner3M (circleInvG10M (fibreGeomM tableA tableB u).val.circleSc
        (fun a => (batchPointM inp (u, a)).val)).val inp.alpha0).val.toG - (inp.Vword u).toG =
      left D Record.excluded T w u := by
    rw [horner3M_toG, hI.alpha0, hI.V]
    unfold left U channels
    congr 1
    simp only [mix]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← hG.inv0_eq u _ j, hbw]
  have hv : (fun a : Lane => (inp.Vword (u.1, a)).toG) = fun a : Lane => T.V (u.1, a) :=
    funext fun a => hI.V (u.1, a)
  have hright :
      (horner3M (lineInvG10M (fibreGeomM tableA tableB u).val.lineInvL0
        (fibreGeomM tableA tableB u).val.lineInvL3
        (fibreGeomM tableA tableB u).val.inv4
        (fibreGeomM tableA tableB u).val.inv4Z
        (fun a => inp.Vword (u.1, a))).val inp.alpha1).val.toG -
      (evalFinal64M inp.finalCoeff (fibreGeomM tableA tableB u).val.finalFacts).val.toG =
      right D Record.excluded T w u := by
    rw [horner3M_toG, hI.alpha1]
    unfold right rightValue Vchan channels
    congr 1
    · simp only [mix]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [← hG.inv1_eq u _ j, hv]
    · have hf : (fun t : Tail => (inp.finalCoeff t).toG) = T.final := funext hI.final
      rw [← hG.lastPoly_eq u inp.finalCoeff, hf]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← hleft, h1, sub_self], by rw [← hright, h2, sub_self]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨sub_eq_zero.mp (hleft.trans h1), sub_eq_zero.mp (hright.trans h2)⟩

theorem filterFibresM_eq_filter {D : Geometry M F G} {tableA tableB}
    (hG : RealizesGeometry D tableA tableB) {T : Messages M F G}
    {w : Coins D Record.excluded} {inp : ConcreteInput}
    (hI : MatchesInput D T w inp) (scan : Scan) :
    (filterFibresM tableA tableB inp scan).val =
      (scan.order.filter fun u => decide (u ∈ support D Record.excluded T w)).take 256 := by
  rw [filterFibresM, filterTakeM_val]
  have hfun : (fun u => (testFibreM tableA tableB inp u).val) =
      fun u => decide (u ∈ support D Record.excluded T w) := by
    funext u
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact testFibreM_iff_mem_support hG hI u
  rw [hfun]

/-- Exact correspondence between `assembleM` over `M` lifted to `G` and
`V2.Dense.system` on any `Agreement` data `d`. -/
theorem assembleM_lift_eq_system {D : Geometry M F G} {tableA tableB}
    (hG : RealizesGeometry D tableA tableB) {T : Messages M F G}
    {w : Coins D Record.excluded} {inp : ConcreteInput}
    (hI : MatchesInput D T w inp) {perm : IOP.Row ≃ IOP.Row} {R : Relation M F}
    {d : V2.Dense.Data M G} (hA : V2.Dense.Agreement D Record.excluded T w perm R d)
    (idx : Mid → Line₁) :
    liftAug (D.e.comp D.b)
      (assembleM (fun u => (fibreGeomM tableA tableB u).val.lineNode)
        (fun u => (fibreGeomM tableA tableB u).val.circleSc)
        inp.baseWord idx).val =
    V2.Dense.system d idx := by
  funext r j
  simp only [liftAug, assembleM, gridM_val, bind_val, readAt, assembleRowM, mk_pure_val, tabM_val,
    V2.Dense.system, RingHom.comp_apply, hG.b_eq, hG.e_eq]
  cases j with
  | inl c =>
    simp only [Sum.elim_inl]
    rw [hA.left, hG.linePoly_eq]
  | inr ch =>
    simp only [Sum.elim_inr, hA.right, observation, hG.b_eq, hG.e_eq]
    rw [← hG.inv0_base (idx r) (fun a => inp.baseWord (idx r, a) ch.1) ch.2]
    exact congrArg (fun f => D.inv₀ (idx r) f ch.2) (funext fun a => by rw [hI.base])

#print axioms fibreGeomM_cost
#print axioms batchPointM_cost_le
#print axioms circleInvG10M_cost
#print axioms lineInvG10M_cost
#print axioms horner3M_cost
#print axioms evalFinal64M_cost
#print axioms testFibreM_cost_le
#print axioms testFibreCost_fieldOps
#print axioms filterFibresM_cost_le
#print axioms testFibreM_iff_mem_support
#print axioms filterFibresM_eq_filter
#print axioms assembleM_lift_eq_system
end V2.Cost
