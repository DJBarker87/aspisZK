import Cost.Fibre
import Geom.Codes

/-!
# Reconciled metered fibre geometry and `RealizesGeometry2` on `V2.Sound.Geom.v2Geometry`

Fixes Finding 1 of `REFEREE-XCOST.md` (`RealizesGeometry` vs `Codes` incompatibility at
`V2.Sound.Geom.v2Geometry`) and Finding 5's docstring inaccuracies (`10` circle doublings,
exact per-fibre arithmetic counts):

1. `mPow512`: computes `a^512` over `M = ZMod (2^31 - 1)` in 9 squarings (`9` `mMul`).
2. `fibreGeomM2`: computes the `3` circle points from `tableA`/`tableB`, `10` circle
   doublings (`lu, l0, l3, z, f0..f5`), the two stereographic inverse scaling factors
   `invD01 = 32768 * (1 + x_u)^512 = ((1 + t_{u,0}^2)^512)⁻¹` and
   `invD23 = 32768 * (1 - x_u)^512 = ((1 + t_{u,2}^2)^512)⁻¹` (using `2^512 ≡ 65536` and
   `65536⁻¹ ≡ 32768 mod (2^31 - 1)`), `6` base-field inversions, and `4` scale products.
3. `circleInv4M2` and `circleInvG10M2`: apply `invD01` to lanes `0, 1` and `invD23` to
   lanes `2, 3` before the four-point butterfly, matching `V2.Sound.Geom.v2Geometry.inv₀`.
4. `v2Geometry_realizes`: proves `RealizesGeometry2 V2.Sound.Geom.v2Geometry v2TableA v2TableB`
   directly on the exact `V2.Sound.Geom.v2Geometry` that satisfies `V2.Sound.Geom.v2Codes`.
-/

namespace V2.Cost2

open Polynomial Finset
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom V2.Cost V2.Cost.CostM
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-! ### Metered `a^512` in `M` (`9` squarings) and reconciled `FibreGeom2` -/

/-- Metered 512th power in `M` via 9 repeated squarings (`9` base-field multiplications). -/
def mPow512 (a : M) : CostM M := do
  let a1 ← mMul a a
  let a2 ← mMul a1 a1
  let a3 ← mMul a2 a2
  let a4 ← mMul a3 a3
  let a5 ← mMul a4 a4
  let a6 ← mMul a5 a5
  let a7 ← mMul a6 a6
  let a8 ← mMul a7 a7
  mMul a8 a8

theorem mPow512_cost (a : M) : (mPow512 a).cost = OpCost.ofMul 9 := by
  simp only [mPow512, bind_cost, mMul]; rfl

theorem mPow512_val (a : M) : (mPow512 a).val = a ^ 512 := by
  simp only [mPow512, bind_val, mMul]
  have h1 : a * a = a ^ 2 := (sq a).symm
  have h2 : (a ^ 2) * (a ^ 2) = a ^ 4 := by rw [← pow_add]
  have h3 : (a ^ 4) * (a ^ 4) = a ^ 8 := by rw [← pow_add]
  have h4 : (a ^ 8) * (a ^ 8) = a ^ 16 := by rw [← pow_add]
  have h5 : (a ^ 16) * (a ^ 16) = a ^ 32 := by rw [← pow_add]
  have h6 : (a ^ 32) * (a ^ 32) = a ^ 64 := by rw [← pow_add]
  have h7 : (a ^ 64) * (a ^ 64) = a ^ 128 := by rw [← pow_add]
  have h8 : (a ^ 128) * (a ^ 128) = a ^ 256 := by rw [← pow_add]
  have h9 : (a ^ 256) * (a ^ 256) = a ^ 512 := by rw [← pow_add]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Base-field constant `(2^512)⁻¹ = 32768` in `M = ZMod (2^31 - 1)`. -/
def invTwoPow512M : M := (32768 : M)

theorem two_pow_512_eq : (2 : M) ^ 512 = (65536 : M) := by
  have h := mPow512_val (2 : M)
  rw [← h]
  decide

theorem invTwoPow512M_mul : invTwoPow512M * (2 : M) ^ 512 = 1 := by
  rw [two_pow_512_eq, invTwoPow512M]
  decide

/-- Reconciled geometric quantities for fibre `u = (v, lane)` over `M`:
includes `invD01 = ((1 + t_{u,0}^2)^512)⁻¹` and `invD23 = ((1 + t_{u,2}^2)^512)⁻¹`
so `circleInv4M2` and `circleInvG10M2` match `V2.Sound.Geom.v2Geometry.inv₀`. -/
structure FibreGeom2 where
  lineNode   : M
  circleSc   : Lane → M
  invD01     : M
  invD23     : M
  lineInvL0  : M
  lineInvL3  : M
  inv4       : M
  inv4Z      : M
  finalFacts : Fin 6 → M

/-- Compute all base-field geometry for fibre `u = (v, lane)` in `CostM`:
- `3` circle points from `tableA`/`tableB` (`6` adds, `12` muls, `6` reads),
- `10` circle doublings `lu, l0, l3, z, f0..f5` (`20` adds, `10` muls),
- `2` stereographic inverse scales `invD01`, `invD23` (`2` adds, `20` muls),
- `6` base-field inversions (`4, x, y, l0, l3, z`),
- `4` base-field scale multiplications (`s1, s2, s3, inv4Z`).
Exact cost: `⟨28, 46, 6, 0, 6, 0⟩` (`80` `M`-ops + `6` reads = `86` ops). -/
def fibreGeomM2 (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM) (u : Line₁) :
    CostM FibreGeom2 := do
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
  -- Stereographic denominator inverses: ((2 / (1 ± pu.1))^512)⁻¹ = 32768 * (1 ± pu.1)^512
  let p1 ← mAdd 1 pu.1
  let p1_512 ← mPow512 p1
  let invD01 ← mMul invTwoPow512M p1_512
  let m1 ← mSub 1 pu.1
  let m1_512 ← mPow512 m1
  let invD23 ← mMul invTwoPow512M m1_512
  -- Butterfly inverse scales in M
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
    invD01 := invD01
    invD23 := invD23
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

def fibreGeomCost2 : OpCost := ⟨28, 46, 6, 0, 6, 0⟩

theorem fibreGeomM2_cost (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM) (u : Line₁) :
    (fibreGeomM2 tableA tableB u).cost = fibreGeomCost2 := by
  simp only [fibreGeomM2, bind_cost, mk_pure_cost, pointAtM_cost, mDouble_cost, mAdd, mSub,
    mPow512_cost, mMul, mInv]
  rfl

/-! ### Reconciled 4-point circle inverse transforms over `M` and `G10` -/

/-- Metered 4-point circle inverse transform over `M` with `(1 + t^2)^512` stereographic
rescaling (`invD01` on lanes `0, 1`; `invD23` on lanes `2, 3`), matching `v2Geometry.inv₀`:
`8` adds + `8` muls + `8` reads. -/
def circleInv4M2 (invD01 invD23 : M) (scales : Lane → M) (vals : Lane → M) : CostM (Lane → M) := do
  let raw0 ← readAt vals 0
  let raw1 ← readAt vals 1
  let raw2 ← readAt vals 2
  let raw3 ← readAt vals 3
  let a0 ← mMul invD01 raw0
  let a1 ← mMul invD01 raw1
  let a2 ← mMul invD23 raw2
  let a3 ← mMul invD23 raw3
  let uP ← mAdd a0 a1
  let uM ← mSub a0 a1
  let vP ← mAdd a3 a2
  let vM ← mSub a3 a2
  let c0 ← mAdd uP vP
  let c1 ← mAdd uM vM
  let c2 ← mSub uP vP
  let c3 ← mSub uM vM
  let s0 ← readAt scales 0; let r0 ← mMul c0 s0
  let s1 ← readAt scales 1; let r1 ← mMul c1 s1
  let s2 ← readAt scales 2; let r2 ← mMul c2 s2
  let s3 ← readAt scales 3; let r3 ← mMul c3 s3
  CostM.pure fun k : Lane =>
    match k.val with
    | 0 => r0
    | 1 => r1
    | 2 => r2
    | _ => r3

def circleInv4Cost2 : OpCost := ⟨8, 8, 0, 0, 8, 0⟩

theorem circleInv4M2_cost (invD01 invD23 : M) (scales vals : Lane → M) :
    (circleInv4M2 invD01 invD23 scales vals).cost = circleInv4Cost2 := by
  simp only [circleInv4M2, bind_cost, mk_pure_cost, readAt, mMul, mAdd, mSub]
  rfl

/-- Metered 4-point circle inverse transform over `G10` with `(1 + t^2)^512` stereographic
rescaling (`invD01` on lanes `0, 1`; `invD23` on lanes `2, 3`), matching `v2Geometry.inv₀`:
`80` adds + `80` muls + `8` reads. -/
def circleInvG10M2 (invD01 invD23 : M) (sc : Lane → M) (vals : Lane → G10) : CostM (Lane → G10) := do
  let raw0 ← readAt vals 0; let raw1 ← readAt vals 1
  let raw2 ← readAt vals 2; let raw3 ← readAt vals 3
  let a0 ← G10.mulMM invD01 raw0; let a1 ← G10.mulMM invD01 raw1
  let a2 ← G10.mulMM invD23 raw2; let a3 ← G10.mulMM invD23 raw3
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

def circleInvG10Cost2 : OpCost := ⟨80, 80, 0, 0, 8, 0⟩

theorem circleInvG10M2_cost (invD01 invD23 : M) (sc : Lane → M) (vals : Lane → G10) :
    (circleInvG10M2 invD01 invD23 sc vals).cost = circleInvG10Cost2 := by
  simp only [circleInvG10M2, bind_cost, mk_pure_cost, readAt, G10.mulMM_cost, G10.addM_cost,
    G10.subM_cost]
  rfl

/-! ### Reconciled metered fibre support test and `N = 2^21` scan -/

def testFibreM2 (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (inp : ConcreteInput) (u : Line₁) : CostM Bool := do
  let geom ← fibreGeomM2 tableA tableB u
  let bw ← tabM fun a : Lane => batchPointM inp (u, a)
  let uChan ← circleInvG10M2 geom.invD01 geom.invD23 geom.circleSc bw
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

/-- Closed-form per-fibre cost bound with stereographic scaling metered:
- `fieldAdd = 28 + 4*434 + 80 + 348 + 10 + 80 + 348 + 630 + 10 = 3,270`
- `fieldMul = 46 + 4*434 + 80 + 348 + 60 + 348 + 630 = 3,248`
- `fieldInv = 6`
- `fieldOps = 6,524` base-field `M`-ops
- `cmp      = 20`
- `memRead  = 6 + 4*59 + 8 + 4 + 1 + 4 + 4 + 133 = 396`. -/
def testFibreCost2 : OpCost := ⟨3270, 3248, 6, 20, 396, 0⟩

theorem testFibreCost2_fieldOps : testFibreCost2.fieldOps = 6524 := rfl

theorem testFibreM2_cost_le (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (inp : ConcreteInput) (u : Line₁) :
    (testFibreM2 tableA tableB inp u).cost ≤ testFibreCost2 := by
  simp only [testFibreM2, bind_cost, mk_pure_cost, OpCost.add_zero, fibreGeomM2_cost, tabM_cost,
    circleInvG10M2_cost, horner3M_cost, readAt, G10.subM_cost, G10.isZeroM, G10.eqM_cost,
    lineInvG10M_cost, evalFinal64M_cost]
  have hbw : sumFin (fun a : Lane => (batchPointM inp (u, a)).cost) ≤ 4 • batchPointCost :=
    sumFin_le_const fun a => batchPointM_cost_le inp (u, a)
  let tailC : OpCost :=
    circleInvG10Cost2 + (horner3Cost + (OpCost.ofRead 1 + (⟨10, 0, 0, 0, 0, 0⟩ +
      (⟨0, 0, 0, 10, 0, 0⟩ + (lineInvG10Cost + (horner3Cost + (evalFinal64Cost +
        (⟨10, 0, 0, 0, 0, 0⟩ + ⟨0, 0, 0, 10, 0, 0⟩))))))))
  have htot := OpCost.add_le_add (OpCost.le_refl fibreGeomCost2)
    (OpCost.add_le_add hbw (OpCost.le_refl tailC))
  refine OpCost.le_trans htot ?_
  have heq : fibreGeomCost2 + (4 • batchPointCost + tailC) = testFibreCost2 := rfl
  rw [heq]
  exact OpCost.le_refl _

def filterFibresM2 (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (inp : ConcreteInput) (scan : Scan) : CostM (List Line₁) :=
  filterTakeM (testFibreM2 tableA tableB inp) 256 scan.order

def filterFibresCost2 : OpCost :=
  N • (OpCost.ofCmp 1 + testFibreCost2) + OpCost.ofCmp 1

theorem filterFibresM2_cost_le (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (inp : ConcreteInput) (scan : Scan) :
    (filterFibresM2 tableA tableB inp scan).cost ≤ filterFibresCost2 := by
  have h := filterTakeM_cost_le (testFibreM2 tableA tableB inp) 256 scan.order
    (c := testFibreCost2) (testFibreM2_cost_le tableA tableB inp)
  rw [(Sound.IOP.Cost.scan_limit scan).1] at h
  exact h

theorem filterFibresCost2_exact :
    filterFibresCost2 = ⟨6857687040, 6811549696, 12582912, 44040193, 830472192, 0⟩ ∧
    filterFibresCost2.fieldOps = 13681819648 ∧
    filterFibresCost2.total = 14556332033 :=
  ⟨rfl, rfl, rfl⟩

/-! ### Reconciled `RealizesGeometry2` specification and support-scan equivalence -/

/-- Reconciled geometry realization predicate compatible with `V2.Sound.Geom.v2Codes`. -/
structure RealizesGeometry2 (D : Geometry M F G)
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM) : Prop where
  b_eq : D.b = algebraMap M F
  e_eq : D.e = algebraMap F G
  lineNode_eq : ∀ u : Line₁,
    D.nodes.y u = algebraMap F G (algebraMap M F (fibreGeomM2 tableA tableB u).val.lineNode)
  linePoly_eq : ∀ (u : Line₁) (j : Mid),
    (D.line.poly (Pi.single j 1)).eval (D.nodes.y u) =
      algebraMap F G (algebraMap M F
        ((expand256M (doublingFactors8M (fibreGeomM2 tableA tableB u).val.lineNode).val).val j))
  inv0_eq : ∀ (u : Line₁) (vals : Lane → G10) (k : Lane),
    let g := (fibreGeomM2 tableA tableB u).val
    D.inv₀ u (fun a => (vals a).toG) k =
      ((circleInvG10M2 g.invD01 g.invD23 g.circleSc vals).val k).toG
  inv0_base : ∀ (u : Line₁) (vals : Lane → M) (k : Lane),
    let g := (fibreGeomM2 tableA tableB u).val
    D.inv₀ u (fun a => algebraMap F G (algebraMap M F (vals a))) k =
      algebraMap F G (algebraMap M F
        ((circleInv4M2 g.invD01 g.invD23 g.circleSc vals).val k))
  inv1_eq : ∀ (u : Line₁) (vals : Lane → G10) (k : Lane),
    let g := (fibreGeomM2 tableA tableB u).val
    D.inv₁ u.1 (fun a => (vals a).toG) k =
      ((lineInvG10M g.lineInvL0 g.lineInvL3 g.inv4 g.inv4Z vals).val k).toG
  lastPoly_eq : ∀ (u : Line₁) (coeffs : Tail → G10),
    (D.last.poly (fun t => (coeffs t).toG)).eval (D.nodes.z u.1) =
      ((evalFinal64M coeffs (fibreGeomM2 tableA tableB u).val.finalFacts).val).toG

private theorem foldListM_G10_addM_ofFn' {n : ℕ} (acc : G10) (f : Fin n → G10) :
    (foldListM G10.addM acc (List.ofFn f)).val.toG = acc.toG + ∑ i : Fin n, (f i).toG := by
  induction n generalizing acc with
  | zero => simp [foldListM]
  | succ n ih =>
    rw [List.ofFn_succ, foldListM, bind_val, ih, G10.toG_addM, Fin.sum_univ_succ, add_assoc]

private theorem batchPointM_toG2 {D : Geometry M F G} {tableA tableB}
    (hG : RealizesGeometry2 D tableA tableB) {T : Messages M F G}
    {w : Coins D Record.excluded} {inp : ConcreteInput}
    (hI : MatchesInput D T w inp) (c : Circle) :
    (batchPointM inp c).val.toG = Bword D Record.excluded T w c := by
  have hbase : (batchBaseM inp c).val.toG =
      toG (inp.baseWord c 0) +
        ∑ j : Fin 26, (inp.gCoeff ⟨j.val, by omega⟩).toG *
          toG (inp.baseWord c ⟨j.val + 1, by omega⟩) := by
    have hval : (batchBaseM inp c).val =
        (foldListM G10.addM (G10.ofM (inp.baseWord c 0))
          (List.ofFn fun j : Fin 26 =>
            (G10.mulMM (inp.baseWord c ⟨j.val + 1, by omega⟩)
              (inp.gCoeff ⟨j.val, by omega⟩)).val)).val := by
      rw [batchBaseM, bind_val, bind_val]; dsimp only [readAt]; rw [tabM_val]; congr 1
    rw [hval, foldListM_G10_addM_ofFn', G10.toG_ofM]
    apply congrArg (toG (inp.baseWord c 0) + ·)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [G10.toG_mulMM, mul_comm]; rfl
  have hf5 : ∀ (acc : G10) (f : F5) (g : G10),
      (batchF5TermM acc f g).val.toG = acc.toG + algebraMap F G f.toF * g.toG := fun acc f g => by
    simp only [batchF5TermM, bind_val, G10.toG_addM, G10.toG_mulF5M]
  unfold batchPointM
  simp only [bind_val, readAt, hf5, hbase, hI.base, hI.helper, hI.mask, hI.gCoeff]
  unfold Bword batch word
  simp only [hG.b_eq, hG.e_eq, smul_eq_mul, Fin.val_zero, show (0 : ℕ) < 27 by decide, ↓reduceDIte]
  let term : Fin 29 → G := fun j =>
    (w .affineBatch : Coeff G) j *
      (algebraMap F G) (if h : j.succ.val < 27 then (algebraMap M F) (T.base c ⟨j.succ.val, h⟩)
        else if k : j.succ.val < 29 then T.helpers c ⟨j.succ.val - 27, by omega⟩
        else T.mask c)
  change _ = toG (T.base c 0) + ∑ j : Fin 29, term j
  conv_rhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h26 : (∑ j : Fin 26, term ⟨j.val, by omega⟩) =
      ∑ j : Fin 26, (w .affineBatch : Coeff G) ⟨j.val, by omega⟩ *
        toG (T.base c ⟨j.val + 1, by omega⟩) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [term]
    have hj : j.val + 1 < 27 := by omega
    simp only [Fin.val_succ, hj, ↓reduceDIte]; rfl
  have ht26 : term ⟨26, by decide⟩ =
      (w .affineBatch : Coeff G) ⟨26, by decide⟩ * algebraMap F G (T.helpers c 0) := by
    dsimp only [term]; simp only [Fin.val_succ, show ¬(26 + 1 < 27) by decide,
      show 26 + 1 < 29 by decide, ↓reduceDIte]; rfl
  have ht27 : term ⟨27, by decide⟩ =
      (w .affineBatch : Coeff G) ⟨27, by decide⟩ * algebraMap F G (T.helpers c 1) := by
    dsimp only [term]; simp only [Fin.val_succ, show ¬(27 + 1 < 27) by decide,
      show 27 + 1 < 29 by decide, ↓reduceDIte]; rfl
  have ht28 : term ⟨28, by decide⟩ =
      (w .affineBatch : Coeff G) ⟨28, by decide⟩ * algebraMap F G (T.mask c) := by
    dsimp only [term]; simp only [Fin.val_succ, show ¬(28 + 1 < 27) by decide,
      show ¬(28 + 1 < 29) by decide, ↓reduceDIte]
  have hcast : (∑ x : Fin 26, term x.castSucc.castSucc.castSucc) = ∑ j : Fin 26, term ⟨j.val, by omega⟩ := rfl
  have h26e : (Fin.last 26).castSucc.castSucc = (⟨26, by decide⟩ : Fin 29) := rfl
  have h27e : (Fin.last 27).castSucc = (⟨27, by decide⟩ : Fin 29) := rfl
  have h28e : Fin.last 28 = (⟨28, by decide⟩ : Fin 29) := rfl
  rw [hcast, h26, h26e, h27e, h28e, ht26, ht27, ht28]
  ring

private theorem horner3M_toG2 (c : Lane → G10) (α : G10) :
    (horner3M c α).val.toG = mix (fun j _ => (c j).toG) α.toG () := by
  unfold mix
  rw [Fin.sum_univ_four]
  have h3 : (3 : Lane).val = 3 := rfl
  simp only [horner3M, bind_val, readAt, G10.toG_addM, G10.toG_mulM,
    Fin.val_zero, Fin.val_one, Fin.val_two, h3, pow_zero, pow_one, one_mul]
  ring

attribute [local irreducible] Sound.IOP.support

theorem testFibreM2_iff_mem_support {D : Geometry M F G} {tableA tableB}
    (hG : RealizesGeometry2 D tableA tableB) {T : Messages M F G}
    {w : Coins D Record.excluded} {inp : ConcreteInput}
    (hI : MatchesInput D T w inp) (u : Line₁) :
    (testFibreM2 tableA tableB inp u).val = true ↔ u ∈ support D Record.excluded T w := by
  rw [in_support]
  unfold testFibreM2
  simp only [bind_val, mk_pure_val, tabM_val, readAt, Bool.and_eq_true, G10.isZeroM_iff_toG,
    G10.toG_subM, sub_eq_zero]
  have hbw : (fun a : Lane => ((batchPointM inp (u, a)).val).toG) =
      fun a : Lane => Bword D Record.excluded T w (u, a) :=
    funext fun a => batchPointM_toG2 hG hI (u, a)
  have hleft :
      (horner3M (circleInvG10M2 (fibreGeomM2 tableA tableB u).val.invD01
        (fibreGeomM2 tableA tableB u).val.invD23
        (fibreGeomM2 tableA tableB u).val.circleSc
        (fun a => (batchPointM inp (u, a)).val)).val inp.alpha0).val.toG - (inp.Vword u).toG =
      left D Record.excluded T w u := by
    rw [horner3M_toG2, hI.alpha0, hI.V]
    unfold left U channels
    congr 1
    simp only [mix]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← hG.inv0_eq u _ j, hbw]
  have hv : (fun a : Lane => (inp.Vword (u.1, a)).toG) = fun a : Lane => T.V (u.1, a) :=
    funext fun a => hI.V (u.1, a)
  have hright :
      (horner3M (lineInvG10M (fibreGeomM2 tableA tableB u).val.lineInvL0
        (fibreGeomM2 tableA tableB u).val.lineInvL3
        (fibreGeomM2 tableA tableB u).val.inv4
        (fibreGeomM2 tableA tableB u).val.inv4Z
        (fun a => inp.Vword (u.1, a))).val inp.alpha1).val.toG -
      (evalFinal64M inp.finalCoeff (fibreGeomM2 tableA tableB u).val.finalFacts).val.toG =
      right D Record.excluded T w u := by
    rw [horner3M_toG2, hI.alpha1]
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

theorem filterFibresM2_eq_filter {D : Geometry M F G} {tableA tableB}
    (hG : RealizesGeometry2 D tableA tableB) {T : Messages M F G}
    {w : Coins D Record.excluded} {inp : ConcreteInput}
    (hI : MatchesInput D T w inp) (scan : Scan) :
    (filterFibresM2 tableA tableB inp scan).val =
      (scan.order.filter fun u => decide (u ∈ support D Record.excluded T w)).take 256 := by
  rw [filterFibresM2, filterTakeM_val]
  have hfun : (fun u => (testFibreM2 tableA tableB inp u).val) =
      fun u => decide (u ∈ support D Record.excluded T w) := by
    funext u
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact testFibreM2_iff_mem_support hG hI u
  rw [hfun]

/-! ### Real V2 factor tables and proof of `RealizesGeometry2 V2.Sound.Geom.v2Geometry` -/

/-- Computable bit-reversal matching `V2.ZK.Honest.Trial.Domain.rev`. -/
def bitrev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, u => u % 2 * 2 ^ n + bitrev n (u / 2)

theorem bitrev_eq_rev (n u : ℕ) : bitrev n u = V2.ZK.Honest.Trial.Domain.rev n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp [bitrev, V2.ZK.Honest.Trial.Domain.rev, ih]

/-- Computable circle multiplication matching `V2.ZK.Honest.Trial.Domain.mul`. -/
def ptMul (a b : PointM) : PointM := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Computable square-and-multiply power on the circle `C(M)`. -/
def ptPow (a : PointM) : ℕ → PointM
  | 0 => (1, 0)
  | n + 1 =>
    let half := ptPow a ((n + 1) / 2)
    let sq := ptMul half half
    if (n + 1) % 2 = 0 then sq else ptMul sq a
termination_by n => n

theorem ptPow_eq_domain_power (n : ℕ) :
    ptPow V2.ZK.Honest.Trial.Domain.g n = V2.ZK.Honest.Trial.Domain.power n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [ptPow, power_zero]
    | succ m =>
      rw [ptPow]
      have hlt : (m + 1) / 2 < m + 1 := by omega
      rw [ih ((m + 1) / 2) hlt]
      have hmul : ∀ p q, ptMul p q = V2.ZK.Honest.Trial.Domain.mul p q := fun _ _ => rfl
      rw [hmul]
      have hsq : V2.ZK.Honest.Trial.Domain.mul
          (V2.ZK.Honest.Trial.Domain.power ((m + 1) / 2))
          (V2.ZK.Honest.Trial.Domain.power ((m + 1) / 2)) =
          V2.ZK.Honest.Trial.Domain.power (2 * ((m + 1) / 2)) := by
        rw [← V2.ZK.Honest.Trial.Domain.powerAdd, two_mul]
      rw [hsq]
      split_ifs with he
      · congr 1; omega
      · rw [hmul, ← power_one, ← V2.ZK.Honest.Trial.Domain.powerAdd]
        congr 1; omega

/-- Real V2 `2048`-entry low factor table (`TABLE_A` in `fast_domain.rs` and `P9/Node.lean`). -/
def v2TableA : Fin 2048 → PointM :=
  fun k => ptPow V2.ZK.Honest.Trial.Domain.g (128 + 512 * (bitrev 11 k.val * 1024))

/-- Real V2 `1024`-entry high factor table (`TABLE_B` in `fast_domain.rs` and `P9/Node.lean`). -/
def v2TableB : Fin 1024 → PointM :=
  fun k => ptPow V2.ZK.Honest.Trial.Domain.g (512 * bitrev 10 k.val)

private theorem v2TableA_apply (k : Fin 2048) :
    v2TableA k = V2.ZK.Honest.Trial.Domain.power (128 + 512 * (V2.ZK.Honest.Trial.Domain.rev 11 k.val * 1024)) := by
  unfold v2TableA
  rw [ptPow_eq_domain_power, bitrev_eq_rev]

private theorem v2TableB_apply (k : Fin 1024) :
    v2TableB k = V2.ZK.Honest.Trial.Domain.power (512 * V2.ZK.Honest.Trial.Domain.rev 10 k.val) := by
  unfold v2TableB
  rw [ptPow_eq_domain_power, bitrev_eq_rev]

private theorem yNode_eq (u : Line₁) : yNode u = 2 * (fibrePt u).1 ^ 2 - 1 := rfl
private theorem lineX_eq (v : Line₂) : lineX v = 2 * (fibrePt (v, 0)).1 ^ 2 - 1 := rfl
private theorem lineY_eq (v : Line₂) : lineY v = 2 * (fibrePt (v, 3)).1 ^ 2 - 1 := rfl
private theorem lineZ_eq (v : Line₂) : lineZ v = 2 * (lineX v) ^ 2 - 1 := rfl
private theorem zNode_eq (v : Line₂) : zNode v = 2 * (lineZ v) ^ 2 - 1 := rfl

private theorem Dpoly_zero_eval {R : Type} [Field R] (x : R) :
    (Dpoly R 0).eval x = x := by
  change (Polynomial.X : R[X]).eval x = x; simp

private theorem NpolyK_eval {R : Type} [Field R] (K m : ℕ) (x : R) :
    (NpolyK R K m).eval x =
      ∏ b ∈ range K, if m.testBit b then (Dpoly R b).eval x else 1 := by
  change (∏ b ∈ range K, if m.testBit b then Dpoly R b else 1).eval x = _
  rw [eval_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  split_ifs <;> simp

attribute [local irreducible] V2.ZK.Honest.Trial.Domain.power V2.ZK.Honest.Trial.Domain.rev
  V2.Sound.Geom.Dpoly V2.Sound.Geom.NpolyK V2.Sound.Geom.fibrePt V2.Sound.Geom.yNode
  V2.Sound.Geom.lineX V2.Sound.Geom.lineY V2.Sound.Geom.lineZ V2.Sound.Geom.zNode

private theorem fst_of_eq {p : M × M} {a b : M} (h : p = (a, b)) : p.1 = a := by
  cases h; rfl

theorem storedPt_fst_eq (u : Line₁) (s : Lane) :
    (storedPt (u, s)).1 = if s.val < 2 then (fibrePt u).1 else -(fibrePt u).1 := by
  fin_cases s
  · simp only [Fin.zero_eta, show (0 : ℕ) < 2 by decide, ↓reduceIte]
    exact fst_of_eq (by simp only [storedPt, Fin.val_zero, ↓reduceIte]; rfl)
  · simp only [Fin.mk_one, show (1 : ℕ) < 2 by decide, ↓reduceIte]
    exact fst_of_eq (by simp only [storedPt, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; rfl)
  · simp only [show ¬((2 : ℕ) < 2) by decide, ↓reduceIte]
    exact fst_of_eq (by
      simp only [storedPt, show (⟨2, by decide⟩ : Lane).val = 2 from rfl,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; rfl)
  · simp only [show ¬((3 : ℕ) < 2) by decide, ↓reduceIte]
    exact fst_of_eq (by
      simp only [storedPt, show (⟨3, by decide⟩ : Lane).val = 3 from rfl,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; rfl)

theorem pointAtM_v2_eq_fibrePt (u : Line₁) :
    (pointAtM v2TableA v2TableB (4 * u.1.val + u.2.val)).val = fibrePt u := by
  have hidx : 4 * u.1.val + u.2.val = (Exchange.line u).val := (fibreIdx_eq u.1 u.2).symm
  have hlt : (Exchange.line u).val < 2 ^ 21 := (Exchange.line u).isLt
  have hdiv : (Exchange.line u).val / 2048 % 1024 = (Exchange.line u).val / 2048 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hidx, fibrePt_eq_factored]
  simp only [pointAtM, mulPtM, readAt, bind_val, mk_pure_val, mMul, mSub, mAdd]
  rw [v2TableA_apply, v2TableB_apply]
  dsimp only
  rw [hdiv]
  rfl

private theorem mAdd_val_eq (a b : M) : (mAdd a b).val = a + b := rfl
private theorem mSub_val_eq (a b : M) : (mSub a b).val = a - b := rfl
private theorem mMul_val_eq (a b : M) : (mMul a b).val = a * b := rfl
private theorem mInv_val_eq (a : M) : (mInv a).val = a⁻¹ := rfl

private theorem fibreGeomM2_val_of (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (u : Line₁) (pu p0 p3 : PointM)
    (hpu : (pointAtM tableA tableB (4 * u.1.val + u.2.val)).val = pu)
    (hp0 : (pointAtM tableA tableB (4 * u.1.val)).val = p0)
    (hp3 : (pointAtM tableA tableB (4 * u.1.val + 3)).val = p3)
    (lu l0 l3 z f0 f1 f2 f3 f4 f5 : M)
    (hlu : (mDouble pu.1).val = lu)
    (hl0 : (mDouble p0.1).val = l0)
    (hl3 : (mDouble p3.1).val = l3)
    (hz  : (mDouble l0).val = z)
    (hf0 : (mDouble z).val = f0)
    (hf1 : (mDouble f0).val = f1)
    (hf2 : (mDouble f1).val = f2)
    (hf3 : (mDouble f2).val = f3)
    (hf4 : (mDouble f3).val = f4)
    (hf5 : (mDouble f4).val = f5) :
    let g := (fibreGeomM2 tableA tableB u).val
    g.lineNode = lu ∧
    g.circleSc 0 = (4 : M)⁻¹ ∧
    g.circleSc 1 = (4 : M)⁻¹ * pu.2⁻¹ ∧
    g.circleSc 2 = (4 : M)⁻¹ * pu.1⁻¹ ∧
    g.circleSc 3 = (4 : M)⁻¹ * pu.1⁻¹ * pu.2⁻¹ ∧
    g.invD01 = invTwoPow512M * (1 + pu.1) ^ 512 ∧
    g.invD23 = invTwoPow512M * (1 - pu.1) ^ 512 ∧
    g.lineInvL0 = l0⁻¹ ∧
    g.lineInvL3 = l3⁻¹ ∧
    g.inv4 = (4 : M)⁻¹ ∧
    g.inv4Z = (4 : M)⁻¹ * z⁻¹ ∧
    (∀ k : Fin 6, g.finalFacts k = match k.val with
      | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | 4 => f4 | _ => f5) := by
  have hg : (fibreGeomM2 tableA tableB u).val = {
      lineNode := lu
      circleSc := fun k : Lane =>
        match k.val with
        | 0 => (4 : M)⁻¹
        | 1 => (4 : M)⁻¹ * pu.2⁻¹
        | 2 => (4 : M)⁻¹ * pu.1⁻¹
        | _ => (4 : M)⁻¹ * pu.1⁻¹ * pu.2⁻¹
      invD01 := invTwoPow512M * (1 + pu.1) ^ 512
      invD23 := invTwoPow512M * (1 - pu.1) ^ 512
      lineInvL0 := l0⁻¹
      lineInvL3 := l3⁻¹
      inv4 := (4 : M)⁻¹
      inv4Z := (4 : M)⁻¹ * z⁻¹
      finalFacts := fun k : Fin 6 =>
        match k.val with
        | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | 4 => f4 | _ => f5 } := by
    unfold fibreGeomM2
    dsimp only
    rw [bind_val, hpu, bind_val, hp0, bind_val, hp3]
    rw [bind_val, hlu, bind_val, hl0, bind_val, hl3, bind_val, hz]
    rw [bind_val, hf0, bind_val, hf1, bind_val, hf2, bind_val, hf3, bind_val, hf4, bind_val, hf5]
    rw [bind_val, mAdd_val_eq, bind_val, mPow512_val, bind_val, mMul_val_eq]
    rw [bind_val, mSub_val_eq, bind_val, mPow512_val, bind_val, mMul_val_eq]
    rw [bind_val, mInv_val_eq, bind_val, mInv_val_eq, bind_val, mInv_val_eq,
        bind_val, mInv_val_eq, bind_val, mInv_val_eq, bind_val, mInv_val_eq]
    rw [bind_val, mMul_val_eq, bind_val, mMul_val_eq, bind_val, mMul_val_eq,
        bind_val, mMul_val_eq, mk_pure_val]
  dsimp only
  rw [hg]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem fibreGeomM2_v2_core (u : Line₁) :
    let g := (fibreGeomM2 v2TableA v2TableB u).val
    g.lineNode = yNode u ∧
    g.circleSc 0 = (4 : M)⁻¹ ∧
    g.circleSc 1 = (4 : M)⁻¹ * (fibrePt u).2⁻¹ ∧
    g.circleSc 2 = (4 : M)⁻¹ * (fibrePt u).1⁻¹ ∧
    g.circleSc 3 = (4 : M)⁻¹ * (fibrePt u).1⁻¹ * (fibrePt u).2⁻¹ ∧
    g.invD01 = invTwoPow512M * (1 + (fibrePt u).1) ^ 512 ∧
    g.invD23 = invTwoPow512M * (1 - (fibrePt u).1) ^ 512 ∧
    g.lineInvL0 = (lineX u.1)⁻¹ ∧
    g.lineInvL3 = (lineY u.1)⁻¹ ∧
    g.inv4 = (4 : M)⁻¹ ∧
    g.inv4Z = (4 : M)⁻¹ * (lineZ u.1)⁻¹ ∧
    (∀ k : Fin 6, g.finalFacts k = (Dpoly M k.val).eval (zNode u.1)) := by
  have h := fibreGeomM2_val_of v2TableA v2TableB u
    (fibrePt u) (fibrePt (u.1, 0)) (fibrePt (u.1, 3))
    (pointAtM_v2_eq_fibrePt u)
    (by simpa using pointAtM_v2_eq_fibrePt (u.1, 0))
    (by simpa using pointAtM_v2_eq_fibrePt (u.1, 3))
    (yNode u) (lineX u.1) (lineY u.1) (lineZ u.1)
    ((Dpoly M 0).eval (zNode u.1)) ((Dpoly M 1).eval (zNode u.1))
    ((Dpoly M 2).eval (zNode u.1)) ((Dpoly M 3).eval (zNode u.1))
    ((Dpoly M 4).eval (zNode u.1)) ((Dpoly M 5).eval (zNode u.1))
    ((mDouble_val _).trans (yNode_eq u).symm)
    ((mDouble_val _).trans (lineX_eq u.1).symm)
    ((mDouble_val _).trans (lineY_eq u.1).symm)
    ((mDouble_val _).trans (lineZ_eq u.1).symm)
    ((mDouble_val _).trans ((zNode_eq u.1).symm.trans (Dpoly_zero_eval (zNode u.1)).symm))
    ((mDouble_val _).trans (Dpoly_eval_succ 0 _).symm)
    ((mDouble_val _).trans (Dpoly_eval_succ 1 _).symm)
    ((mDouble_val _).trans (Dpoly_eval_succ 2 _).symm)
    ((mDouble_val _).trans (Dpoly_eval_succ 3 _).symm)
    ((mDouble_val _).trans (Dpoly_eval_succ 4 _).symm)
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, fun k => ?_⟩
  rw [h.2.2.2.2.2.2.2.2.2.2.2 k]
  rcases k with ⟨kv, hkv⟩
  have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem invD_eq_inv_ds (u : Line₁) (s : Lane) :
    (if s.val < 2 then (fibreGeomM2 v2TableA v2TableB u).val.invD01
     else (fibreGeomM2 v2TableA v2TableB u).val.invD23) =
      ((1 + (tNode (u, s)) ^ 2) ^ 512)⁻¹ := by
  have hcore := fibreGeomM2_v2_core u
  have hst : 1 + (tNode (u, s)) ^ 2 = (2 : M) / (1 + (storedPt (u, s)).1) :=
    one_add_stereo_sq (storedPt_unit (u, s)) (one_add_storedPt_fst_ne_zero (u, s))
  rw [hst, storedPt_fst_eq, div_pow, inv_div]
  have h2ne : (2 : M) ^ 512 ≠ 0 := pow_ne_zero 512 two_ne_zero_M
  have hinv2 : ((2 : M) ^ 512)⁻¹ = invTwoPow512M := by
    apply mul_right_cancel₀ h2ne
    rw [inv_mul_cancel₀ h2ne, invTwoPow512M_mul]
  rw [div_eq_mul_inv, hinv2, mul_comm]
  by_cases hs : s.val < 2
  · simp only [hs, ↓reduceIte, hcore.2.2.2.2.2.1]
  · simp only [hs, ↓reduceIte, hcore.2.2.2.2.2.2.1, ← sub_eq_add_neg]

private theorem expandLevelM_val {n : ℕ} (f : M) (prev : Fin n → M) (j : Fin (n + n)) :
    (expandLevelM n f prev).val j =
      if h : j.val < n then prev ⟨j.val, h⟩ else f * prev ⟨j.val - n, by omega⟩ := by
  simp only [expandLevelM, bind_val, mk_pure_val, tabM_val, readAt, mMul]

private theorem expand_step {k n : ℕ} (hn : n = 2 ^ k) (f : M)
    (prev : Fin n → M) (fs : ℕ → M) (hf : f = fs k)
    (hprev : ∀ j : Fin n, prev j = ∏ b ∈ range k, if j.val.testBit b then fs b else 1) :
    ∀ j : Fin (n + n),
      (expandLevelM n f prev).val j =
        ∏ b ∈ range (k + 1), if j.val.testBit b then fs b else 1 := by
  intro j
  rw [expandLevelM_val, Finset.prod_range_succ, hf]
  have hj_lt : j.val < 2 ^ (k + 1) := by have := j.isLt; rw [pow_succ, mul_two]; omega
  have htop : j.val.testBit k = decide (2 ^ k ≤ j.val) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpos : 0 < 2 ^ k := pow_pos (by decide) k
    have hlt2 : j.val / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hj_lt; exact hj_lt)
    by_cases hle : 2 ^ k ≤ j.val
    · have hdiv : j.val / 2 ^ k = 1 := le_antisymm (Nat.le_of_lt_succ hlt2) (Nat.div_pos hle hpos)
      simp [hdiv, hle]
    · have hdiv : j.val / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv, hle]
  rw [htop]
  by_cases hjlt : j.val < n
  · have hnot : ¬ (2 ^ k ≤ j.val) := by omega
    simp only [hjlt, ↓reduceDIte, hnot, decide_false, Bool.false_eq_true, ↓reduceIte, mul_one]
    exact hprev ⟨j.val, hjlt⟩
  · have hle : 2 ^ k ≤ j.val := by omega
    simp only [hjlt, ↓reduceDIte, hle, decide_true, ↓reduceIte]
    rw [hprev ⟨j.val - n, by omega⟩, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun b hb => ?_
    have hbk : b < k := Finset.mem_range.mp hb
    have hmod : (j.val - n) % 2 ^ k = j.val % 2 ^ k := by
      have hsub : j.val = (j.val - n) + 2 ^ k := by omega
      conv_rhs => rw [hsub, Nat.add_mod_right]
    have hbit : (j.val - n).testBit b = j.val.testBit b := by
      have h1 := Nat.testBit_mod_two_pow (j.val - n) k b
      have h2 := Nat.testBit_mod_two_pow j.val k b
      simp only [hbk, decide_true, Bool.true_and] at h1 h2
      rw [← h1, hmod, h2]
    rw [hbit]

private theorem doublingFactors8M_val (l : M) (b : Fin 8) :
    (doublingFactors8M l).val b = (Dpoly M b.val).eval l := by
  have h0 : l = (Dpoly M 0).eval l := (Dpoly_zero_eval l).symm
  have h1 : (mDouble l).val = (Dpoly M 1).eval l := by
    rw [mDouble_val]
    conv_lhs => rw [h0]
    exact (Dpoly_eval_succ 0 l).symm
  have h2 : (mDouble ((Dpoly M 1).eval l)).val = (Dpoly M 2).eval l :=
    (mDouble_val _).trans (Dpoly_eval_succ 1 _).symm
  have h3 : (mDouble ((Dpoly M 2).eval l)).val = (Dpoly M 3).eval l :=
    (mDouble_val _).trans (Dpoly_eval_succ 2 _).symm
  have h4 : (mDouble ((Dpoly M 3).eval l)).val = (Dpoly M 4).eval l :=
    (mDouble_val _).trans (Dpoly_eval_succ 3 _).symm
  have h5 : (mDouble ((Dpoly M 4).eval l)).val = (Dpoly M 5).eval l :=
    (mDouble_val _).trans (Dpoly_eval_succ 4 _).symm
  have h6 : (mDouble ((Dpoly M 5).eval l)).val = (Dpoly M 6).eval l :=
    (mDouble_val _).trans (Dpoly_eval_succ 5 _).symm
  have h7 : (mDouble ((Dpoly M 6).eval l)).val = (Dpoly M 7).eval l :=
    (mDouble_val _).trans (Dpoly_eval_succ 6 _).symm
  have hd : (doublingFactors8M l).val b =
      match b.val with
      | 0 => l | 1 => (Dpoly M 1).eval l | 2 => (Dpoly M 2).eval l
      | 3 => (Dpoly M 3).eval l | 4 => (Dpoly M 4).eval l | 5 => (Dpoly M 5).eval l
      | 6 => (Dpoly M 6).eval l | _ => (Dpoly M 7).eval l := by
    unfold doublingFactors8M
    rw [bind_val, h1, bind_val, h2, bind_val, h3, bind_val, h4, bind_val, h5, bind_val, h6,
      bind_val, h7, mk_pure_val]
    rfl
  rw [hd]
  rcases b with ⟨bv, hbv⟩
  have hcases : bv = 0 ∨ bv = 1 ∨ bv = 2 ∨ bv = 3 ∨ bv = 4 ∨ bv = 5 ∨ bv = 6 ∨ bv = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact h0

private theorem expand256M_eq_NpolyK (l : M) (j : Mid) :
    toG ((expand256M (doublingFactors8M l).val).val j) =
      (NpolyK G 8 (4 * j.1.val + j.2.val)).eval (toG l) := by
  let fs := (doublingFactors8M l).val
  let fsn : ℕ → M := fun b => if h : b < 8 then fs ⟨b, h⟩ else 1
  have h0 : ∀ i : Fin 1, (fun _ : Fin 1 => (1 : M)) i =
      ∏ b ∈ range 0, if i.val.testBit b then fsn b else 1 := fun _ => by simp
  have h1 := expand_step (k := 0) (n := 1) rfl (fs 0) _ fsn (by simp [fsn]) h0
  have h2 := expand_step (k := 1) (n := 2) rfl (fs 1) _ fsn (by simp [fsn]) h1
  have h3 := expand_step (k := 2) (n := 4) rfl (fs 2) _ fsn (by simp [fsn]) h2
  have h4 := expand_step (k := 3) (n := 8) rfl (fs 3) _ fsn (by simp [fsn]) h3
  have h5 := expand_step (k := 4) (n := 16) rfl (fs 4) _ fsn (by simp [fsn]) h4
  have h6 := expand_step (k := 5) (n := 32) rfl (fs 5) _ fsn (by simp [fsn]) h5
  have h7 := expand_step (k := 6) (n := 64) rfl (fs 6) _ fsn (by simp [fsn]) h6
  have h8 := expand_step (k := 7) (n := 128) rfl (fs 7) _ fsn (by simp [fsn]) h7
  have heval : (expand256M fs).val j =
      ∏ b ∈ range 8, if (finProdFinEquiv j).val.testBit b then fsn b else 1 := by
    simp only [expand256M, bind_val, mk_pure_val, readAt]
    exact h8 (finProdFinEquiv j)
  have hidx : (finProdFinEquiv j).val = 4 * j.1.val + j.2.val := by
    simp only [finProdFinEquiv, Equiv.coe_fn_mk]; omega
  rw [heval, hidx, map_prod, NpolyK_eval]
  refine Finset.prod_congr rfl fun b hb => ?_
  have hlt : b < 8 := Finset.mem_range.mp hb
  split_ifs
  · simp only [fsn, hlt, ↓reduceDIte, fs, doublingFactors8M_val l ⟨b, hlt⟩, ← Dpoly_map toG b,
      Polynomial.eval_map_apply]
  · simp

private theorem foldPairLevelM_toG {n : ℕ} (t : M) (coeffs : Fin (n + n) → G10) (i : Fin n) :
    ((foldPairLevelM n t coeffs).val i).toG =
      (coeffs ⟨2 * i.val, by omega⟩).toG + toG t * (coeffs ⟨2 * i.val + 1, by omega⟩).toG := by
  simp only [foldPairLevelM, tabM_val, bind_val, readAt, G10.toG_addM, G10.toG_mulMM]
  rfl

private theorem foldPair_step {k n : ℕ} (facs : ℕ → M) (c : ℕ → G) (lvl : Fin (n + n) → G10)
    (hlvl : ∀ j : Fin (n + n), (lvl j).toG =
      ∑ r ∈ range (2 ^ k), c (2 ^ k * j.val + r) *
        ∏ b ∈ range k, if r.testBit b then toG (facs b) else 1) :
    ∀ j : Fin n,
      ((foldPairLevelM n (facs k) lvl).val j).toG =
      ∑ r ∈ range (2 ^ (k + 1)), c (2 ^ (k + 1) * j.val + r) *
        ∏ b ∈ range (k + 1), if r.testBit b then toG (facs b) else 1 := by
  intro j
  rw [foldPairLevelM_toG, hlvl, hlvl, Finset.mul_sum, pow_succ, mul_two, Finset.sum_range_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hrlt : r < 2 ^ k := Finset.mem_range.mp hr
    rw [Finset.prod_range_succ, Nat.testBit_lt_two_pow hrlt]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    congr 1; congr 1; ring
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hrlt : r < 2 ^ k := Finset.mem_range.mp hr
    rw [Finset.prod_range_succ]
    have htop : (2 ^ k + r).testBit k = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : (2 ^ k + r) / 2 ^ k = 1 := by
        rw [Nat.add_div_left _ (pow_pos (by decide) k), Nat.div_eq_of_lt hrlt]
      simp [hdiv]
    simp only [htop, ↓reduceIte]
    have hprod : (∏ b ∈ range k, if (2 ^ k + r).testBit b then toG (facs b) else 1) =
        ∏ b ∈ range k, if r.testBit b then toG (facs b) else 1 := by
      refine Finset.prod_congr rfl fun b hb => ?_
      have hbk : b < k := Finset.mem_range.mp hb
      have h1 := Nat.testBit_mod_two_pow (2 ^ k + r) k b
      have h2 := Nat.testBit_mod_two_pow r k b
      simp only [hbk, decide_true, Bool.true_and] at h1 h2
      rw [← h1, Nat.add_mod_left, h2]
    rw [hprod]
    have hidx : 2 ^ k * (2 * j.val + 1) + r = (2 ^ k + 2 ^ k) * j.val + (2 ^ k + r) := by ring
    rw [hidx]; ring

private theorem evalFinal64M_eq_lastBasis (coeffs : Tail → G10) (zn : M) (facs : Fin 6 → M)
    (hfacs : ∀ k : Fin 6, facs k = (Dpoly M k.val).eval zn) :
    ((evalFinal64M coeffs facs).val).toG =
      ((lastBasis G).poly (fun t => (coeffs t).toG)).eval (toG zn) := by
  let facn : ℕ → M := fun b => if h : b < 6 then facs ⟨b, h⟩ else 1
  let c : ℕ → G := fun idx => if h : idx < 64 then (coeffs ⟨idx, h⟩).toG else 0
  have h0 : ∀ j : Fin (32 + 32), (coeffs j).toG =
      ∑ r ∈ range (2 ^ 0), c (2 ^ 0 * j.val + r) *
        ∏ b ∈ range 0, if r.testBit b then toG (facn b) else 1 := by
    intro j; simp [c, j.isLt]
  have h1 := foldPair_step (k := 0) (n := 32) facn c coeffs h0
  have h2 := foldPair_step (k := 1) (n := 16) facn c _ h1
  have h3 := foldPair_step (k := 2) (n := 8) facn c _ h2
  have h4 := foldPair_step (k := 3) (n := 4) facn c _ h3
  have h5 := foldPair_step (k := 4) (n := 2) facn c _ h4
  have h6 := foldPair_step (k := 5) (n := 1) facn c _ h5
  have hval : ((evalFinal64M coeffs facs).val).toG =
      ∑ t : Tail, (coeffs t).toG *
        ∏ b ∈ range 6, if t.val.testBit b then toG (facn b) else 1 := by
    have hf0 : facs 0 = facn 0 := by simp [facn]
    have hf1 : facs 1 = facn 1 := by simp [facn]
    have hf2 : facs 2 = facn 2 := by simp [facn]
    have hf3 : facs 3 = facn 3 := by simp [facn]
    have hf4 : facs 4 = facn 4 := by simp [facn]
    have hf5 : facs 5 = facn 5 := by simp [facn]
    simp only [evalFinal64M, bind_val, readAt, hf0, hf1, hf2, hf3, hf4, hf5]
    rw [h6 0]
    have hsum : (∑ t : Tail, (coeffs t).toG *
          ∏ b ∈ range 6, if t.val.testBit b then toG (facn b) else 1) =
        ∑ t : Tail, c t.val *
          ∏ b ∈ range 6, if t.val.testBit b then toG (facn b) else 1 :=
      Finset.sum_congr rfl fun t _ => by simp [c, t.isLt]
    rw [hsum, Fin.sum_univ_eq_sum_range (fun r =>
      c r * ∏ b ∈ range 6, if r.testBit b then toG (facn b) else 1) 64]
    simp only [Fin.val_zero, mul_zero, zero_add]
    rfl
  rw [hval, lastBasis_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [eval_mul, eval_C]
  congr 1
  rw [NpolyK_eval]
  refine Finset.prod_congr rfl fun b hb => ?_
  have hlt : b < 6 := Finset.mem_range.mp hb
  split_ifs
  · simp only [facn, hlt, ↓reduceDIte, hfacs ⟨b, hlt⟩, ← Dpoly_map toG b, Polynomial.eval_map_apply]
  · simp

/-- **Headline Reconciliation Theorem**: the concrete Aspis V2 geometry
`V2.Sound.Geom.v2Geometry` (which already carries `V2.Sound.Geom.v2Codes : Codes v2Geometry`)
simultaneously satisfies `RealizesGeometry2 V2.Sound.Geom.v2Geometry v2TableA v2TableB`. -/
theorem v2Geometry_realizes :
    RealizesGeometry2 V2.Sound.Geom.v2Geometry v2TableA v2TableB where
  b_eq := rfl
  e_eq := rfl
  lineNode_eq u := by
    rw [(fibreGeomM2_v2_core u).1]
    rfl
  linePoly_eq u j := by
    rw [(fibreGeomM2_v2_core u).1]
    change ((lineBasis G).poly (Pi.single j (1 : G))).eval (toG (yNode u)) = _
    rw [lineBasis_apply, eval_finsetSum, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp only [eval_mul, eval_C, Pi.single_eq_same, one_mul]
      exact (expand256M_eq_NpolyK (yNode u) j).symm
    · intro m _ hm
      simp only [eval_mul, eval_C, Pi.single_eq_of_ne hm, zero_mul]
  inv0_eq u vals k := by
    have hcore := fibreGeomM2_v2_core u
    have hd0 : (fibreGeomM2 v2TableA v2TableB u).val.invD01 = ((1 + (tNode (u, 0)) ^ 2) ^ 512)⁻¹ :=
      by simpa using invD_eq_inv_ds u 0
    have hd1 : (fibreGeomM2 v2TableA v2TableB u).val.invD01 = ((1 + (tNode (u, 1)) ^ 2) ^ 512)⁻¹ :=
      by simpa using invD_eq_inv_ds u 1
    have hd2 : (fibreGeomM2 v2TableA v2TableB u).val.invD23 = ((1 + (tNode (u, 2)) ^ 2) ^ 512)⁻¹ :=
      by simpa using invD_eq_inv_ds u 2
    have hd3 : (fibreGeomM2 v2TableA v2TableB u).val.invD23 = ((1 + (tNode (u, 3)) ^ 2) ^ 512)⁻¹ :=
      by simpa using invD_eq_inv_ds u 3
    have hmapD (s : Lane) : toG ((1 + (tNode (u, s)) ^ 2) ^ 512)⁻¹ =
        ((1 + (toG (tNode (u, s))) ^ 2) ^ 512)⁻¹ := by
      simp only [map_inv₀, map_pow, map_add, map_one]
    have htoG (x : M) : algebraMap F G (algebraMap M F x) = toG x := rfl
    change inv₀Fun (toG (fibrePt u).1) (toG (fibrePt u).2)
      (fun s => (1 + (toG (tNode (u, s))) ^ 2) ^ 512) (fun a => (vals a).toG) k = _
    rcases k with ⟨kv, hkv⟩
    have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
    · simp only [inv₀Fun, circleInvG10M2, bind_val, mk_pure_val, readAt,
        G10.toG_mulMM, G10.toG_addM, G10.toG_subM, htoG,
        hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1,
        div_eq_mul_inv, mul_inv, map_mul, map_inv₀, map_ofNat, ↓reduceIte, Nat.reduceEqDiff]
      rw [show toG (fibreGeomM2 v2TableA v2TableB u).val.invD01 =
            ((1 + (toG (tNode (u, 0))) ^ 2) ^ 512)⁻¹ from hd0 ▸ hmapD 0]
      rw [show ((1 + (toG (tNode (u, 1))) ^ 2) ^ 512)⁻¹ =
            ((1 + (toG (tNode (u, 0))) ^ 2) ^ 512)⁻¹ from by
              rw [← hmapD 1, ← hd1, hd0, hmapD 0]]
      rw [show toG (fibreGeomM2 v2TableA v2TableB u).val.invD23 =
            ((1 + (toG (tNode (u, 2))) ^ 2) ^ 512)⁻¹ from hd2 ▸ hmapD 2]
      rw [show ((1 + (toG (tNode (u, 3))) ^ 2) ^ 512)⁻¹ =
            ((1 + (toG (tNode (u, 2))) ^ 2) ^ 512)⁻¹ from by
              rw [← hmapD 3, ← hd3, hd2, hmapD 2]]
      generalize ((1 + (toG (tNode (u, 0))) ^ 2) ^ 512)⁻¹ = d01
      generalize ((1 + (toG (tNode (u, 2))) ^ 2) ^ 512)⁻¹ = d23
      ring
  inv0_base u vals k := by
    have hcore := fibreGeomM2_v2_core u
    have hd0 : (fibreGeomM2 v2TableA v2TableB u).val.invD01 = ((1 + (tNode (u, 0)) ^ 2) ^ 512)⁻¹ :=
      by simpa using invD_eq_inv_ds u 0
    have hd1 : (fibreGeomM2 v2TableA v2TableB u).val.invD01 = ((1 + (tNode (u, 1)) ^ 2) ^ 512)⁻¹ :=
      by simpa using invD_eq_inv_ds u 1
    have hd2 : (fibreGeomM2 v2TableA v2TableB u).val.invD23 = ((1 + (tNode (u, 2)) ^ 2) ^ 512)⁻¹ :=
      by simpa using invD_eq_inv_ds u 2
    have hd3 : (fibreGeomM2 v2TableA v2TableB u).val.invD23 = ((1 + (tNode (u, 3)) ^ 2) ^ 512)⁻¹ :=
      by simpa using invD_eq_inv_ds u 3
    have hmapD (s : Lane) : toG ((1 + (tNode (u, s)) ^ 2) ^ 512)⁻¹ =
        ((1 + (toG (tNode (u, s))) ^ 2) ^ 512)⁻¹ := by
      simp only [map_inv₀, map_pow, map_add, map_one]
    have htoG (x : M) : algebraMap F G (algebraMap M F x) = toG x := rfl
    change inv₀Fun (toG (fibrePt u).1) (toG (fibrePt u).2)
      (fun s => (1 + (toG (tNode (u, s))) ^ 2) ^ 512) (fun a => toG (vals a)) k = _
    rcases k with ⟨kv, hkv⟩
    have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
    · simp only [inv₀Fun, circleInv4M2, bind_val, mk_pure_val, readAt, mMul, mAdd, mSub, htoG,
        hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1,
        div_eq_mul_inv, mul_inv, map_add, map_sub, map_mul, map_inv₀, map_ofNat,
        ↓reduceIte, Nat.reduceEqDiff]
      rw [show toG (fibreGeomM2 v2TableA v2TableB u).val.invD01 =
            ((1 + (toG (tNode (u, 0))) ^ 2) ^ 512)⁻¹ from hd0 ▸ hmapD 0]
      rw [show ((1 + (toG (tNode (u, 1))) ^ 2) ^ 512)⁻¹ =
            ((1 + (toG (tNode (u, 0))) ^ 2) ^ 512)⁻¹ from by
              rw [← hmapD 1, ← hd1, hd0, hmapD 0]]
      rw [show toG (fibreGeomM2 v2TableA v2TableB u).val.invD23 =
            ((1 + (toG (tNode (u, 2))) ^ 2) ^ 512)⁻¹ from hd2 ▸ hmapD 2]
      rw [show ((1 + (toG (tNode (u, 3))) ^ 2) ^ 512)⁻¹ =
            ((1 + (toG (tNode (u, 2))) ^ 2) ^ 512)⁻¹ from by
              rw [← hmapD 3, ← hd3, hd2, hmapD 2]]
      generalize ((1 + (toG (tNode (u, 0))) ^ 2) ^ 512)⁻¹ = d01
      generalize ((1 + (toG (tNode (u, 2))) ^ 2) ^ 512)⁻¹ = d23
      ring
  inv1_eq u vals k := by
    have hcore := fibreGeomM2_v2_core u
    have htoG (x : M) : algebraMap F G (algebraMap M F x) = toG x := rfl
    change inv₁Fun (toG (lineX u.1)) (toG (lineY u.1)) (toG (lineZ u.1))
      (fun a => (vals a).toG) k = _
    rcases k with ⟨kv, hkv⟩
    have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
    · simp only [inv₁Fun, lineInvG10M, bind_val, mk_pure_val, readAt, htoG,
        G10.toG_mulMM, G10.toG_addM, G10.toG_subM,
        hcore.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.1,
        hcore.2.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1,
        div_eq_mul_inv, mul_inv, map_mul, map_inv₀, map_ofNat, ↓reduceIte, Nat.reduceEqDiff]
      ring
  lastPoly_eq u coeffs := by
    exact (evalFinal64M_eq_lastBasis coeffs (zNode u.1)
      (fibreGeomM2 v2TableA v2TableB u).val.finalFacts
      (fibreGeomM2_v2_core u).2.2.2.2.2.2.2.2.2.2.2).symm

#print axioms mPow512_cost
#print axioms mPow512_val
#print axioms fibreGeomM2_cost
#print axioms circleInv4M2_cost
#print axioms circleInvG10M2_cost
#print axioms testFibreM2_cost_le
#print axioms filterFibresM2_cost_le
#print axioms filterFibresCost2_exact
#print axioms testFibreM2_iff_mem_support
#print axioms filterFibresM2_eq_filter
#print axioms pointAtM_v2_eq_fibrePt
#print axioms v2Geometry_realizes
end V2.Cost2
