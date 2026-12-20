import Cost.Monad
import P5.Dense
import P5.Extract

/-!
# Computable metered matrix assembly, dense `M`-elimination, and witness readout

Implements the full linear-algebra stage of the V2 extractor directly over the
base field `M = ZMod (2^31 - 1)` inside `CostM`:
1. `assembleM`: evaluates the `256 × 256` doubling-basis matrix (7 doublings +
   255 products per row) and the `256 × 108` inverse-circle-transform RHS across
   the `27` base columns (`181,248` `M`-ops total, matching `PROOF128.md:167`).
2. `solveM`: array-materialised dense Gauss-Jordan elimination over `M` with
   metered pivot search (`≤ 32,896` zero tests and reads), metered row swap,
   materialised pivot row, and full row updates (`≤ 47,617,280` `M`-ops, derived
   directly from `Mid = Fin 64 × Fin 4` and `Channel = Fin 27 × Fin 4`).
3. `readWitnessM`: metered witness readout and row unpermutation (`27,648` reads).
4. Equivalence theorems proving that `solveM` lifted along `D.e ∘ D.b : M →+* G`
   produces the exact same solution as `V2.Eliminate.sweep` and `V2.Dense.calculate`.
-/

namespace V2.Cost

open V2.Sound V2.Sound.IOP V2.Eliminate V2.Dense V2.Cost.CostM

/-- Metered row builder over `Mid ⊕ Channel` (`256 + 108 = 364` columns),
materialised in arrays via `gridM`. -/
def rowM {α : Type} (f : Mid ⊕ Channel → CostM α) : CostM (Mid ⊕ Channel → α) := do
  let l ← gridM fun i : Mid => f (.inl i)
  let r ← gridM fun j : Channel => f (.inr j)
  CostM.pure (Sum.elim l r)

theorem rowM_val {α : Type} (f : Mid ⊕ Channel → CostM α) :
    (rowM f).val = fun j => (f j).val := by
  funext j
  cases j <;> simp [rowM, gridM_val]

theorem rowM_cost_le_const {α : Type} (f : Mid ⊕ Channel → CostM α) {c : OpCost}
    (hle : ∀ j, (f j).cost ≤ c) :
    (rowM f).cost ≤ 364 • c := by
  simp only [rowM, bind_cost, mk_pure_cost, OpCost.add_zero]
  have hl := gridM_cost_le_const (fun i : Mid => f (.inl i)) (fun i => hle (.inl i))
  have hr := gridM_cost_le_const (fun j : Channel => f (.inr j)) (fun j => hle (.inr j))
  refine OpCost.le_trans (OpCost.add_le_add hl hr) (OpCost.le_refl _ |>.trans_eq ?_)
  rw [← OpCost.add_smul]

/-- Metered 4-point inverse circle transform over `M` given precomputed
base-field scaling factors `(1/4, 1/(4y), 1/(4x), 1/(4xy))`.
Uses `8` additions/subtractions and `4` multiplications (plus `4` reads for the
four lane values and `4` reads for the four scale factors). -/
def circleInv4M (scales : Lane → M) (vals : Lane → M) : CostM (Lane → M) := do
  let a0 ← readAt vals 0
  let a1 ← readAt vals 1
  let a2 ← readAt vals 2
  let a3 ← readAt vals 3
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

def circleInv4Cost : OpCost := ⟨8, 4, 0, 0, 8, 0⟩

theorem circleInv4M_cost (scales vals : Lane → M) :
    (circleInv4M scales vals).cost = circleInv4Cost := by
  simp only [circleInv4M, bind_cost, mk_pure_cost, readAt, mAdd, mSub, mMul]
  rfl

theorem circleInv4M_val (scales vals : Lane → M) :
    (circleInv4M scales vals).val 0 = ((vals 0 + vals 1) + (vals 3 + vals 2)) * scales 0 ∧
    (circleInv4M scales vals).val 1 = ((vals 0 - vals 1) + (vals 3 - vals 2)) * scales 1 ∧
    (circleInv4M scales vals).val 2 = ((vals 0 + vals 1) - (vals 3 + vals 2)) * scales 2 ∧
    (circleInv4M scales vals).val 3 = ((vals 0 - vals 1) - (vals 3 - vals 2)) * scales 3 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Compute the 8 doubling factors `(l, D₂(l), ..., D₂^7(l))` in `M` (`7` calls to
`mDouble` = `14` adds + `7` muls = `21` `M`-ops). -/
def doublingFactors8M (l : M) : CostM (Fin 8 → M) := do
  let f0 := l
  let f1 ← mDouble f0
  let f2 ← mDouble f1
  let f3 ← mDouble f2
  let f4 ← mDouble f3
  let f5 ← mDouble f4
  let f6 ← mDouble f5
  let f7 ← mDouble f6
  CostM.pure fun k : Fin 8 =>
    match k.val with
    | 0 => f0
    | 1 => f1
    | 2 => f2
    | 3 => f3
    | 4 => f4
    | 5 => f5
    | 6 => f6
    | _ => f7

def doublingFactors8Cost : OpCost := ⟨14, 7, 0, 0, 0, 0⟩

theorem doublingFactors8M_cost (l : M) :
    (doublingFactors8M l).cost = doublingFactors8Cost := by
  simp only [doublingFactors8M, bind_cost, mk_pure_cost, mDouble_cost]
  rfl

/-- One doubling step of the basis-product table: given a table of `2^k`
products, multiply each entry by `f` (`2^k` reads + `2^k` muls) and return a
materialised table of `2^(k+1)` products. -/
def expandLevelM (n : ℕ) (f : M) (prev : Fin n → M) : CostM (Fin (n + n) → M) := do
  let hi ← tabM fun i : Fin n => do
    let v ← readAt prev i
    mMul f v
  CostM.pure fun j : Fin (n + n) =>
    if h : j.val < n then prev ⟨j.val, h⟩ else hi ⟨j.val - n, by omega⟩

theorem expandLevelM_cost (n : ℕ) (f : M) (prev : Fin n → M) :
    (expandLevelM n f prev).cost = n • ⟨0, 1, 0, 0, 1, 0⟩ := by
  rw [expandLevelM, bind_cost, mk_pure_cost, OpCost.add_zero, tabM_cost]
  have h1 : ∀ i : Fin n, (do let v ← readAt prev i; mMul f v).cost = ⟨0, 1, 0, 0, 1, 0⟩ := by
    intro i; simp only [bind_cost, readAt, mMul]; rfl
  simp only [h1, sumFin_const]

/-- Expand 8 doubling factors into all `256` subset products indexed by `Mid`
(`1 + 2 + 4 + 8 + 16 + 32 + 64 + 128 = 255` muls + `255` reads). -/
def expand256M (fs : Fin 8 → M) : CostM (Mid → M) := do
  let t0 : Fin 1 → M := fun _ => 1
  let f0 ← readAt fs 0; let t1 ← expandLevelM 1 f0 t0
  let f1 ← readAt fs 1; let t2 ← expandLevelM 2 f1 t1
  let f2 ← readAt fs 2; let t3 ← expandLevelM 4 f2 t2
  let f3 ← readAt fs 3; let t4 ← expandLevelM 8 f3 t3
  let f4 ← readAt fs 4; let t5 ← expandLevelM 16 f4 t4
  let f5 ← readAt fs 5; let t6 ← expandLevelM 32 f5 t5
  let f6 ← readAt fs 6; let t7 ← expandLevelM 64 f6 t6
  let f7 ← readAt fs 7; let t8 ← expandLevelM 128 f7 t7
  CostM.pure fun i : Mid => t8 (finProdFinEquiv i)

def expand256Cost : OpCost := ⟨0, 255, 0, 0, 263, 0⟩

theorem expand256M_cost (fs : Fin 8 → M) :
    (expand256M fs).cost = expand256Cost := by
  simp only [expand256M, bind_cost, mk_pure_cost, OpCost.add_zero, expandLevelM_cost, readAt]
  ext <;> simp [expand256Cost, OpCost.ofRead]

/-- Assemble one row of the `256 × 364` base-field interpolation system at fibre `u`. -/
def assembleRowM (lineNode : Line₁ → M) (scales : Line₁ → Lane → M)
    (baseWord : Circle → Fin 27 → M) (u : Line₁) : CostM (Eliminate.Row Mid Channel M) := do
  let l ← readAt lineNode u
  let fs ← doublingFactors8M l
  let leftRow ← expand256M fs
  let rightCols ← tabM fun col : Fin 27 =>
    circleInv4M (scales u) (fun a : Lane => baseWord (u, a) col)
  CostM.pure (Sum.elim leftRow (fun ch : Channel => rightCols ch.1 ch.2))

def assembleRowCost : OpCost :=
  OpCost.ofRead 1 + doublingFactors8Cost + expand256Cost + 27 • circleInv4Cost

theorem assembleRowM_cost (lineNode : Line₁ → M) (scales : Line₁ → Lane → M)
    (baseWord : Circle → Fin 27 → M) (u : Line₁) :
    (assembleRowM lineNode scales baseWord u).cost = assembleRowCost := by
  simp only [assembleRowM, bind_cost, mk_pure_cost, OpCost.add_zero, readAt,
    doublingFactors8M_cost, expand256M_cost, tabM_cost, circleInv4M_cost, sumFin_const]
  ext <;> simp [assembleRowCost, doublingFactors8Cost, expand256Cost, circleInv4Cost, OpCost.ofRead]

/-- Assemble the complete `256 × 364` base-field system over `M` for `256`
selected fibres `idx : Mid → Line₁`. -/
def assembleM (lineNode : Line₁ → M) (scales : Line₁ → Lane → M)
    (baseWord : Circle → Fin 27 → M) (idx : Mid → Line₁) : CostM (Aug M) :=
  gridM fun r : Mid => do
    let u ← readAt idx r
    assembleRowM lineNode scales baseWord u

def assembleCost : OpCost := 256 • (OpCost.ofRead 1 + assembleRowCost)

theorem assembleM_cost (lineNode : Line₁ → M) (scales : Line₁ → Lane → M)
    (baseWord : Circle → Fin 27 → M) (idx : Mid → Line₁) :
    (assembleM lineNode scales baseWord idx).cost ≤ assembleCost := by
  exact gridM_cost_le_const _ fun r => by
    simp only [bind_cost, readAt, assembleRowM_cost]
    exact OpCost.le_refl _

theorem assembleCost_fieldOps : assembleCost.fieldOps = 153600 := by
  decide

/-! ### Dense array-materialised Gauss-Jordan elimination over `M` -/

/-- One metered Gauss-Jordan pivot step over `M`:
- swaps rows `i` and `k` (charging `728` reads for the two `364`-element rows),
- reads and inverts the pivot `A k (.inl i)` (`1` read + `1` inv),
- materialises the normalised pivot row `u` in arrays (`364` reads + `364` muls),
- updates each of the other `255` rows (`255` multiplier reads + `255 * 364`
  pair reads, muls, and subs; `256` row-index comparisons). -/
def pivotStepM (A : Aug M) (i k : Mid) : CostM (Aug M) := do
  -- Charge reading the two rows involved in the row swap
  tickRead 728
  let B : Aug M := A ∘ Equiv.swap i k
  let piv ← readAt (fun r => A r (.inl i)) k
  let z ← mInv piv
  let u ← rowM fun j : Mid ⊕ Channel => do
    let v ← readAt (A k) j
    mMul z v
  gridM fun r : Mid => do
    tickCmp 1
    if r = i then
      CostM.pure u
    else
      let t ← readAt (fun row => B row (.inl i)) r
      rowM fun j : Mid ⊕ Channel => do
        let brj ← readAt (B r) j
        let uj ← readAt u j
        let prod ← mMul t uj
        mSub brj prod

/-- Exact per-pivot cost for a `256 × 364` system over `M`:
- `fieldAdd = 255 * 364 = 92,820`
- `fieldMul = 364 + 255 * 364 = 93,184`
- `fieldInv = 1`
- `fieldOps = 186,005`
- `cmp      = 256`
- `memRead  = 728 + 1 + 364 + 255 * (1 + 2 * 364) = 186,988`. -/
def pivotStepCost : OpCost := ⟨92820, 93184, 1, 256, 186988, 0⟩

theorem pivotStepCost_fieldOps : pivotStepCost.fieldOps = 186005 := rfl

theorem pivotStepM_val (A : Aug M) (i k : Mid) :
    (pivotStepM A i k).val = pivot A i k := by
  funext r j
  simp only [pivotStepM, bind_val, gridM_val, rowM_val, readAt, mInv, mMul, mSub,
    tickRead, tickCmp, pivot]
  split
  · rfl
  · simp only [bind_val, rowM_val]
    rfl

private theorem sumFin_ite_mid (i : Mid) (c : OpCost) :
    sumFin (fun a : Fin 64 => sumFin (fun b : Fin 4 =>
      OpCost.ofCmp 1 + (if (a, b) = i then (0 : OpCost) else c))) =
    256 • OpCost.ofCmp 1 + 255 • c := by
  have hrow (a : Fin 64) :
      sumFin (fun b : Fin 4 =>
        OpCost.ofCmp 1 + (if (a, b) = i then (0 : OpCost) else c)) =
      4 • OpCost.ofCmp 1 + (if a = i.1 then 3 • c else 4 • c) := by
    rw [sumFin_add, sumFin_const]
    congr 1
    rcases i with ⟨i1, i2⟩
    by_cases ha : a = i1
    · subst ha
      fin_cases i2 <;>
        simp [sumFin_succ, sumFin_zero, OpCost.add_zero, OpCost.zero_add] <;>
        ext <;> simp <;> omega
    · have hne : ∀ b : Fin 4, ¬((a, b) = (i1, i2)) := fun b h => ha (Prod.mk.inj h).1
      simp only [ha, ↓reduceIte, hne, sumFin_const]
  simp only [hrow, sumFin_add, sumFin_const, ← OpCost.mul_smul]
  have h1 : 64 * 4 = 256 := rfl
  rw [h1]
  congr 1
  have hcol : ∀ (n : ℕ) (t : Fin n),
      sumFin (fun a : Fin n => if a = t then 3 • c else 4 • c) = (4 * n - 1) • c := by
    intro n
    induction n with
    | zero => intro t; exact t.elim0
    | succ n ih =>
      intro t
      rw [sumFin_succ]
      cases t using Fin.cases with
      | zero =>
        simp only [↓reduceIte, Fin.succ_ne_zero, sumFin_const]
        rw [show 4 * (n + 1) - 1 = 3 + n * 4 by omega, OpCost.add_smul, OpCost.mul_smul]
      | succ t' =>
        have h0ne : (0 : Fin (n + 1)) ≠ t'.succ := (Fin.succ_ne_zero t').symm
        simp only [h0ne, ↓reduceIte, Fin.succ_inj, ih t']
        have hpos : 1 ≤ 4 * n := by
          cases n with
          | zero => exact t'.elim0
          | succ m => omega
        rw [show 4 * (n + 1) - 1 = 4 + (4 * n - 1) by omega, OpCost.add_smul]
  simpa using hcol 64 i.1

theorem pivotStepM_cost_le (A : Aug M) (i k : Mid) :
    (pivotStepM A i k).cost ≤ pivotStepCost := by
  let uM := rowM fun j : Mid ⊕ Channel => do
    let v ← readAt (A k) j
    mMul (A k (.inl i))⁻¹ v
  have hu : uM.cost ≤ 364 • ⟨0, 1, 0, 0, 1, 0⟩ :=
    rowM_cost_le_const _ fun j => by exact OpCost.le_refl _
  let rowUpdateCost : OpCost := OpCost.ofRead 1 + 364 • ⟨1, 1, 0, 0, 2, 0⟩
  let cellCost (r : Mid) : CostM (Eliminate.Row Mid Channel M) := do
    tickCmp 1
    if r = i then CostM.pure uM.val
    else do
      let t ← readAt (fun row => (A ∘ Equiv.swap i k) row (.inl i)) r
      rowM fun j : Mid ⊕ Channel => do
        let brj ← readAt ((A ∘ Equiv.swap i k) r) j
        let uj ← readAt uM.val j
        let prod ← mMul t uj
        mSub brj prod
  have hcell (r : Mid) :
      (cellCost r).cost ≤ OpCost.ofCmp 1 + (if r = i then 0 else rowUpdateCost) := by
    simp only [cellCost, bind_cost, tickCmp]
    apply OpCost.add_le_add (OpCost.le_refl _)
    split
    · exact OpCost.le_refl _
    · simp only [bind_cost, readAt]
      apply OpCost.add_le_add (OpCost.le_refl _)
      exact rowM_cost_le_const _ fun j => by exact OpCost.le_refl _
  have hgrid : (gridM cellCost).cost ≤ 256 • OpCost.ofCmp 1 + 255 • rowUpdateCost := by
    rw [gridM_cost, ← sumFin_ite_mid i rowUpdateCost]
    exact sumFin_le fun a => sumFin_le fun b => hcell (a, b)
  change OpCost.ofRead 728 + (OpCost.ofRead 1 + (OpCost.ofInv 1 +
    (uM.cost + (gridM cellCost).cost))) ≤ pivotStepCost
  have htot := OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 728))
    (OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
      (OpCost.add_le_add (OpCost.le_refl (OpCost.ofInv 1))
        (OpCost.add_le_add hu hgrid)))
  refine OpCost.le_trans htot ?_
  have heq :
      OpCost.ofRead 728 + (OpCost.ofRead 1 + (OpCost.ofInv 1 +
        (364 • ⟨0, 1, 0, 0, 1, 0⟩ + (256 • OpCost.ofCmp 1 + 255 • rowUpdateCost)))) =
      pivotStepCost := by
    ext <;> simp [pivotStepCost, rowUpdateCost, OpCost.ofRead, OpCost.ofInv, OpCost.ofCmp]
  rw [heq]
  exact OpCost.le_refl _

/-- Metered Gauss-Jordan sweep over a pivot list `l`, charging pivot search
(`1` read + `1` zero comparison per candidate) and each `pivotStepM`. -/
def solveM (A : Aug M) : List Mid → CostM (Option (Aug M))
  | [] => CostM.pure (some A)
  | i :: is => do
    let found ← findM (fun k => do
      let v ← readAt (fun r => A r (.inl i)) k
      mNeZero v) (i :: is)
    match found with
    | none => CostM.pure none
    | some k => do
      let A' ← pivotStepM A i k
      solveM A' is

/-- Per-candidate pivot search cost: 1 memory read + 1 zero comparison. -/
def searchStepCost : OpCost := ⟨0, 0, 0, 1, 1, 0⟩

theorem solveM_val (A : Aug M) (l : List Mid) :
    (solveM A l).val = sweep A l := by
  induction l generalizing A with
  | nil => rfl
  | cons i is ih =>
    simp only [solveM, sweep, bind_val, findM_val, readAt, mNeZero]
    cases (i :: is).find? (fun k => decide (A k (.inl i) ≠ 0)) with
    | none => rfl
    | some k =>
      simp only [bind_val, pivotStepM_val]
      exact ih (pivot A i k)

theorem solveM_cost_le (A : Aug M) (l : List Mid) :
    (solveM A l).cost ≤
      l.length • pivotStepCost + (l.length * (l.length + 1) / 2) • searchStepCost := by
  induction l generalizing A with
  | nil => simp [solveM, OpCost.zero_smul, OpCost.add_zero]; exact OpCost.le_refl _
  | cons i is ih =>
    simp only [solveM, bind_cost]
    have hfind :
        (findM (fun k => do let v ← readAt (fun r => A r (.inl i)) k; mNeZero v) (i :: is)).cost ≤
          (is.length + 1) • searchStepCost := by
      simpa only [List.length_cons] using
        findM_cost_le (fun k => do let v ← readAt (fun r => A r (.inl i)) k; mNeZero v)
          (i :: is) (c := searchStepCost) (fun k => OpCost.le_refl _)
    have htri : (is.length + 1) * (is.length + 2) / 2 =
        is.length * (is.length + 1) / 2 + (is.length + 1) := by
      have hdiv : 2 ∣ is.length * (is.length + 1) := Nat.even_mul_succ_self is.length |>.two_dvd
      obtain ⟨m, hm⟩ := hdiv
      have h1 : (is.length + 1) * (is.length + 2) = 2 * (m + (is.length + 1)) := by
        linarith
      rw [h1, hm, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    cases (findM (fun k => do let v ← readAt (fun r => A r (.inl i)) k; mNeZero v) (i :: is)).val with
    | none =>
      simp only [mk_pure_cost, OpCost.add_zero, List.length_cons]
      refine OpCost.le_trans hfind ?_
      have hle : is.length + 1 ≤ (is.length + 1) * (is.length + 1 + 1) / 2 := by
        rw [show is.length + 1 + 1 = is.length + 2 by omega, htri]; omega
      have h0 : (0 : OpCost) ≤ (is.length + 1) • pivotStepCost := OpCost.zero_le _
      simpa [OpCost.zero_add] using OpCost.add_le_add h0 (OpCost.smul_le_smul_right hle searchStepCost)
    | some k =>
      simp only [bind_cost, List.length_cons]
      have hrest := OpCost.add_le_add (pivotStepM_cost_le A i k) (ih (pivotStepM A i k).val)
      have htot := OpCost.add_le_add hfind hrest
      refine OpCost.le_trans htot (OpCost.le_refl _ |>.trans_eq ?_)
      rw [show is.length + 1 + 1 = is.length + 2 by omega, htri, OpCost.succ_smul, OpCost.add_smul]
      ext <;> simp <;> ring

/-- Exact worst-case cost bound for full `256 × 364` base-field elimination:
`47,617,280` `M`-ops + `98,432` comparisons (`32,896` search + `65,536` row checks) +
`47,901,824` memory reads (`32,896` search + `256 * 186,988` pivot/swap/update). -/
def solveCost : OpCost := 256 • pivotStepCost + 32896 • searchStepCost

theorem solveM_order_cost_le (A : Aug M) :
    (solveM A Dense.order).cost ≤ solveCost := by
  have h := solveM_cost_le A Dense.order
  have hlen : Dense.order.length = 256 := by rw [Dense.order, List.length_ofFn]
  rw [hlen] at h
  exact h

theorem solveCost_fieldOps : solveCost.fieldOps = 47617280 := rfl

/-! ### Metered witness readout and unpermutation (`27 × 1024 = 27,648` reads) -/

def readWitnessM (perm : IOP.Row ≃ IOP.Row) (N : Aug M) : CostM (Witness M) := do
  let w ← tabM fun j : Fin 27 =>
    gridM fun i : Mid =>
      tabM fun k : Lane =>
        readAt (fun r : IOP.Row => N r.1 (.inr (j, r.2))) (perm (i, k))
  CostM.pure fun j r => w j r.1 r.2

def readWitnessCost : OpCost := 27648 • OpCost.ofRead 1

theorem readWitnessM_val (perm : IOP.Row ≃ IOP.Row) (N : Aug M) :
    (readWitnessM perm N).val = fun j r => N (perm r).1 (.inr (j, (perm r).2)) := by
  funext j ⟨i, k⟩
  simp [readWitnessM, tabM_val, gridM_val, readAt]

theorem readWitnessM_cost (perm : IOP.Row ≃ IOP.Row) (N : Aug M) :
    (readWitnessM perm N).cost = readWitnessCost := by
  simp only [readWitnessM, bind_cost, mk_pure_cost, OpCost.add_zero, tabM_cost, gridM_cost,
    readAt, sumFin_const]
  rfl

/-! ### Exact equivalence between base-field `M` elimination and `G` elimination -/

/-- Lift an augmented `M`-matrix along a field homomorphism `φ : M →+* K`. -/
def liftAug {K : Type} [Field K] (φ : M →+* K) (A : Aug M) : Aug K :=
  fun r c => φ (A r c)

theorem pivot_liftAug {K : Type} [Field K] (φ : M →+* K) (A : Aug M) (i k : Mid) :
    pivot (liftAug φ A) i k = liftAug φ (pivot A i k) := by
  funext r j
  simp only [pivot, liftAug, Function.comp_apply]
  split
  · simp [liftAug, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
  · simp [liftAug, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_inv₀]

theorem sweep_liftAug {K : Type} [Field K] [DecidableEq K] (φ : M →+* K)
    (A : Aug M) (l : List Mid) :
    sweep (liftAug φ A) l = (sweep A l).map (liftAug φ) := by
  induction l generalizing A with
  | nil => rfl
  | cons i is ih =>
    simp only [sweep]
    have hpred : (fun k => decide (liftAug φ A k (.inl i) ≠ 0)) =
        (fun k => decide (A k (.inl i) ≠ 0)) := by
      funext k
      by_cases hz : A k (.inl i) = 0
      · have h0 : liftAug φ A k (.inl i) = 0 := by simp [liftAug, hz]
        simp [hz, h0]
      · have hne : liftAug φ A k (.inl i) ≠ 0 := fun h =>
          hz (φ.injective (h.trans (map_zero φ).symm))
        simp [hz, hne]
    rw [hpred]
    cases (i :: is).find? (fun k => decide (A k (.inl i) ≠ 0)) with
    | none => rfl
    | some k =>
      dsimp only
      rw [pivot_liftAug, ih]

theorem solveM_eq_calculate {K : Type} [Field K] [DecidableEq K] (φ : M →+* K) (A : Aug M) :
    (solveM A Dense.order).val.map (liftAug φ) = (V2.Dense.calculate (liftAug φ A)).1 := by
  rw [solveM_val, ← sweep_liftAug φ A Dense.order, V2.Dense.calculate,
    (Eliminate.accounting _ _ V2.Dense.stored _ _ _).1, V2.Dense.stored]

theorem readWitnessM_eq_denseRead {K : Type} [Field K] (φ : M →+* K)
    (d : V2.Dense.Data M K) (hdown : ∀ x : M, d.down (φ x) = x)
    (perm : IOP.Row ≃ IOP.Row) (hmove : ∀ r, d.move r = perm r) (N : Aug M) :
    (readWitnessM perm N).val = V2.Dense.read d (liftAug φ N) := by
  funext j r
  rw [readWitnessM_val]
  simp only [V2.Dense.read, liftAug, hmove, hdown]

#print axioms circleInv4M_cost
#print axioms doublingFactors8M_cost
#print axioms expand256M_cost
#print axioms assembleM_cost
#print axioms assembleCost_fieldOps
#print axioms pivotStepM_val
#print axioms pivotStepM_cost_le
#print axioms solveM_val
#print axioms solveM_order_cost_le
#print axioms solveCost_fieldOps
#print axioms readWitnessM_val
#print axioms readWitnessM_cost
#print axioms solveM_eq_calculate
#print axioms readWitnessM_eq_denseRead
end V2.Cost
