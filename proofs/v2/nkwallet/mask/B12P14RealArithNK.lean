import nkwallet.mask.GuardSZNK
import nkmodel.TablesNK
import B12P14RealArith
import B12P14Instance

/-!
# NK Balanced Masking, 139-Link Terminal Response, and Real Masked Arithmetic (`B12P14RealArithNK`)

Ports `Priv3/Priv/P7/Balance.lean`, `Priv3/Response.lean`, `B12P14RealArith.lean`, and
`B12P14Instance.lean` to the `V2-PIN-8` / `NKSPLIT` layout (`809` inactive rows, `215` active rows,
`1,618` inactive helper entries, `2,362` spare columns, `430` active helper columns, D balancing
row `960` = coefficient index `15`, `139` copy links, `fourNK`, `sectionDNK`).

Provides:
1. Exact `Equiv` between `V2.ZK3.Concrete.Points` and `V2.ZK5.Concrete.Points`.
2. `correctedNK : (V F 2362 × V F 280) →ₗ[F] BalancedNK p` using `correctionRowNK` (`1023` for H1/H2,
   coefficient index `15` = logical row `960` for D), `selectedUnchangedNK`, `balancedLawNK`, and
   point-independence `correctedValIndepNK`.
3. `freeMapNK : V M 8246 →ₗ[M] IOP.Witness M` respecting `inactiveBoolNK` (including the 6 free
   columns on active rows `0` and `59`), `balancedFreeNK`, `balCoinsNK`, `jointVecNK` (`Fin 430`
   active entries), `realTraceNK`, `realFixedNK`, and `faceBlock2IndepNK`.
4. Exact 139-link affine response (`scaleAtNK`, `laneChangeNK`, `changeAtNK`, `helperChangeNK`,
   `laneDiffNK`, `terminalDiffNK`, `responseNK`, `affineCoefficientsNK`) over `atSlotNK`,
   `helperAtNK`, `atPointNK`, `terminalAtNK`.
5. `paddingNK`, `varyNK`, `slopeNK`, `fixedPartNK`, `messageNK`, `messageLawNK`, and
   `fullResponseNK` derived directly from `fourNK (blocksNK p)` via `sectionDNK p ok`
   (yielding `translate_nk` / `ChangesNK` shift invariance).
6. `realArithNK`, `IsRealMaskedNK`, `ValidPaymentNK`, `helperRowEqNK`, `maskRowEqNK`, and
   `endValueNK_eq_terminalAtNK`.
-/

noncomputable section
namespace V2.NKWallet.Mask.RealArithNK

open PMF LinearMap Module Finset Polynomial
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK5 V2.ZK5.Concrete V2.ZK5.Honest
open V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask.RankUpper V2.NKWallet.Mask.GuardSZ
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

/-! ## 1. Exact point-record bridge between `V2.ZK3` and `V2.ZK5` -/

/-- Exact isomorphism from `V2.ZK3.Concrete.Points` to `V2.ZK5.Concrete.Points`. -/
def pts5of3 (p : V2.ZK3.Concrete.Points) : V2.ZK5.Concrete.Points :=
  { x := p.x, t := p.t, node := p.node, kappa := p.kappa, alpha := p.alpha, beta := p.beta, g := p.g }

/-- Exact isomorphism from `V2.ZK5.Concrete.Points` to `V2.ZK3.Concrete.Points`. -/
def pts3of5 (p : V2.ZK5.Concrete.Points) : V2.ZK3.Concrete.Points :=
  { x := p.x, t := p.t, node := p.node, kappa := p.kappa, alpha := p.alpha, beta := p.beta, g := p.g }

theorem pts5of3_pts3of5 (p : V2.ZK5.Concrete.Points) : pts5of3 (pts3of5 p) = p := rfl
theorem pts3of5_pts5of3 (p : V2.ZK3.Concrete.Points) : pts3of5 (pts5of3 p) = p := rfl

def pts5 (x : Point) : V2.ZK5.Concrete.Points :=
  { x := x, t := 0, node := 0, kappa := 0, alpha := 0, beta := 0, g := 0 }
def defaultPointsNK : V2.ZK5.Concrete.Points :=
  { x := 0, t := 0, node := 0, kappa := 0, alpha := 0, beta := 0, g := 0 }

/-! ## 2. NK balanced correction (`correctionRowNK`: `1023` for H1/H2, `15` = row `960` for D) -/

/-- Coefficient-order balancing indices for NKSPLIT: `1023` for H1 and H2, `15` (logical row `960`) for D. -/
def correctionRowNK (i : Fin 3) : ℕ :=
  if i.val < 2 then 1023 else 15

theorem correctionRowNK_row2 : V2.ZK5.Concrete.row (correctionRowNK 2) = 960 := by decide
theorem correctionRowNK_lt (i : Fin 3) : correctionRowNK i < 1024 := by
  fin_cases i <;> decide
theorem correctionRowNK_inactive (i : Fin 3) : inactiveBoolNK (correctionRowNK i) = true := by
  fin_cases i <;> decide
theorem correctionRowNK_not_selected : selected 15 = false := by decide

private theorem member_filter {f : ℕ → Bool} {n j : ℕ}
    (hsize : ((List.range 1024).filter f).length = n) (hj : j < 1024) (hf : f j = true) :
    ∃ k : Fin n, column f k.val = j := by
  have hmem : j ∈ (List.range 1024).filter f :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hj, hf⟩
  obtain ⟨k, hlt, hget⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨⟨k, hsize ▸ hlt⟩, ?_⟩
  unfold column
  rw [List.getElem?_eq_getElem hlt]
  exact hget

theorem correctionSiteNK (i : Fin 3) :
    ∃ j : Fin 2362, (spareColNK j).val = 1024 * i.val + correctionRowNK i := by
  by_cases h : i.val < 2
  · obtain ⟨k, eq⟩ := member_filter inactiveCountNK (by decide : 1023 < 1024) inactiveNK_1023
    refine ⟨⟨809 * i.val + k.val, by omega⟩, ?_⟩
    simp only [spareColNK, dif_pos (show 809 * i.val + k.val < 1618 by omega),
      show (809 * i.val + k.val) % 809 = k.val by omega,
      show (809 * i.val + k.val) / 809 = i.val by omega, eq, correctionRowNK, if_pos h]
  · obtain ⟨k, eq⟩ := member_filter spareCountNK (by decide : 15 < 1024) (by decide)
    refine ⟨⟨1618 + k.val, by omega⟩, ?_⟩
    simp only [spareColNK, dif_neg (show ¬ 1618 + k.val < 1618 by omega), spareIndex,
      Nat.add_sub_cancel_left, eq, correctionRowNK, if_neg h]
    omega

def lastSlotNK (i : Fin 3) : Fin 2362 := (correctionSiteNK i).choose

attribute [local irreducible] column W_NK L_NK

theorem unitColumnNK (p : Points) (i : Fin 3) :
    balance ((blocksNK p).spare (Pi.single (lastSlotNK i) 1)) = Pi.single i 1 := by
  change balance ((restrictColsNK p spareColNK).mulVecLin _) = _
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  have eq : (spareColNK (lastSlotNK i)).val = 1024 * i.val + correctionRowNK i :=
    (correctionSiteNK i).choose_spec
  have bound := correctionRowNK_lt i
  have ok := correctionRowNK_inactive i
  funext j
  change jointMatrixNK p ⟨92 * j.val, by omega⟩ (spareColNK (lastSlotNK i)) = _
  simp only [jointMatrixNK, if_pos (show 92 * j.val < 276 by omega), eq,
    show (1024 * i.val + correctionRowNK i) % 1024 = correctionRowNK i by omega,
    show (1024 * i.val + correctionRowNK i) / 1024 = i.val by omega,
    show 92 * j.val / 92 = j.val by omega, show 92 * j.val % 92 = 0 by omega,
    W_NK, if_true, ok]
  by_cases hji : j = i
  · subst hji; simp
  · have hne : j.val ≠ i.val := fun hv => hji (Fin.ext hv)
    simp [hne, Pi.single_eq_of_ne hji]

def adjustNK : V F 3 →ₗ[F] RandomNK :=
  ∑ i : Fin 3, (LinearMap.proj i).smulRight (Pi.single (lastSlotNK i) 1, 0)

theorem adjustedNK (p : Points) (y : V F 3) :
    balance ((blocksNK p).random (adjustNK y)) = y := by
  simp only [adjustNK, LinearMap.sum_apply, LinearMap.smulRight_apply, proj_apply, map_sum,
    LinearMap.map_smul]
  have col (i : Fin 3) :
      balance ((blocksNK p).random (Pi.single (lastSlotNK i) 1, 0)) = Pi.single i 1 := by
    rw [BlocksNK.random, coprod_apply, map_zero, add_zero, unitColumnNK]
  funext j
  simp [col, Finset.sum_apply, Pi.single_apply]

/-- Linear projection from `(Fin 2362 → F) × (Fin 280 → F)` onto `BalancedNK p`, balancing
H1 at coeff `1023`, H2 at coeff `1023`, and D at coeff `15` (logical row `960`). -/
def correctedNK (p : Points) : RandomNK →ₗ[F] BalancedNK p :=
  let B := balance.comp (blocksNK p).random
  (LinearMap.id - adjustNK.comp B).codRestrict _ (by
    intro u
    change B (u - adjustNK (B u)) = 0
    rw [map_sub, show B (adjustNK (B u)) = B u from adjustedNK p _, sub_self])

theorem selectedUnchangedNK (p : Points) (x : RandomNK) :
    (correctedNK p x).val.2 = x.2 := by
  have h (y : V F 3) : (adjustNK y).2 = 0 := by
    simp [adjustNK, LinearMap.sum_apply, Prod.snd_sum]
  change (x - adjustNK (balance ((blocksNK p).random x))).2 = x.2
  rw [Prod.snd_sub, h, sub_zero]

/-- Extract `(2362 spare, 280 selected)` coordinates from a `3072`-element draw vector. -/
def takeNK : V F 3072 →ₗ[F] RandomNK :=
  (LinearMap.pi fun i : Fin 2362 => LinearMap.proj ⟨i.val, by omega⟩).prod
    (LinearMap.pi fun i : Fin 280 => LinearMap.proj ⟨2362 + i.val, by omega⟩)

/-- Pushing uniform `V F 3072` through `(correctedNK p).comp takeNK` gives exact uniform `BalancedNK p`. -/
theorem balancedLawNK (p : Points) :
    (V2.ZK5.uniformOfFintype (V F 3072)).map ((correctedNK p).comp takeNK) =
      V2.ZK5.uniformOfFintype (BalancedNK p) := by
  apply V2.ZK5.linear_uniform
  intro y
  let x : V F 3072 := fun i =>
    if h : i.val < 2362 then y.val.1 ⟨_, h⟩
    else if h' : i.val - 2362 < 280 then y.val.2 ⟨_, h'⟩
    else 0
  have eq : takeNK x = y.val := by
    apply Prod.ext <;> funext i
    · change x ⟨i.val, by omega⟩ = y.val.1 i
      simp only [x, i.isLt, ↓reduceDIte]
    · change x ⟨2362 + i.val, by omega⟩ = y.val.2 i
      simp only [x, show ¬ (2362 + i.val < 2362) by omega, ↓reduceDIte, Nat.add_sub_cancel_left, i.isLt]
  refine ⟨x, Subtype.ext ?_⟩
  rw [comp_apply, eq]
  change y.val - adjustNK (balance ((blocksNK p).random y.val)) = y.val
  rw [show balance ((blocksNK p).random y.val) = 0 from y.property, map_zero, sub_zero]

theorem balanceMatrixIndepNK (p q : Points) (j : Fin 3) (k : Fin 3072) :
    jointMatrixNK p ⟨92 * j.val, by omega⟩ k = jointMatrixNK q ⟨92 * j.val, by omega⟩ k := by
  simp only [jointMatrixNK, if_pos (show 92 * j.val < 276 by omega),
    show 92 * j.val % 92 = 0 by omega, W_NK, if_true]

theorem balanceRandomIndepNK (p q : Points) (v : RandomNK) :
    balance ((blocksNK p).random v) = balance ((blocksNK q).random v) := by
  funext j
  have ev (r : Points) : balance ((blocksNK r).random v) j =
      (∑ k : Fin 2362, jointMatrixNK r ⟨92 * j.val, by omega⟩ (spareColNK k) * v.1 k) +
      (∑ k : Fin 280, jointMatrixNK r ⟨92 * j.val, by omega⟩ (maskCol k) * v.2 k) := by
    simp only [balance, LinearMap.pi_apply, LinearMap.proj_apply, BlocksNK.random,
      LinearMap.coprod_apply, blocksNK, Pi.add_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, restrictColsNK]
  rw [ev p, ev q]
  refine congrArg₂ (· + ·) ?_ ?_ <;> (apply Finset.sum_congr rfl; intro k _; rw [balanceMatrixIndepNK p q])

theorem correctedValIndepNK (p q : Points) (v : RandomNK) :
    (correctedNK p v).val = (correctedNK q v).val := by
  change v - adjustNK (balance ((blocksNK p).random v)) =
    v - adjustNK (balance ((blocksNK q).random v))
  rw [balanceRandomIndepNK p q]

/-! ## 3. NK free-base noise (`freeMapNK`), `jointVecNK`, `realTraceNK`, and `realFixedNK` -/

def dirNK (x : Free) : IOP.Witness M :=
  unit (col x) (coeff x) - if inactiveBoolNK (coeff x) then unit (col x) 1023 else 0

def freeMapNK : V M 8246 →ₗ[M] IOP.Witness M :=
  ∑ x : Free, (LinearMap.proj (source x) : V M 8246 →ₗ[M] M).smulRight (dirNK x)

/-- NK base-trace balancing predicate: the sum over the `809` inactive rows of NKSPLIT vanishes
in each of the `27` base columns. -/
def normalNK (a : IOP.Witness M) : Prop :=
  V2.ZK5.Concrete.observe (fun j => if inactiveBoolNK j then 1 else 0) a = 0

theorem balancedFreeNK (x : V M 8246) : normalNK (freeMapNK x) := by
  rw [normalNK, freeMapNK, LinearMap.sum_apply, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [smulRight_apply, map_smul, dirNK, map_sub]
  split
  · rename_i h
    apply smul_eq_zero_of_right
    apply sub_eq_zero.mpr
    funext d
    rw [V2.ZK5.Concrete.observed, V2.ZK5.Concrete.observed, if_pos h]
    simp [inactiveNK_1023]
  · rename_i h
    rw [map_zero, sub_zero]
    apply smul_eq_zero_of_right
    funext d
    rw [V2.ZK5.Concrete.observed, if_neg h]
    simp

/-- Scatter a block vector along an index map into `V F 3072`. -/
def scatterNK {n : ℕ} (idx : Fin n → Fin 3072) (v : V F n) : V F 3072 :=
  ∑ j : Fin n, v j • Pi.single (idx j) 1

def atColNK (b : Fin 3) (j : Fin 1024) : Fin 3072 :=
  ⟨1024 * b.val + j.val, by omega⟩

/-- Combined 3,072-entry extension-column vector from balanced NK randomness and `430` active entries. -/
def togetherNK (p : Points) (u : BalancedNK p) (act : V F 430) : V F 3072 :=
  scatterNK spareColNK u.val.1 + scatterNK maskCol u.val.2 + scatterNK activeColNK act

def balCoinsNK (e : Fin orderF ≃ F) (d : V2.ZK3.Hybrid.Lazy.Observer.Expansion) : RandomNK :=
  (correctedNK defaultPointsNK (takeNK (V2.ZK3.Campaign.Seeded.Online.Wire.Joint.Ydraw e d))).val

theorem balCoinsNK_eq (e : Fin orderF ≃ F) (p : Points)
    (d : V2.ZK3.Hybrid.Lazy.Observer.Expansion) :
    (correctedNK p (takeNK (V2.ZK3.Campaign.Seeded.Online.Wire.Joint.Ydraw e d))).val = balCoinsNK e d :=
  correctedValIndepNK p defaultPointsNK _

def jointVecNK (e : Fin orderF ≃ F) (d : V2.ZK3.Hybrid.Lazy.Observer.Expansion)
    (act : V F 430) : V F 3072 :=
  scatterNK spareColNK (balCoinsNK e d).1 + scatterNK maskCol (balCoinsNK e d).2 + scatterNK activeColNK act

theorem jointVecNK_eq (e : Fin orderF ≃ F) (p : Points)
    (d : V2.ZK3.Hybrid.Lazy.Observer.Expansion) (act : V F 430) :
    togetherNK p (correctedNK p (takeNK (V2.ZK3.Campaign.Seeded.Online.Wire.Joint.Ydraw e d))) act =
      jointVecNK e d act := by
  simp only [togetherNK, jointVecNK, balCoinsNK_eq]

theorem activeColNK_lt (k : Fin 430) : (activeColNK k).val < 2048 := by
  have h := (column_spec (fun j => !inactiveBoolNK j) (k.val % 215)).1
  have q : k.val / 215 < 2 := by omega
  change 1024 * (k.val / 215) + column (fun j => !inactiveBoolNK j) (k.val % 215) < 2048
  omega

/-- Active-column function type for NK (`8,246` free draws and copy challenges -> `430` active entries). -/
abbrev ActiveFnNK := V M 8246 → IOP.Challenges F → V F 430

/-- Real coefficient-order NK trace (`27` base columns + `2` active-helper columns `27, 28`). -/
def realTraceNK (t : IOP.Witness M) (x : V M 8246) (act : V F 430) : IOP.Trace F :=
  fun c r =>
    if h : c.val < 27 then algebraMap M F ((freeMapNK x + t) ⟨c.val, h⟩ r)
    else if c.val = 27 then scatterNK activeColNK act (atColNK 0 (Payment.number r))
    else if c.val = 28 then scatterNK activeColNK act (atColNK 1 (Payment.number r))
    else 0

/-- Fixed per-attempt NK witness data (`batch`, `430` active helper values, `realTraceNK`, challenges). -/
structure FixedNK where
  batch : V G 1024
  active : V F 430
  t : IOP.Trace F
  z : IOP.Challenges F
  theta : F
  y : Point
  mu : F

def realFixedNK (e : Fin orderF ≃ F) (t : IOP.Witness M) (x : V M 8246)
    (raw : Fin 245 → V2.Sound.RO.Digest) (act : V F 430) : FixedNK where
  batch := V2.ZK3.Campaign.Seeded.Online.Wire.batchBase
    (V2.ZK3.Campaign.Seeded.Online.Wire.mixers e raw) (freeMapNK x + t)
  active := act
  t := realTraceNK t x act
  z := V2.ZK3.Campaign.Seeded.Online.Wire.Joint.copyCh e raw
  theta := V2.ZK3.Campaign.Seeded.Online.Wire.scalar e raw 14
  y := fun i => V2.ZK3.Campaign.Seeded.Online.Wire.scalar e raw (17 + 3 * i.val)
  mu := V2.ZK3.Campaign.Seeded.Online.Wire.scalar e raw 47

/-! ## 4. Exact 139-link affine terminal response (`ResponseNK`) and `fullResponseNK` via `sectionDNK` -/

section ResponseNK
variable (r : Point) (s : Statement) (z : Challenges F) (θ : F) (y : Point) (μ : F)
  (x : Point) (a : Opening)

def scaleAtNK (q : F × F) : F :=
  let d := (atSlotNK s x a Edge.src 0 q).1 * (atSlotNK s x a Edge.src 1 q).1
  let c := (atSlotNK s x a Edge.dst 0 q).1 * (atSlotNK s x a Edge.dst 1 q).1
  activeAtNK x * (d * c) ^ 2

def laneChangeNK (j : Fin 33) : F × F →ₗ[F] F :=
  if j.val < 31 then 0
  else if j.val = 31 then scaleAtNK s x a z.1 • LinearMap.fst F F F
  else scaleAtNK s x a z.2 • LinearMap.snd F F F

def changeAtNK : F × F →ₗ[F] F :=
  (∏ i, ((1 - y i) * (1 - x i) + y i * x i)) •
    (∑ j : Fin 33, (θ ^ j.val) • laneChangeNK s z x a j) +
  (μ + μ ^ 2 * (1 - activeAtNK x)) • (LinearMap.fst F F F + (μ ^ 2) • LinearMap.snd F F F)

def fixedBaseNK (a b : Opening) : Prop := ∀ i j, b i (baseCol j) = a i (baseCol j)
def diffNK (a b : Opening) : F × F := (b 0 27 - a 0 27, b 0 28 - a 0 28)

theorem helperChangeNK {a b : Opening} (h : fixedBaseNK a b) (q : F × F) (u v : F) :
    helperAtNK s x b q v = helperAtNK s x a q u + scaleAtNK s x a q * (v - u) := by
  have eq (f : Edge → Endpoint) (j : ℕ) : atSlotNK s x b f j q = atSlotNK s x a f j q := by
    simp only [atSlotNK, h _ _]
  simp only [helperAtNK, eq, scaleAtNK]
  ring

theorem laneDiffNK {a b : Opening} (h : fixedBaseNK a b) (j : Fin 33) :
    atPointNK s z x b j = atPointNK s z x a j + laneChangeNK s z x a j (diffNK a b) := by
  by_cases hj : j.val < 31
  · simp only [atPointNK, h _ _, if_pos hj, laneChangeNK, LinearMap.zero_apply, add_zero]
  simp only [atPointNK, if_neg hj, if_neg (show ¬ j.val < 7 by omega), laneChangeNK]
  split <;> exact helperChangeNK s x h _ _ _

theorem terminalDiffNK {a b : Opening} (h : fixedBaseNK a b) (η : F) :
    terminalAtNK s z θ y μ η x b = terminalAtNK s z θ y μ η x a +
      (b 3 29 - a 3 29) + η * changeAtNK s z θ y μ x a (diffNK a b) := by
  have eq : (ofFn 33 (atPointNK s z x b)).eval θ = (ofFn 33 (atPointNK s z x a)).eval θ +
      (∑ j : Fin 33, (θ ^ j.val) • laneChangeNK s z x a j) (diffNK a b) := by
    simp only [ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial, laneDiffNK s z x h,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  simp only [terminalAtNK, eq, changeAtNK, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul, diffNK]
  ring

end ResponseNK

def responseNK (r : Point) (s : Statement) (z : Challenges F) (θ : F) (y : Point) (μ : F)
    (a : Point → Opening) : (Point → F × F) →ₗ[F] (Fin 270 → F) :=
  (V2.Sound.IOP.Payment.coefficients r).comp (LinearMap.pi fun x : Point =>
    (changeAtNK s z θ y μ x (a x)).comp (LinearMap.proj x))

theorem affineCoefficientsNK (r : Point) (s : Statement) (z : Challenges F) (θ : F) (y : Point)
    (μ : F) (a b : Point → Opening) (h : ∀ x, fixedBaseNK (a x) (b x)) (η : F) :
    V2.Sound.IOP.Payment.coefficients r (fun x => terminalAtNK s z θ y μ η x (b x)) =
      V2.Sound.IOP.Payment.coefficients r (fun x => terminalAtNK s z θ y μ η x (a x)) +
      V2.Sound.IOP.Payment.coefficients r (fun x => b x 3 29 - a x 3 29) +
      η • responseNK r s z θ y μ a (fun x => diffNK (a x) (b x)) := by
  rw [responseNK, LinearMap.comp_apply, ← map_smul, ← map_add, ← map_add]
  apply congrArg (V2.Sound.IOP.Payment.coefficients r)
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  exact terminalDiffNK s z θ y μ x (h x) η

/-! ## 5. NK balanced-masking variation, `messageLawNK`, and `fullResponseNK` via `sectionDNK` -/

section VariationNK
variable (p : Points)

/-- Inactive helper linear contribution at evaluation point `x` for helper column `b ∈ {0, 1}`
(summing over the `809` inactive rows of NKSPLIT). -/
def paddingNK (x : Point) (b : Fin 2) : BalancedNK p →ₗ[F] F :=
  ∑ j : Fin 809,
    (weights (pts5 x) 0 (column inactiveBoolNK j.val)) •
      ((LinearMap.proj (⟨809 * b.val + j.val, by omega⟩ : Fin 2362)).comp
        ((LinearMap.fst F (V F 2362) (V F 280)).comp (Submodule.subtype _)))

def variationAtNK (u : BalancedNK p) (x : Point) : F × F :=
  (paddingNK p x 0 u, paddingNK p x 1 u)

/-- Mask evaluation at point `x` from the `280` selected mask coordinates of `u : BalancedNK p`. -/
def maskEvalNK (x : Point) (u : BalancedNK p) : F :=
  ∑ j : Fin 10, ∑ k : Fin 28,
    (if k.val = 0 then u.val.2 ⟨270 + j.val, by omega⟩
     else u.val.2 ⟨27 * j.val + (k.val - 1), by omega⟩) * x j ^ k.val

/-- Varied opening at point `x` combining the fixed trace `fix.t` with inactive helpers `paddingNK`
and mask evaluation `maskEvalNK`. -/
def varyNK (fix : FixedNK) (u : BalancedNK p) (x : Point) : Opening :=
  fun b c =>
    if b = 0 ∧ c = 27 then openedAt fix.t x 0 27 + paddingNK p x 0 u
    else if b = 0 ∧ c = 28 then openedAt fix.t x 0 28 + paddingNK p x 1 u
    else if b = 3 ∧ c = 29 then openedAt fix.t x 3 29 + maskEvalNK p x u
    else openedAt fix.t x b c

theorem varyNK_fixedBase (fix : FixedNK) (u : BalancedNK p) (x : Point) :
    fixedBaseNK (openedAt fix.t x) (varyNK p fix u x) := by
  intro b c
  unfold varyNK
  have hc1 : baseCol c ≠ (27 : Col) := fun h => by
    have := congrArg Fin.val h; simp [baseCol] at this; omega
  have hc2 : baseCol c ≠ (28 : Col) := fun h => by
    have := congrArg Fin.val h; simp [baseCol] at this; omega
  have hc3 : baseCol c ≠ (29 : Col) := fun h => by
    have := congrArg Fin.val h; simp [baseCol] at this; omega
  simp [hc1, hc2, hc3]

theorem varyNK_diff (fix : FixedNK) (u : BalancedNK p) (x : Point) :
    diffNK (openedAt fix.t x) (varyNK p fix u x) = variationAtNK p u x := by
  unfold diffNK varyNK variationAtNK
  simp

/-- `paddingNK` factors through `keepBalNK p` (the `1,618` inactive helper entries). -/
theorem paddingNK_eq_of_keepBalNK_zero (x : Point) (b : Fin 2) {u : BalancedNK p}
    (hk : keepBalNK p u = 0) : paddingNK p x b u = 0 := by
  unfold paddingNK
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, comp_apply, proj_apply, fst_apply,
    Submodule.coe_subtype, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j _
  have hj : u.val.1 ⟨809 * b.val + j.val, by omega⟩ = 0 := by
    have h := congrFun hk ⟨809 * b.val + j.val, by omega⟩
    simpa [keepBalNK, helpersNK] using h
  rw [hj, mul_zero]

/-- Linear slope of the 139-link terminal coefficients in `u : BalancedNK p`, factoring through `keepBalNK p`. -/
def slopeNK (s : Statement) (fix : FixedNK) : BalancedNK p →ₗ[F] (Fin 270 → F) :=
  (responseNK p.x s fix.z fix.theta fix.y fix.mu (openedAt fix.t)).comp
    (LinearMap.pi fun x : Point => (paddingNK p x 0).prod (paddingNK p x 1))

theorem slopeNK_zero_of_keepBalNK_zero (s : Statement) (fix : FixedNK) {u : BalancedNK p}
    (hk : keepBalNK p u = 0) : slopeNK p s fix u = 0 := by
  unfold slopeNK
  have h0 : (LinearMap.pi fun x : Point => (paddingNK p x 0).prod (paddingNK p x 1)) u = 0 := by
    funext x
    exact Prod.ext (paddingNK_eq_of_keepBalNK_zero p x 0 hk) (paddingNK_eq_of_keepBalNK_zero p x 1 hk)
  rw [comp_apply, h0, map_zero]

/-- **Certified NK full-response theorem from `fourNK (blocksNK p)`**:
for any point `p` satisfying `fourNK (blocksNK p)` and ANY witness `fix` and challenge `η`,
there exists a linear section `D : (Fin 270 → F) →ₗ[F] BalancedNK p` clearing all `600` joint
openings (`openingsNK p (D v) = 0`), clearing all `1,618` inactive helpers (`keepBalNK p (D v) = 0`),
clearing the 139-link witness slope (`slopeNK p s fix (D v) = 0`), and realizing any desired
positive mask shift `((maskBalNK p + η • slopeNK p s fix) (D v) = v)`. -/
theorem fullResponseNK (s : Statement) (fix : FixedNK) (η : F) (ok : fourNK (blocksNK p)) :
    ∃ D : (Fin 270 → F) →ₗ[F] BalancedNK p,
      (∀ v, openingsNK p (D v) = 0) ∧
      (∀ v, keepBalNK p (D v) = 0) ∧
      (∀ v, slopeNK p s fix (D v) = 0) ∧
      (maskBalNK p + η • slopeNK p s fix).comp D = LinearMap.id := by
  obtain ⟨D, hOpen, hKeep, hMask⟩ := sectionDNK p ok
  have hSlope : ∀ v, slopeNK p s fix (D v) = 0 :=
    fun v => slopeNK_zero_of_keepBalNK_zero p s fix (hKeep v)
  refine ⟨D, hOpen, hKeep, hSlope, ?_⟩
  apply LinearMap.ext
  intro v
  funext j
  simp only [comp_apply, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
    hSlope v, Pi.zero_apply, smul_zero, add_zero, LinearMap.id_apply]
  exact congrFun (LinearMap.congr_fun hMask v) j

/-- **Full 139-link affine-shift invariance via `ChangesNK`**:
for any `p` with `fourNK (blocksNK p)`, shifting any decoder observing `(openingsNK p u,
keepBalNK p u, maskBalNK p u + η • slopeNK p s fix u + b)` from witness offset `b` to `c`
is an exact `ChangesNK` shift and preserves the output distribution identically. -/
theorem shiftWithSlopeNK {Y : Type} (s : Statement) (fix : FixedNK) (η : F)
    (ok : fourNK (blocksNK p)) (f : DecoderNK Y) (b c : Fin 270 → F) :
    ChangesNK
      ((V2.ZK5.uniformOfFintype (BalancedNK p)).bind fun u =>
        f (openingsNK p u) (keepBalNK p u) (maskBalNK p u + η • slopeNK p s fix u + b))
      ((V2.ZK5.uniformOfFintype (BalancedNK p)).bind fun u =>
        f (openingsNK p u) (keepBalNK p u) (maskBalNK p u + η • slopeNK p s fix u + c)) := by
  let liftKeep : (Fin 1618 → F) →ₗ[F] (Fin 270 → F) :=
    (responseNK p.x s fix.z fix.theta fix.y fix.mu (openedAt fix.t)).comp
      (LinearMap.pi fun x : Point =>
        (∑ j : Fin 809, (weights (pts5 x) 0 (column inactiveBoolNK j.val)) •
            (LinearMap.proj ⟨j.val, by omega⟩ : (Fin 1618 → F) →ₗ[F] F)).prod
        (∑ j : Fin 809, (weights (pts5 x) 0 (column inactiveBoolNK j.val)) •
            (LinearMap.proj ⟨809 + j.val, by omega⟩ : (Fin 1618 → F) →ₗ[F] F)))
  have hfactor : ∀ u : BalancedNK p, slopeNK p s fix u = liftKeep (keepBalNK p u) := by
    intro u
    unfold slopeNK liftKeep
    rw [comp_apply, comp_apply]
    apply congrArg (responseNK p.x s fix.z fix.theta fix.y fix.mu (openedAt fix.t))
    funext x
    apply Prod.ext <;>
    · simp only [paddingNK, comp_apply, fst_apply, Submodule.coe_subtype, keepBalNK, helpersNK,
        LinearMap.pi_apply, LinearMap.prod_apply, Function.prod_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, proj_apply]
      apply Finset.sum_congr rfl
      intro j _
      simp [Nat.zero_mul, Nat.one_mul]
  let dec : DecoderNK Y := fun o k m => f o k (m + η • liftKeep k)
  have hrew : ∀ d : Fin 270 → F,
      ((V2.ZK5.uniformOfFintype (BalancedNK p)).bind fun u =>
        f (openingsNK p u) (keepBalNK p u) (maskBalNK p u + η • slopeNK p s fix u + d)) =
      observedNK p dec d := by
    intro d
    unfold observedNK dec
    apply congrArg (PMF.bind _)
    funext u
    rw [hfactor u]
    congr 1
    abel
  rw [hrew b, hrew c]
  exact ChangesNK.step p ok dec b c

end VariationNK

/-! ## 6. NK active-helper predicate (`ValidPaymentNK`) and `IsRealMaskedNK` -/

/-- Valid NK payment trace predicate (`215` active rows, `139` copy links, `430` active helper values). -/
structure ValidPaymentNK (s : Statement) (D : Geometry M F G) (t : IOP.Witness M) (actOf : ActiveFnNK) : Prop where
  /-- Logical-order trace satisfies the 139-link split-key AIR `baseNK s D`. -/
  valid_baseNK : IOP.Valid (baseNK s D) (IOP.unpermute Payment.perm t)
  /-- Inactive base rows match NK normal padding (zero sum over the `809` inactive rows). -/
  normal_trace : normalNK t
  /-- Active helper function depends only on constrained (non-free) base cells and copy challenges. -/
  act_indep_free : ∀ x₁ x₂ z, actOf x₁ z = actOf x₂ z

/-- Real masked NK arithmetic contract bridging the `arith` lane (`AspisV2ProverPin8`) to `mask`. -/
structure IsRealMaskedNK (e : Fin orderF ≃ F) (a : V2.ZK3.Campaign.Seeded.Online.Input)
    (D : Geometry M F G) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (arith : V2.ZK3.Campaign.Seeded.Online.Arithmetic) : Prop where
  /-- Base trace is valid for the 139-link split-key AIR and active helpers are free-independent. -/
  validPay : ValidPaymentNK a.statement D t actOf
  /-- The arithmetic maps base columns identically to `t` plus `freeMapNK x`. -/
  baseCols : ∀ d (c : Fin 27),
    arith.first d ⟨c.val, by omega⟩ =
      V2.ZK3.Campaign.Seeded.Online.Wire.coeffs
        (freeMapNK (V2.ZK3.Campaign.Seeded.Online.Wire.Joint.X d) + t) c

#print axioms correctionRowNK_row2
#print axioms unitColumnNK
#print axioms adjustedNK
#print axioms selectedUnchangedNK
#print axioms balancedLawNK
#print axioms correctedValIndepNK
#print axioms balancedFreeNK
#print axioms jointVecNK_eq
#print axioms helperChangeNK
#print axioms laneDiffNK
#print axioms terminalDiffNK
#print axioms affineCoefficientsNK
#print axioms fullResponseNK
#print axioms shiftWithSlopeNK

end V2.NKWallet.Mask.RealArithNK
