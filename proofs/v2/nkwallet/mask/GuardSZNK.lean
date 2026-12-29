import nkwallet.mask.DegreeNK
import nkwallet.mask.CertLinkNK
import Rank5.Priv.P12.Publication
import Rank5.Priv.P12.Certificates

/-!
# Schwartz-Zippel Rank-Guard Failure Bound for `fourNK` (`V2-PIN-8` / `NKSPLIT`)

Ports `Rank5/Priv/P11/Guard.lean`, `Rank5/Priv/P12/Fibre.lean`, `Rank5/Priv/P12/Publication.lean`,
`Rank5/Pin3/Ranks.lean`, and `Guard12.lean` onto the NKSPLIT 809-inactive-row layout (`fourNK`,
`blocksNK`, `inactiveBoolNK`, `W_NK`, `L_NK`).

Proves:
- `checkNK` and `check12NK`: rank-guard predicates enforcing `fourNK (blocksNK ...)`.
- `scanCostNK`: scan-node miss probability `≤ 188,190 / (2,097,152 - 20)`.
- `failureNK` and `failure12NK`: `chance μ (fun i => checkNK e Domain.node i ≠ .inr (some i)) ≤ Trial.Four.cost`
  (and identically for `check12NK`), discharging the Schwartz-Zippel rank-guard failure bound
  directly from the four certified NKSPLIT minors (`maskMinorNK`, `helperMinorNK`, `directMinorNK`,
  `traceCertNK`).
- `fresh_acceptance_fourNK`: fresh acceptance `> 9,102,557 / 10,000,000` and 8-attempt retry
  exhaustion `< 4,208 / 10^12` for `checkNK` and `check12NK`.
- `TrialsFourNK` & `publishFourNK`: eight-attempt publication bound `≤ publicationNK n r`
  driven by `checkNK` / `check12NK`.
-/

noncomputable section
namespace V2.NKWallet.Mask.GuardSZ

open PMF LinearMap Module MvPolynomial
open V2.Sound V2.Sound.RO
open V2.ZK5 V2.ZK5.Concrete V2.ZK5.Concrete.Dependence V2.ZK5.Concrete.Fibre
open V2.ZK5.Concrete.Fibre.Four V2.ZK5.Honest V2.ZK5.Honest.Trial
open V2.ZK5.StrictRank V2.ZK5.Packed V2.ZK5.Packed.Eval
open V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask.RankUpper V2.NKWallet.Mask.DegreeNK V2.NKWallet.Mask.CertLink
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. NKSPLIT column-span predicate and `checkNK` / `check12NK` guards -/

namespace ColumnsNK
abbrev Obs := Fin 119 → M
variable (p : Points)
def raw (j : ℕ) : Obs := fun i => baseEntry p i.val j
def adjust (j : ℕ) : Obs := raw p j - if inactiveBoolNK j then raw p 1023 else 0
def span := Submodule.span M {x : Obs | ∃ r < 1023, x = adjust p (Concrete.row r)}
def allowed (c : Fin 27) := Submodule.span M {x : Obs | ∃ r < 1023,
  27 - width (r / 16) (r % 16) ≤ c.val ∧ x = adjust p (Concrete.row r)}
def passes : Prop := ∀ c, Module.finrank M (allowed p c) = Module.finrank M (span p)

private theorem common_row_prop :
    ∀ j : Fin 1024, common j.val = true →
      Concrete.row j.val < 1023 ∧
      Concrete.row (Concrete.row j.val) = j.val ∧
      27 - width (Concrete.row j.val / 16) (Concrete.row j.val % 16) = 0 := by
  decide

/-- Full rank (`119`) of `traceMatrixNK p` directly implies `ColumnsNK.passes p`. -/
theorem passes_of_traceRank (p : Points) (hr : (traceMatrixNK p).rank = 119) : passes p := by
  intro c
  have hle : allowed p c ≤ span p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, hlt, _, rfl⟩
    exact Submodule.subset_span ⟨r, hlt, rfl⟩
  have htr : range (traceMatrixNK p).mulVecLin ≤ allowed p c := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hlt : column common k.val < 1024 := (column_spec common k.val).1
    have hmem : common (column common k.val) = true := by
      have hk : k.val < ((List.range 1024).filter common).length := by rw [commonCountNK]; exact k.isLt
      have hget : column common k.val = ((List.range 1024).filter common)[k.val]'hk := by
        unfold column; rw [List.getElem?_eq_getElem hk]; rfl
      rw [hget]
      exact (List.mem_filter.mp (List.getElem_mem hk)).2
    obtain ⟨hrlt, hrinv, hw0⟩ := common_row_prop ⟨column common k.val, hlt⟩ hmem
    dsimp only at hrlt hrinv hw0
    apply Submodule.subset_span
    refine ⟨Concrete.row (column common k.val), hrlt, by rw [hw0]; exact Nat.zero_le _, ?_⟩
    rw [hrinv]
    funext i
    simp only [Matrix.col_apply, traceMatrixNK, adjust, raw, Pi.sub_apply]
    split_ifs <;> rfl
  have h1 : 119 ≤ Module.finrank M (allowed p c) :=
    le_trans (le_of_eq hr.symm) (Submodule.finrank_mono htr)
  have h2 : Module.finrank M (allowed p c) ≤ Module.finrank M (span p) :=
    Submodule.finrank_mono hle
  have h3 : Module.finrank M (span p) ≤ 119 := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (span p)
  omega
end ColumnsNK

section Guards
variable (e : Fin orderF ≃ F) (node : Line₁ → M)
local notation "d" => Trial.model e node
local notation "pt" => (fun i => pointsOf e node (remaining i))
local notation "μ" => uniformOfFintype Pool

def rank12NK (i : Pool) : Prop :=
  ColumnsNK.passes (pt i)

/-- Strict four-minor NKSPLIT rank guard enforcing `fourNK (blocksNK (pt i))` and `ColumnsNK.passes (pt i)`. -/
def checkNK (i : Pool) : Reason ⊕ Option Pool :=
  let t := d i
  if t.circle = none then .inl .circle
  else if t.scan = none then .inr none
  else if StrictRank.basis e i ∧ fourNK (blocksNK (pt i)) then
    if ColumnsNK.passes (pt i) then .inr (some i)
    else .inl .trace
  else .inl .joint

/-- Relaxed (`rank12NK`) NKSPLIT rank guard enforcing `fourNK (blocksNK (pt i))` and `ColumnsNK.passes (pt i)`. -/
def check12NK (i : Pool) : Reason ⊕ Option Pool :=
  let t := d i
  if t.circle = none then .inl .circle
  else if t.scan = none then .inr none
  else if StrictRank.basis e i ∧ fourNK (blocksNK (pt i)) then
    if rank12NK e node i then .inr (some i)
    else .inl .trace
  else .inl .joint

attribute [local irreducible] blocksNK pointsOf StrictRank.basis fourNK

theorem publishesNK (i j : Pool) :
    checkNK e node i = .inr (some j) ↔
      ((d i).circle ≠ none ∧ (d i).scan ≠ none ∧
        ColumnsNK.passes (pt i) ∧ (blocksNK (pt i)).Pass) ∧
      StrictRank.basis e i ∧ fourNK (blocksNK (pt i)) ∧ i = j := by
  have old (h : fourNK (blocksNK (pt i))) : (blocksNK (pt i)).Pass :=
    joint_of_fourNK (pt i) h
  simp only [checkNK]
  split_ifs <;> simp <;> tauto

theorem publishes12NK (i j : Pool) :
    check12NK e node i = .inr (some j) ↔
      ((d i).circle ≠ none ∧ (d i).scan ≠ none ∧
        ColumnsNK.passes (pt i) ∧ (blocksNK (pt i)).Pass) ∧
      StrictRank.basis e i ∧ fourNK (blocksNK (pt i)) ∧ i = j :=
  publishesNK e node i j

theorem inclusion12NK (i : Pool) (h : checkNK e node i = .inr (some i)) :
    check12NK e node i = .inr (some i) := by
  obtain ⟨⟨c, s, r, j⟩, b, f, _⟩ := (publishesNK e node i i).mp h
  exact (publishes12NK e node i i).mpr ⟨⟨c, s, r, j⟩, b, f, rfl⟩

theorem failure12NK_le (ν : PMF Pool) :
    chance ν (fun i => check12NK e node i ≠ .inr (some i)) ≤
      chance ν (fun i => checkNK e node i ≠ .inr (some i)) := by
  unfold chance avg
  apply Finset.sum_le_sum
  intro i _
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases h : checkNK e node i = .inr (some i)
  · simp [h, inclusion12NK e node i h]
  · simp [h]; split <;> norm_num

end Guards

/-! ## 2. Publication from the four NKSPLIT minors -/

section PublicationOfMinors
variable (e : Fin orderF ≃ F) (node : Line₁ → M) (i : Pool)
local notation "a" => Trial.model e node i
local notation "pt" => pointsOf e node (remaining i)

attribute [local irreducible] freeMap Concrete.full Concrete.blocks pointsOf

theorem publicationNK_of_minors
    (hc : (a).circle ≠ none) (hs : (a).scan ≠ none)
    (ok : StrictRank.basis e i)
    (tr : Minor (traceMatrixNK pt) 119)
    (h : Minor (helperMatrixNK pt) 209)
    (d : Minor (maskW_NK pt) 91)
    (m : Minor (directMatrixNK pt) 319) :
    checkNK e node i = .inr (some i) := by
  have b := helperPairOnto e node i ok
  have htr : (traceMatrixNK pt).rank = 119 := (exactRanksNK pt tr h d).1
  have hcols : ColumnsNK.passes pt := ColumnsNK.passes_of_traceRank pt htr
  have hfour := enoughNK pt b (lower _ h) (lower _ d) m
  exact (publishesNK e node i i).mpr
    ⟨⟨hc, hs, hcols, joint_of_fourNK pt hfour⟩, ok, hfour, rfl⟩

end PublicationOfMinors

/-! ## 3. Scan-node Schwartz-Zippel cost and main `failureNK` / `failure12NK` theorems -/

section SchwartzZippel
variable (e : Fin orderF ≃ F)
local notation "μ" => uniformOfFintype Pool
local notation "a" => Trial.model e Domain.node
local notation "pt" => (fun i => pointsOf e Domain.node (remaining i))

def missScanNK (i : Pool) : Prop :=
  (a i).scan ≠ none ∧ allFourNK (fixedPoints e i) ∧ ¬ allFourNK (pt i)

theorem scanCostNK : chance μ (missScanNK e) ≤ (188190 / (2097152 - 20) : ℚ) := by
  apply Four.varying _ 188190
  intro y
  by_cases ex : ∃ v, missScanNK e (Lines.apart.symm (v, y))
  · obtain ⟨v, hv⟩ := ex
    obtain ⟨f, nz, deg, test⟩ := testNodesNK _ fixedNodes hv.2.1
    refine ⟨f, nz, deg, ?_⟩
    intro w hw
    by_contra ne
    let i := Lines.apart.symm (w, y)
    have someSet : chooseSet i.1.2 ≠ none := hw.1
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp someSet
    obtain ⟨π, hπ⟩ := Lines.reorder e i q hq
    have alive := test (Lines.values w) ne
    rw [replaceScan e y v w] at alive
    have eq : Lines.values w = (pt i).node ∘ π := funext hπ
    rw [eq] at alive
    exact hw.2.2 (reorderNK (pt i) π alive)
  · exact ⟨1, one_ne_zero, by rw [totalDegree_one]; decide,
      fun w hw => (ex ⟨w, hw⟩).elim⟩

/-- Two-minor challenge polynomials for `helperMatrixNK` (`≤ 54,176`) and `maskW_NK` (`≤ 8,192`)
derived directly from the certified NKSPLIT sample-point minors `helperMinorNK` and `maskMinorNK`. -/
theorem twoTestsNK :
    ∃ (u v : MvPolynomial (Fin 18) F),
      u ≠ 0 ∧ u.totalDegree ≤ 8192 ∧
      v ≠ 0 ∧ v.totalDegree ≤ 54176 ∧
      ∀ i, circleOK e i → eval (Sampling.draw e i) u ≠ 0 → eval (Sampling.draw e i) v ≠ 0 →
        Minor (helperMatrixNK (fixedPoints e i)) 209 ∧ Minor (maskW_NK (fixedPoints e i)) 91 := by
  obtain ⟨u, hu, du, eu⟩ := maskPolynomialNK e (.inr test) trivial maskMinorNK
  obtain ⟨v, hv, dv, ev⟩ := helperPolynomialNK e (.inr test) trivial helperMinorNK
  exact ⟨u, v, hu, du, hv, dv, fun i hi h1 h2 => ⟨ev (.inl i) hi h2, eu (.inl i) hi h1⟩⟩

/-- **Schwartz-Zippel rank-guard failure bound for `fourNK` (`checkNK`)**:
proves `chance μ (fun i => checkNK e Domain.node i ≠ .inr (some i)) ≤ (Trial.Four.cost : ℝ)`
directly from the four certified NKSPLIT minors (`maskMinorNK`, `helperMinorNK`, `directMinorNK`,
and `traceCertNK`). -/
theorem failureNK :
    chance μ (fun i => checkNK e Domain.node i ≠ .inr (some i)) ≤ (Trial.Four.cost : ℝ) := by
  have tr : Base.passesTrace := Packed.Eval.tests.1
  obtain ⟨t, ht, dt, et⟩ := Base.tracePolynomial e tr
  obtain ⟨u, v, hu, du, hv, dv, both⟩ := twoTestsNK e
  obtain ⟨w, hw, dw, ew⟩ := directPolynomialNK e dTest directMinorNK
  have hc : 0 ≤ (accepted : ℝ) := by exact_mod_cast accepted_bound.1
  have hb : (0 : ℝ) < (base : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℚ) < 200) base_lower
  have hd : 0 ≤ (Rate.density : ℝ) := by unfold Rate.density; push_cast; positivity
  let T := fun i => eval (Sampling.coords e i) t = 0
  let Z := fun b i => eval (Sampling.draw e i) b = 0
  let H := Helpers.singular μ (helpers e)
  have h₁ := subdivide μ (bad := fun i => Z w i ∨ H i) (fun _ h => h)
    (Lines.rootCost (Sampling.predict18 e) hc w hw dw) (determinant μ (helpers e))
  have h₂ := subdivide μ (bad := fun i => Z v i ∨ Z w i ∨ H i) (fun _ h => h)
    (Lines.rootCost (Sampling.predict18 e) hc v hv dv) h₁
  have h₃ := subdivide μ (bad := fun i => Z u i ∨ Z v i ∨ Z w i ∨ H i) (fun _ h => h)
    (Lines.rootCost (Sampling.predict18 e) hc u hu du) h₂
  have h₄ := subdivide μ (bad := fun i => T i ∨ Z u i ∨ Z v i ∨ Z w i ∨ H i)
    (fun _ h => h) (Lines.rootCost (Sampling.predict65 e) (div_nonneg hd hb.le) t ht dt) h₃
  have h₅ := subdivide μ (bad := fun i => missScanNK e i ∨ T i ∨ Z u i ∨ Z v i ∨ Z w i ∨ H i)
    (fun _ h => h) (scanCostNK e) h₄
  have h₆ := subdivide μ (bad := fun i => (a i).circle = none ∨ (a i).scan = none)
    (fun _ h => h) (circle e a) (scan e a)
  apply le_trans (subdivide μ ?_ h₅ h₆)
  · unfold Trial.Four.cost Rate.trace
    push_cast
    exact le_of_eq (by ring)
  intro i hi
  by_contra hn
  push_neg at hn
  obtain ⟨⟨m, b, c, d, f, o⟩, j, k⟩ := hn
  have htr_fix : Minor (traceMatrixNK (fixedPoints e i)) 119 := by
    rw [traceMatrixNK_eq_b3]; exact et i j b
  have alive : allFourNK (pt i) :=
    by_contra fun no => m ⟨k, ⟨⟨htr_fix, both i j c d⟩, ew i j f⟩, no⟩
  exact hi (publicationNK_of_minors e Domain.node i j k o
    alive.1.1 alive.1.2.1 alive.1.2.2 alive.2)

/-- **Schwartz-Zippel rank-guard failure bound for `check12NK`**:
`chance μ (fun i => check12NK e Domain.node i ≠ .inr (some i)) ≤ (Trial.Four.cost : ℝ)`. -/
theorem failure12NK :
    chance μ (fun i => check12NK e Domain.node i ≠ .inr (some i)) ≤ (Trial.Four.cost : ℝ) :=
  (failure12NK_le e Domain.node μ).trans (failureNK e)

/-- **Fresh honest acceptance for `fourNK` (`checkNK`)**:
single-attempt acceptance strictly above `0.9102557` and 8-attempt retry exhaustion strictly
below `4.208 × 10^-9`, proved directly for the NKSPLIT `fourNK` guard. -/
theorem fresh_acceptance_fourNK :
    9102557 / 10000000 < chance μ (fun i => checkNK e Domain.node i = .inr (some i)) ∧
    yes (retry μ (checkNK e Domain.node) noPublication 8 []) < 4208 / 10 ^ 12 := by
  have up := (Rat.cast_lt (K := ℝ)).mpr Trial.Four.upper
  push_cast at up
  have bound := (failureNK e).trans_lt up
  let g := checkNK e Domain.node
  constructor
  · have comp : chance μ (fun i => g i = .inr (some i)) +
        chance μ (fun i => g i ≠ .inr (some i)) = 1 := by
      unfold chance avg
      rw [← Finset.sum_add_distrib]
      conv_rhs => rw [← mass μ]
      apply Finset.sum_congr rfl
      intro i _
      by_cases he : g i = .inr (some i) <;>
        simp only [he, ne_eq, not_true_eq_false, if_true, if_false, ite_not,
          mul_one, mul_zero, add_zero, zero_add]
    linarith only [comp, bound]
  have r : rejectRate μ g ≤ chance μ (fun i => g i ≠ .inr (some i)) := by
    unfold rejectRate chance avg
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split_ifs <;> first | norm_num; done | skip
    rename_i hy hn
    rw [not_ne_iff.mp hn] at hy
    exact False.elim (Bool.false_ne_true hy)
  have s : chance μ (fun i => g i = .inr none) ≤ (Rate.scan : ℝ) := by
    have early (i : Pool) (h : g i = .inr none) : (a i).scan = none := by
      simp only [g, checkNK] at h
      split_ifs at h <;> first | assumption | cases h
    apply le_trans _ (scan e a)
    unfold chance avg
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split_ifs <;> first | norm_num; done | exact absurd (early _ (by assumption)) (by assumption)
  have tiny : (Rate.scan : ℝ) ≤ 1 / 2 ^ 70 := by
    unfold Rate.scan
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  exact lt_of_le_of_lt (allErrors μ g 8 [] (by norm_num) (by norm_num)
    (by positivity) (r.trans bound.le) (s.trans tiny)) (by norm_num)

/-- Surviving line-node polynomial theorem for the four NKSPLIT rank matrices. -/
theorem survivingNK (p : Points) (h : allFourNK (atNodes p fixedNodes)) :
    ∃ f : Poly, f ≠ 0 ∧ f.totalDegree ≤ 188190 ∧ ∀ x, eval x f ≠ 0 →
      (traceMatrixNK (atNodes p x)).rank = 119 ∧
      (helperMatrixNK (atNodes p x)).rank = 209 ∧
      (maskW_NK (atNodes p x)).rank = 91 ∧
      (directMatrixNK (atNodes p x)).rank = 319 := by
  obtain ⟨f, nz, deg, ok⟩ := testNodesNK p fixedNodes h
  refine ⟨f, nz, deg, fun x hx => ?_⟩
  obtain ⟨⟨t, u, v⟩, w⟩ := ok x hx
  obtain ⟨ra, rb, rc⟩ := exactRanksNK _ t u v
  exact ⟨ra, rb, rc, (dimensionsNK _ rb.ge rc.ge w).1⟩

end SchwartzZippel

/-! ## 4. Eight-attempt `fourNK` trial structure (`TrialsFourNK`) and `publishFourNK` -/

def missFourNK (e : EnumerationNK) (i : PoolNK) : Prop :=
  checkNK e Domain.node i ≠ .inr (some i)

def miss12NK (e : EnumerationNK) (i : PoolNK) : Prop :=
  check12NK e Domain.node i ≠ .inr (some i)

theorem missFourNK_bound (e : EnumerationNK) :
    probPoolNK (missFourNK e) ≤ (V2.ZK3.Honest.Trial.Four.cost : ℝ) := by
  exact failureNK e

theorem miss12NK_bound (e : EnumerationNK) :
    probPoolNK (miss12NK e) ≤ (V2.ZK3.Honest.Trial.Four.cost : ℝ) := by
  exact failure12NK e

/-- Eight-attempt publication trial decomposition driven directly by the `fourNK` rank guard
`check12NK` (rather than the B3 guard). -/
structure TrialsFourNK (T : Type) [Fintype T] [Nonempty T] (n r : ℕ)
    (e : EnumerationNK) (bad : T → Prop) where
  fixed : T → Prop
  reach : Fin n → ℕ → T → Prop
  pool : Fin n → Fin 8 → T → PoolNK
  hit : Fin n → Fin 8 → T → Prop
  cover : ∀ t, bad t → fixed t ∨ ∃ j i, hit j i t
  fixedCost : V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) fixed ≤
    (((n : ℝ) * V2.ZK3.Pin3.reads drawsNK) ^ 2 + 126 * n * r) / (radix : ℝ)
  fresh : ∀ j (i : Fin 8) (E : PoolNK → Prop),
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) (fun t => reach j i.val t ∧ E (pool j i t)) =
      V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) (reach j i.val) * probPoolNK E
  next : ∀ j (i : Fin 8) t, reach j (i.val + 1) t → reach j i.val t ∧ miss12NK e (pool j i t)
  localCost : ∀ j i, V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) (hit j i) ≤
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) (reach j i.val) * (491 * r / (radix : ℝ))

private theorem union_chance_fourNK {T J : Type} [Fintype T] [Fintype J]
    (p : PMF T) (E : J → T → Prop) :
    V2.ZK3.Honest.chance p (fun t => ∃ i, E i t) ≤ ∑ i, V2.ZK3.Honest.chance p (E i) := by
  unfold V2.ZK3.Honest.chance V2.ZK3.avg
  rw [Finset.sum_comm (s := Finset.univ (α := J))]
  apply Finset.sum_le_sum
  intro t _
  have nn (i : J) (_ : i ∈ Finset.univ) :
      0 ≤ (p t).toReal * (if E i t then 1 else 0) :=
    mul_nonneg ENNReal.toReal_nonneg (by split <;> simp)
  dsimp only
  split
  · next h =>
    obtain ⟨i, hi⟩ := h
    simpa only [ite_eq_left hi] using Finset.single_le_sum nn (Finset.mem_univ i)
  · rw [mul_zero]
    exact Finset.sum_nonneg nn

theorem reachesFourNK {T : Type} [Fintype T] [Nonempty T] {n r : ℕ}
    {e : EnumerationNK} {bad : T → Prop} (a : TrialsFourNK T n r e bad)
    (j : Fin n) (i : ℕ) (hi : i < 8) :
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) (a.reach j i) ≤
      (V2.ZK3.Honest.Trial.Four.cost : ℝ) ^ i := by
  let c : ℝ := V2.ZK3.Honest.Trial.Four.cost
  have hc : 0 ≤ c := V2.ZK3.Campaign.Seeded.Online.Wire.Joint.four_cost_nonneg
  have hbound : probPoolNK (miss12NK e) ≤ c := miss12NK_bound e
  induction i with
  | zero =>
    rw [pow_zero, ← V2.ZK3.mass (V2.ZK3.uniformOfFintype T)]
    apply Finset.sum_le_sum
    intro t _
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (by dsimp only; split <;> simp)
  | succ i ih =>
    let k : Fin 8 := ⟨i, by omega⟩
    have lower : 0 ≤ V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) (a.reach j i) := by
      apply Finset.sum_nonneg
      intro t _
      exact mul_nonneg ENNReal.toReal_nonneg (by dsimp only; split <;> simp)
    rw [pow_succ]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hbound lower).trans
      (mul_le_mul_of_nonneg_right (ih (by omega)) hc))
    rw [show V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) (a.reach j i) * probPoolNK (miss12NK e) = _
      from (a.fresh j k (miss12NK e)).symm]
    apply Finset.sum_le_sum
    intro t _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split
    · next h => exact le_of_eq (ite_eq_left (a.next j k t h)).symm
    · split <;> simp

theorem publishFourNK {T : Type} [Fintype T] [Nonempty T] {n r : ℕ}
    {e : EnumerationNK} {bad : T → Prop} (a : TrialsFourNK T n r e bad) :
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) bad ≤ publicationNK n r := by
  have per (j : Fin n) :
      V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype T) (fun t => ∃ i, a.hit j i t) ≤
        retryGeomNK * (491 * r / (radix : ℝ)) := by
    apply (union_chance_fourNK (V2.ZK3.uniformOfFintype T) (a.hit j)).trans
    unfold retryGeomNK
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (a.localCost j i).trans
      (mul_le_mul_of_nonneg_right (reachesFourNK a j i.val i.isLt) (by positivity))
  have both := (union_chance_fourNK (V2.ZK3.uniformOfFintype T) (fun j t => ∃ i, a.hit j i t)).trans
    (Finset.sum_le_sum fun j _ => per j)
  apply (V2.ZK3.Honest.subdivide (V2.ZK3.uniformOfFintype T) a.cover a.fixedCost both).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold publicationNK
  apply le_of_eq
  ring

#print axioms publishesNK
#print axioms publishes12NK
#print axioms scanCostNK
#print axioms failureNK
#print axioms failure12NK
#print axioms fresh_acceptance_fourNK
#print axioms survivingNK
#print axioms publishFourNK

end V2.NKWallet.Mask.GuardSZ
