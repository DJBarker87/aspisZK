import extract10.Figures

/-!
# Adversarial referee probe for `EXTRACT10.md`

Checks the exact mathematical scope of `Pre`, `PRF`, `uniform_le`, `Machine`,
`overhead`, repeated-query charging, the PIN-5 owner derivation, and the
`M = 162` / `M = 163` threshold under `V2Model.Extract10`.
-/
noncomputable section
namespace V2Model.Extract10Ref
open V2Model.Extract10 V2.Redirect2 V2.Cost V2Model.B3 V2Model.B3.Joint3 V2Model.B3.Together
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option exponentiation.threshold 768

/-- `owner` depends only on the ten-word key (domain `0x41530001`, length `10`)
with no account index, salt, or deployment domain separation. -/
theorem probe_owner_no_account_separation {h : ℕ} (x : Keys h) (i j : Fin h)
    (heq : x i = x j) :
    (family (x i)).1 = (family (x j)).1 ∧
    owner (x i) = fun idx =>
      V2.ZK.P15.blockState
        (fun l => if l = 14 then 0x41530001 else if l = 15 then 10 else 0)
        (fun l => if hl : l < 10 then x i ⟨l, hl⟩ else 0) 11 idx.val :=
  ⟨congrArg (fun k => (family k).1) heq, rfl⟩

/-- `uniform_le` is strictly loose in general when `H` is not bijective:
for `H = const 0` on `Fin 2`, uniform success is `1/2` while `Pre` success is `1`. -/
theorem probe_uniform_le_strict_nonbijective :
    let H : Fin 2 → Fin 2 := fun _ => 0
    let f : Fin 2 × Unit → Fin 2 := fun _ => 0
    avg (fun u : Fin 2 × Unit => bit (H (f u) = u.1)) = (1 : ℝ) / 2 ∧
    avg (fun u : Fin 2 × Unit => bit (H (f (H u.1, u.2)) = H u.1)) = 1 ∧
    avg (fun u : Fin 2 × Unit => bit (H (f u) = u.1)) <
      avg (fun u : Fin 2 × Unit => bit (H (f (H u.1, u.2)) = H u.1)) := by
  have h1 : avg (fun u : Fin 2 × Unit => bit ((0 : Fin 2) = u.1)) = (1 : ℝ) / 2 := by
    simp [avg, bit, Fintype.sum_prod_type]
  have h2 : avg (fun _ : Fin 2 × Unit => bit ((0 : Fin 2) = 0)) = 1 := by
    simp [avg, bit]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- Multi-target factor `h` is genuinely attained on a toy identity map with
`h = 2` distinct targets in `Fin 4`: testing against `{0, 1}` doubles the
hit probability compared with a single uniform target. -/
theorem probe_multitarget_factor_toy :
    let single := avg (fun y : Fin 4 => bit ((0 : Fin 4) = y ∨ (1 : Fin 4) = y))
    let two_tgt := avg (fun x : Fin 2 × Fin 4 => bit ((0 : Fin 4) = x.2))
    avg (fun y : Fin 4 => bit ((0 : Fin 4) = y)) = (1 : ℝ) / 4 ∧
    single = (1 : ℝ) / 2 ∧
    single = 2 * two_tgt := by
  have h0 : avg (fun y : Fin 4 => bit ((0 : Fin 4) = y)) = (1 : ℝ) / 4 := by
    simp [avg, bit, Fin.sum_univ_four]
  have h1 : avg (fun y : Fin 4 => bit ((0 : Fin 4) = y ∨ (1 : Fin 4) = y)) = (1 : ℝ) / 2 := by
    simp [avg, bit, Fin.sum_univ_four]
    norm_num
  have h2 : avg (fun x : Fin 2 × Fin 4 => bit ((0 : Fin 4) = x.2)) = (1 : ℝ) / 4 := by
    simp [avg, bit, Fintype.sum_prod_type, Fin.sum_univ_four]
    norm_num
  refine ⟨h0, h1, ?_⟩
  rw [h1, h2]
  norm_num

/-- Repeated identical `.query` instructions are charged in full on every call
(no deduplication or caching in `Extract10.run`). -/
theorem probe_repeated_query_charged_twice {h : ℕ} (p : Fin h → Port) (s : Key) :
    let two : List Step :=
      [⟨1, false, .query 0 1 none⟩, ⟨2, false, .query 0 1 none⟩]
    calls two = 2 ∧
    (run p two (fun _ => 0)).cost.total = 2 * (128 + 1024 + 2) := by
  intro two
  rw [charged, ← paidCalls]
  exact ⟨rfl, rfl⟩

/-- `Step.cost` leaves `fieldAdd`, `fieldMul`, `fieldInv`, and `cmp` at zero,
treats direct and indirect writes identically, and charges `.hash`/`.pk` at
`129` while `Machine.overhead` charges `64` per output candidate (which runs
`owner` inside `pick`) and `16` per `publicKeys` entry. -/
theorem probe_cost_model_fields_and_overhead (dst r : Reg) (op : Op) :
    let c := (⟨dst, false, op⟩ : Step).cost
    c.fieldAdd = 0 ∧ c.fieldMul = 0 ∧ c.fieldInv = 0 ∧ c.cmp = 0 ∧
    (⟨dst, true, op⟩ : Step).cost = c ∧
    (⟨dst, false, .hash r⟩ : Step).cost.total = 129 ∧
    (⟨dst, false, .lit 0⟩ : Step).cost.total = 128 ∧
    Extract10.overhead 1 1 - Extract10.overhead 1 0 = 64 ∧
    Extract10.overhead 1 0 - Extract10.overhead 0 0 = 16 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> decide

/-- `Pre` is only non-vacuous under the work cap: with budget
`272 = 128 + overhead 1 1`, a machine can hardcode one key `x₀` via `.lit x₀`. -/
theorem probe_hardcoded_key_budget :
    let c : Code 1 := ⟨[⟨0, false, .lit 0⟩], fun _ => 0⟩
    bill c.body = 128 ∧ bill c.body + Extract10.overhead 1 1 = 272 := by
  intro c
  rw [← paidCalls]
  exact ⟨rfl, rfl⟩

/-- When `t + 52 < 2^128` and `t + 52 ≤ 2^level`, `searches` + `treeCostLinear`
equals `(8 * t + 87) / 2^level` (confirming `nfBound` is not double-counted in `F`). -/
theorem probe_joint_linear_terms_unsaturated (level t : ℕ)
    (hcap : t + 52 < 2^128) (hfit : ((t + 52 : ℕ) : ℝ) ≤ (2 : ℝ) ^ level) :
    searches (workDesign level) t + treeCostLinear level t =
      (8 * (t : ℝ) + 87) / (2 : ℝ) ^ level := by
  have h1 : cappedWork level (t + 52) = workCurve level (t + 52) := ite_eq_left hcap
  have h2 : cappedWork level (t + 6) = workCurve level (t + 6) := ite_eq_left (by omega)
  have h3 : cappedWork level (t + 3) = workCurve level (t + 3) := ite_eq_left (by omega)
  unfold searches workDesign treeCostLinear
  dsimp only
  rw [h1, h2, h3]
  unfold workCurve
  have mono (a : ℕ) (ha : a ≤ t + 52) : ((a : ℕ) : ℝ) / (2 : ℝ) ^ level ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (Nat.cast_le.mpr ha).trans hfit
  rw [min_eq_right (mono (t + 4) (by omega)),
      min_eq_right (mono (t + 6) (by omega)),
      min_eq_right (mono (t + 52) (by omega)),
      min_eq_right (mono (t + 3) (by omega))]
  push_cast
  ring

/-- Exact integer threshold for `M` in `Extract10.Figures.total`:
`M = 162` still exceeds `Q / 2^128`, while `M = 163` falls strictly below `Q / 2^128`. -/
theorem probe_threshold_162_163 :
    ((2^96 : ℕ) : ℝ) / 2^128 < Extract10.Figures.total 162 ∧
    Extract10.Figures.total 163 < ((2^96 : ℕ) : ℝ) / 2^128 := by
  unfold Extract10.Figures.total combined
  constructor
  · refine lt_of_lt_of_le ?_ (le_add_of_nonneg_left ((sampling_nn _).trans (sampling_le _ _)))
    apply lt_min (by norm_num)
    refine lt_of_lt_of_le ?_ (add_le_add_left (add_le_add_left
      (le_add_of_nonneg_left Extract10.Figures.nonnegative) _) _)
    rw [Extract10.Figures.work.2.1]
    norm_num [ownerLimit, oneLoss, Extract10.overhead, V2.Sound.p, searches, workDesign,
      treeCostLinear, cappedWork, workCurve]
  · refine lt_trans (add_lt_add enclosure.2.2 ((min_le_right _ _).trans_lt
      (add_lt_add_left (add_lt_add_left (add_lt_add_left Extract10.Figures.recovery _) _) _))) ?_
    rw [Extract10.Figures.work.2.1]
    norm_num [ownerLimit, oneLoss, Extract10.overhead, V2.Sound.p, searches, workDesign,
      treeCostLinear, cappedWork, workCurve]

#print axioms probe_owner_no_account_separation
#print axioms probe_uniform_le_strict_nonbijective
#print axioms probe_multitarget_factor_toy
#print axioms probe_repeated_query_charged_twice
#print axioms probe_cost_model_fields_and_overhead
#print axioms probe_hardcoded_key_budget
#print axioms probe_joint_linear_terms_unsaturated
#print axioms probe_threshold_162_163
end V2Model.Extract10Ref
