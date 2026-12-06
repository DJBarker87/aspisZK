import GuardChartPivotTie
import Mathlib.GroupTheory.Index

/-! The early 16-column trace guard against the 112-coordinate trace guard (spec14).

Code (pinned prover.rs, commit 881b95545d0): `trace_guard_early16` (prover.rs:1650-1660) builds the
guard raw array from weight kinds 1..4 only (`guard_weight_columns(&raw,&w,5)`), that is the
first 16 coordinates: three claim evaluations and the extra value, four limbs each.  Kinds 5 and 6
(the terminal-point values) and the 88 query columns are absent, and the dummy terminal point
`z = (0,0)` is therefore never read.  `trace_guard` (prover.rs:1641-1646) fills the SAME kinds 1..4
at the same coordinates (kinds 1..6, `guard_weight_columns(..,7)`, and then 88 query columns) and
runs the same `guard_covered`.  `guard_covered` (prover.rs:1751-1766) accepts iff for every lane
the lane rank equals the private rank (or the lane rank is `n`, which forces the private rank `n`).

This file states, over a field and generic rows, that the width-`N` guard implies the width-`n`
guard on the leading `n` coordinates, with the lane's supports inside the private supports
(`S ⊆ S'`, `A ⊆ A'`, `S'` and `A'` disjoint): the early guard is then implied by the 112-coordinate
statement, so it can only refuse an attempt that `trace_guard` would also refuse.  It also states
the `n = 16` instance `EarlyTraceGuard` itself, its matrix form, and its consumer: uniformity of
the early marginal.  Source helper statements only; nothing here is attached to the code. -/
noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
namespace PTOP.GuardChartPivot

section EarlyGuard
variable {K : Type*} [Field K] {R : Type*} [DecidableEq R]

/-- Lane support inside private support: the lane's carrier is a subspace of the private carrier. -/
theorem carrierF_mono {S S' A A' : Finset R} (hS : S ⊆ S') (hA : A ⊆ A') (hdisj : Disjoint S' A') :
    carrierF (K := K) S A ≤ carrierF (K := K) S' A' := by
  intro m hm
  obtain ⟨hm0, hm1⟩ := hm
  refine ⟨fun r hrS' hrA' => hm0 r (fun h => hrS' (hS h)) (fun h => hrA' (hA h)), ?_⟩
  rw [← hm1]
  symm
  apply Finset.sum_subset hS
  intro r hr hrS
  apply hm0 r hrS
  intro hrA
  exact Finset.disjoint_left.mp hdisj hr (hA hrA)

variable {C : Type*} [Fintype C]

theorem functionalsF_inclusion {S S' A A' : Finset R} (hS : S ⊆ S') (hA : A ⊆ A')
    (hdisj : Disjoint S' A') (raw : R → C → K) (m : carrierF (K := K) S A) :
    functionalsF S' A' raw (Submodule.inclusion (carrierF_mono hS hA hdisj) m) =
      functionalsF S A raw m := by
  funext k
  show ∑ r ∈ S' ∪ A', raw r k * m.1 r = ∑ r ∈ S ∪ A, raw r k * m.1 r
  symm
  apply Finset.sum_subset (Finset.union_subset_union hS hA)
  intro r hr hn
  have h0 : m.1 r = 0 :=
    m.2.1 r (fun h => hn (Finset.mem_union_left _ h)) (fun h => hn (Finset.mem_union_right _ h))
  rw [h0, mul_zero]

theorem range_functionalsF_mono {S S' A A' : Finset R} (hS : S ⊆ S') (hA : A ⊆ A')
    (hdisj : Disjoint S' A') (raw : R → C → K) :
    LinearMap.range (functionalsF S A raw) ≤ LinearMap.range (functionalsF S' A' raw) := by
  rintro y ⟨m, rfl⟩
  exact ⟨Submodule.inclusion (carrierF_mono hS hA hdisj) m, functionalsF_inclusion hS hA hdisj raw m⟩

/-- Reading only the leading `n` coordinates is the projection `funLeft castLE` of the full read. -/
theorem functionalsF_proj {N n : ℕ} (h : n ≤ N) (S A : Finset R) (raw : R → Fin N → K) :
    functionalsF S A (fun r (k : Fin n) => raw r (Fin.castLE h k)) =
      (LinearMap.funLeft K K (Fin.castLE h)).comp (functionalsF S A raw) := by
  apply LinearMap.ext
  intro m
  funext k
  rfl

/-- The width-`N` rank equality gives equality of ranges, hence of the leading-`n` ranges. -/
theorem early_range_eq {N n : ℕ} (h : n ≤ N) {S S' A A' : Finset R} (hS : S ⊆ S') (hA : A ⊆ A')
    (hdisj : Disjoint S' A') (raw : R → Fin N → K)
    (hfull : Module.finrank K (LinearMap.range (functionalsF S A raw)) =
      Module.finrank K (LinearMap.range (functionalsF S' A' raw))) :
    LinearMap.range (functionalsF S A (fun r (k : Fin n) => raw r (Fin.castLE h k))) =
      LinearMap.range (functionalsF S' A' (fun r (k : Fin n) => raw r (Fin.castLE h k))) := by
  have heq : LinearMap.range (functionalsF S A raw) = LinearMap.range (functionalsF S' A' raw) :=
    Submodule.eq_of_le_of_finrank_eq (range_functionalsF_mono hS hA hdisj raw) hfull
  rw [functionalsF_proj h S A raw, functionalsF_proj h S' A' raw, LinearMap.range_comp,
    LinearMap.range_comp, heq]

/-- The `n = 16` instance (with `N = 112` in the code): lane rank = private rank on the leading
`n` coordinates, in chart-free form (ranks of the carriers' functionals). -/
def EarlyTraceGuard {N : ℕ} (n : ℕ) (h : n ≤ N) (S S' A A' : Finset R) (raw : R → Fin N → K) :
    Prop :=
  Module.finrank K (LinearMap.range
      (functionalsF S A (fun r (k : Fin n) => raw r (Fin.castLE h k)))) =
    Module.finrank K (LinearMap.range
      (functionalsF S' A' (fun r (k : Fin n) => raw r (Fin.castLE h k))))

/-- (2) The full-width guard implies the early guard (for every `n ≤ N`, in particular 16 ≤ 112). -/
theorem early_guard_of_full_guard {N n : ℕ} (h : n ≤ N) {S S' A A' : Finset R} (hS : S ⊆ S')
    (hA : A ⊆ A') (hdisj : Disjoint S' A') (raw : R → Fin N → K)
    (hfull : EarlyTraceGuard N le_rfl S S' A A' raw) : EarlyTraceGuard n h S S' A A' raw := by
  have h1 : (fun r (k : Fin N) => raw r (Fin.castLE (le_refl N) k)) = raw := by
    funext r k; rfl
  unfold EarlyTraceGuard at hfull ⊢
  rw [h1] at hfull
  rw [early_range_eq h hS hA hdisj raw hfull]

/-- Matrix form: with the dependent row `d` in the lane's support, the full-width chart-matrix ranks
equal implies the leading-`n` chart-matrix ranks equal (code: `guard_private_rank`, chart row 1023). -/
theorem early_matrix_guard_of_full {N n : ℕ} (h : n ≤ N) {S S' A A' : Finset R} (hS : S ⊆ S')
    (hA : A ⊆ A') (hdisj : Disjoint S' A') (d : R) (hd : d ∈ S) (raw : R → Fin N → K)
    (hfull : (chartMatrixF raw S A d).rank = (chartMatrixF raw S' A' d).rank) :
    (chartMatrixF (fun r (k : Fin n) => raw r (Fin.castLE h k)) S A d).rank =
      (chartMatrixF (fun r (k : Fin n) => raw r (Fin.castLE h k)) S' A' d).rank := by
  have hdl : Disjoint S A := Finset.disjoint_of_subset_left hS (Finset.disjoint_of_subset_right hA hdisj)
  rw [← chart_rank_free S A hdl d hd, ← chart_rank_free S' A' hdisj d (hS hd)]
  rw [← chart_rank_free S A hdl d hd, ← chart_rank_free S' A' hdisj d (hS hd)] at hfull
  exact early_guard_of_full_guard h hS hA hdisj raw hfull

/-- The code's acceptance for one lane at width `n`: lane rank `n` or lane rank = private rank. -/
def LaneAccept (n rl rp : ℕ) : Prop := rl = n ∨ rl = rp

theorem laneAccept_iff (n rl rp : ℕ) (h1 : rl ≤ rp) (h2 : rp ≤ n) :
    LaneAccept n rl rp ↔ rl = rp := by
  unfold LaneAccept
  constructor
  · rintro (h | h) <;> omega
  · exact Or.inr

theorem finrank_range_le_width {n : ℕ} {S A : Finset R} (raw : R → Fin n → K) :
    Module.finrank K (LinearMap.range (functionalsF S A raw)) ≤ n := by
  have := Submodule.finrank_le (LinearMap.range (functionalsF (K := K) S A raw))
  simpa using this

/-- The code's per-lane acceptance at width `N` implies its acceptance at width `n`. -/
theorem laneAccept_early_of_full {N n : ℕ} (h : n ≤ N) {S S' A A' : Finset R} (hS : S ⊆ S')
    (hA : A ⊆ A') (hdisj : Disjoint S' A') (raw : R → Fin N → K)
    (hacc : LaneAccept N
      (Module.finrank K (LinearMap.range (functionalsF S A raw)))
      (Module.finrank K (LinearMap.range (functionalsF S' A' raw)))) :
    LaneAccept n
      (Module.finrank K (LinearMap.range
        (functionalsF S A (fun r (k : Fin n) => raw r (Fin.castLE h k)))))
      (Module.finrank K (LinearMap.range
        (functionalsF S' A' (fun r (k : Fin n) => raw r (Fin.castLE h k))))) := by
  have hle := Submodule.finrank_mono (range_functionalsF_mono hS hA hdisj raw)
  have hw := finrank_range_le_width (K := K) (S := S') (A := A') raw
  have heq := (laneAccept_iff N _ _ hle hw).mp hacc
  have := early_guard_of_full_guard h hS hA hdisj raw (by simpa [EarlyTraceGuard] using heq)
  exact Or.inr this

/-- Full-width surjectivity (the 112-coordinate onto statement) gives early surjectivity. -/
theorem early_surjective_of_full {N n : ℕ} (h : n ≤ N) (S A : Finset R) (raw : R → Fin N → K)
    (hsurj : Function.Surjective (functionalsF S A raw)) :
    Function.Surjective (functionalsF S A (fun r (k : Fin n) => raw r (Fin.castLE h k))) := by
  rw [functionalsF_proj h S A raw]
  exact (LinearMap.funLeft_surjective_of_injective K K (Fin.castLE h)
    (Fin.castLE_injective h)).comp hsurj

/-- Consumer of `EarlyTraceGuard`: if the lane's carrier is drawn uniformly (finite field), the
leading-`n` marginal is uniform on the private carrier's leading-`n` image (all fibres over that
image have equal size). -/
theorem early_marginal_uniform [Fintype K] [DecidableEq K] {N n : ℕ} (h : n ≤ N)
    {S S' A A' : Finset R} [Fintype (carrierF (K := K) S A)] (raw : R → Fin N → K)
    (hguard : EarlyTraceGuard n h S S' A A' raw) (hS : S ⊆ S') (hA : A ⊆ A')
    (hdisj : Disjoint S' A') (y z : Fin n → K)
    (hy : y ∈ LinearMap.range
      (functionalsF S' A' (fun r (k : Fin n) => raw r (Fin.castLE h k))))
    (hz : z ∈ LinearMap.range
      (functionalsF S' A' (fun r (k : Fin n) => raw r (Fin.castLE h k)))) :
    (Finset.univ.filter fun m : carrierF (K := K) S A =>
        functionalsF S A (fun r (k : Fin n) => raw r (Fin.castLE h k)) m = y).card =
      (Finset.univ.filter fun m : carrierF (K := K) S A =>
        functionalsF S A (fun r (k : Fin n) => raw r (Fin.castLE h k)) m = z).card := by
  have hle := range_functionalsF_mono hS hA hdisj (fun r (k : Fin n) => raw r (Fin.castLE h k))
  have heq := Submodule.eq_of_le_of_finrank_eq hle hguard
  rw [← heq] at hy hz
  exact AddMonoidHom.card_fiber_eq_of_mem_range
    (functionalsF S A (fun r (k : Fin n) => raw r (Fin.castLE h k)))
    (LinearMap.mem_range.mp hy) (LinearMap.mem_range.mp hz)

end EarlyGuard
end PTOP.GuardChartPivot
#print axioms PTOP.GuardChartPivot.carrierF_mono
#print axioms PTOP.GuardChartPivot.early_range_eq
#print axioms PTOP.GuardChartPivot.early_guard_of_full_guard
#print axioms PTOP.GuardChartPivot.early_matrix_guard_of_full
#print axioms PTOP.GuardChartPivot.laneAccept_iff
#print axioms PTOP.GuardChartPivot.laneAccept_early_of_full
#print axioms PTOP.GuardChartPivot.early_surjective_of_full
#print axioms PTOP.GuardChartPivot.early_marginal_uniform
