import EarlyTraceGuard
import Mathlib.Data.Rat.Defs

/-! The early guard does not imply the full guard (spec14).

`EarlyTraceGuard` follows from the full-width guard (`early_guard_of_full_guard`) but not conversely:
over `ℚ`, rows `0` (dependent), `1`, `2`, two coordinates, the lane has free row `1` only and the
private carrier has free rows `1`, `2`.  On the first coordinate both read the whole line; on both
coordinates the private image has dimension 2 and the lane's has dimension 1.  So the early guard
is strictly weaker and can only refuse attempts the full guard would also refuse, never accept one
the full guard refuses. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace PTOP.GuardChartPivot

def earlyToyRaw : Fin 3 → Fin 2 → ℚ := ![![0, 0], ![1, 0], ![0, 1]]

theorem early_not_implies_full :
    EarlyTraceGuard 1 (by norm_num : 1 ≤ 2) ({0} : Finset (Fin 3)) {0} {1} {1, 2} earlyToyRaw ∧
    ¬ EarlyTraceGuard 2 le_rfl ({0} : Finset (Fin 3)) {0} {1} {1, 2} earlyToyRaw := by
  have hS : ({0} : Finset (Fin 3)) ⊆ {0} := Finset.Subset.refl _
  have hA : ({1} : Finset (Fin 3)) ⊆ {1, 2} := by decide
  have hdisj : Disjoint ({0} : Finset (Fin 3)) {1, 2} := by decide
  constructor
  · -- both ranges are everything on the first coordinate
    have top : ∀ (A : Finset (Fin 3)), (1 : Fin 3) ∈ A → (0 : Fin 3) ∉ A →
        LinearMap.range (functionalsF (K := ℚ) ({0} : Finset (Fin 3)) A
          (fun r (k : Fin 1) => earlyToyRaw r (Fin.castLE (by norm_num : 1 ≤ 2) k))) = ⊤ := by
      intro A h1 h0
      rw [LinearMap.range_eq_top]
      intro y
      refine ⟨⟨fun r => if r = 1 then y 0 else 0, fun r hrS hrA => ?_, ?_⟩, ?_⟩
      · have : r ≠ 1 := fun h => hrA (h ▸ h1)
        simp [this]
      · simp
      · funext k
        have hk : k = 0 := Subsingleton.elim _ _
        subst hk
        have hu : ({0} : Finset (Fin 3)) ∪ A = insert 0 A := by
          ext x; simp
        show ∑ r ∈ ({0} : Finset (Fin 3)) ∪ A, earlyToyRaw r (Fin.castLE (by norm_num : 1 ≤ 2) 0) *
          (if r = 1 then y 0 else 0) = y 0
        rw [Finset.sum_eq_single 1]
        · simp [earlyToyRaw]
        · intro b _ hb; simp [hb]
        · intro hn; exfalso; apply hn; simp [h1]
    unfold EarlyTraceGuard
    rw [top {1} (by simp) (by decide), top {1, 2} (by simp) (by decide)]
  · intro hg
    unfold EarlyTraceGuard at hg
    have hfull : LinearMap.range (functionalsF (K := ℚ) ({0} : Finset (Fin 3)) {1}
          (fun r (k : Fin 2) => earlyToyRaw r (Fin.castLE (le_refl 2) k))) =
        LinearMap.range (functionalsF (K := ℚ) ({0} : Finset (Fin 3)) {1, 2}
          (fun r (k : Fin 2) => earlyToyRaw r (Fin.castLE (le_refl 2) k))) :=
      Submodule.eq_of_le_of_finrank_eq
        (range_functionalsF_mono hS hA hdisj _) hg
    have hmem : (fun k : Fin 2 => ∑ r ∈ ({0} : Finset (Fin 3)) ∪ {1, 2},
        earlyToyRaw r (Fin.castLE (le_refl 2) k) * (if r = 2 then (1 : ℚ) else 0)) ∈
        LinearMap.range (functionalsF (K := ℚ) ({0} : Finset (Fin 3)) {1, 2}
          (fun r (k : Fin 2) => earlyToyRaw r (Fin.castLE (le_refl 2) k))) := by
      refine ⟨⟨fun r => if r = 2 then 1 else 0, fun r hrS hrA => ?_, ?_⟩, rfl⟩
      · have : r ≠ 2 := fun h => hrA (by simp [h])
        simp [this]
      · simp
    rw [← hfull] at hmem
    obtain ⟨m, hm⟩ := hmem
    have h1 := congrFun hm 1
    have hz : functionalsF (K := ℚ) ({0} : Finset (Fin 3)) {1}
          (fun r (k : Fin 2) => earlyToyRaw r (Fin.castLE (le_refl 2) k)) m 1 = 0 := by
      show ∑ r ∈ ({0} : Finset (Fin 3)) ∪ {1}, earlyToyRaw r (Fin.castLE (le_refl 2) 1) * m.1 r = 0
      have hu : ({0} : Finset (Fin 3)) ∪ {1} = {0, 1} := by decide
      rw [hu]
      simp [earlyToyRaw, Fin.castLE]
    rw [hz] at h1
    have hu2 : ({0} : Finset (Fin 3)) ∪ {1, 2} = {0, 1, 2} := by decide
    have : ∑ r ∈ ({0} : Finset (Fin 3)) ∪ {1, 2},
        earlyToyRaw r (Fin.castLE (le_refl 2) 1) * (if r = 2 then (1 : ℚ) else 0) = 1 := by
      rw [hu2]
      simp [earlyToyRaw, Fin.castLE]
    rw [this] at h1
    norm_num at h1

end PTOP.GuardChartPivot
#print axioms PTOP.GuardChartPivot.early_not_implies_full
