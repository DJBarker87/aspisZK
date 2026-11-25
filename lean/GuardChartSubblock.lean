import SearchRankIsLinearRank

/-! Sub-block surjectivity (spec14, lead addition A).

The code's `h1_padding` mask is sampled on EVERY inactive row except its dependent cell (row 0), so
its carrier is `{m on I, sum over I = 0}`; the code's G4a check (`padding_rank`) builds its 94 x 94
matrix from the 94 PADDING rows only, a column sub-block of the chart-0 matrix over `I \ {0}`.

* `subblock_surjective`: for `d ∈ S`, `Rs ⊆ S \ {d}`, if the sub-block `(raw r k - raw d k)`,
  `r ∈ Rs`, has rank `card C`, then the full chart matrix over `S \ {d}` has rank `card C` and the
  carrier's functionals on `S` are onto `C → K`.
* `surjective_of_support_subset`: the subspace form: onto on masks supported on `T` (sum zero)
  with `T ⊆ S` implies onto on masks supported on `S` (sum zero).
* `G4aAt_full_carrier_surjective`: `G4aAt pivotRow g` with the 94 rows and the pivot inside `I`
  gives the 94 functionals onto on the FULL carrier over `I`.
* `subblock_converse_fails`: the converse fails; the sub-block test is conservative.
Source helper statements only; nothing is attached to the implementation. -/
noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
namespace PTOP.GuardChartPivot

section Sub
variable {K : Type*} [Field K] {R C : Type*} [DecidableEq R]

theorem rank_subcolumns_le {n n' : Type*} [Fintype n] [Fintype n'] [Fintype C]
    (A : Matrix C n K) (f : n' → n) : (A.submatrix id f).rank ≤ A.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, rfl⟩

/-- The sub-block is a column sub-matrix of the chart matrix. -/
theorem shift_subblock_eq (raw : R → C → K) (S : Finset R) (d : R) (Rs : Finset R)
    (hR : Rs ⊆ S.erase d) :
    shiftMatrix raw Rs d =
      (chartMatrix raw S d).submatrix id (fun x : Rs => (⟨x.1, hR x.2⟩ : ↥(S.erase d))) := rfl

theorem subblock_surjective [Fintype C] (S : Finset R) (d : R) (hd : d ∈ S) (Rs : Finset R)
    (hR : Rs ⊆ S.erase d) (raw : R → C → K)
    (hrank : (shiftMatrix raw Rs d).rank = Fintype.card C) :
    (chartMatrix raw S d).rank = Fintype.card C ∧ Function.Surjective (functionals S raw) := by
  have h1 : Fintype.card C ≤ (chartMatrix raw S d).rank := by
    rw [← hrank, shift_subblock_eq raw S d Rs hR]
    exact rank_subcolumns_le _ _
  have h2 : (chartMatrix raw S d).rank ≤ Fintype.card C := Matrix.rank_le_card_height _
  have h3 : (chartMatrix raw S d).rank = Fintype.card C := le_antisymm h2 h1
  exact ⟨h3, (chart_surjective_iff S d hd raw).mpr h3⟩

theorem carrier_mono {T S : Finset R} (h : T ⊆ S) : carrier (K := K) T ≤ carrier (K := K) S := by
  intro m hm
  obtain ⟨hm0, hm1⟩ := hm
  refine ⟨fun r hr => hm0 r (fun h' => hr (h h')), ?_⟩
  rw [← hm1]
  symm
  apply Finset.sum_subset h
  intro r _ hrT
  exact hm0 r hrT

theorem functionals_inclusion {T S : Finset R} (h : T ⊆ S) (raw : R → C → K)
    (m : carrier (K := K) T) :
    functionals S raw (Submodule.inclusion (carrier_mono h) m) = functionals T raw m := by
  funext k
  show ∑ r ∈ S, raw r k * m.1 r = ∑ r ∈ T, raw r k * m.1 r
  symm
  apply Finset.sum_subset h
  intro r _ hrT
  rw [m.2.1 r hrT, mul_zero]

/-- Subspace form. -/
theorem surjective_of_support_subset {T S : Finset R} (h : T ⊆ S) (raw : R → C → K)
    (hT : Function.Surjective (functionals T raw)) : Function.Surjective (functionals S raw) := by
  intro y
  obtain ⟨m, hm⟩ := hT y
  exact ⟨Submodule.inclusion (carrier_mono h) m, by rw [functionals_inclusion h raw m, hm]⟩

end Sub

section G4a
open PTOP.EndLink (GuardMatrices)
open PTOP.EndLinkPivot (G4aAt)
open PTOP.SearchRank (searchRankIsLinearRank)
variable {f K E : Type*} [Field f] [Field K] [Field E]

/-- `G4aAt pivotRow` with the 94 padding rows and the pivot inside `I`: the 94 functionals are onto
on the FULL carrier over `I` (masks on `I` with sum zero), not only on `paddingSupport`. -/
theorem G4aAt_full_carrier_surjective (g : GuardMatrices f K E) (pivotRow : Fin 1024)
    (raw : Fin 1024 → Fin 94 → K) (hE : PaddingEntriesAreChart g pivotRow raw)
    (hI : PaddingRowsInjective g) (I : Finset (Fin 1024)) (hpivot : pivotRow ∈ I)
    (hrows : ∀ j, g.paddingRows j ∈ I) (h : G4aAt pivotRow g) :
    Function.Surjective (functionals I raw) := by
  have hs : paddingSupport g pivotRow ⊆ I := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h' | h'
    · exact h' ▸ hpivot
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h'
      exact hrows j
  have := (G4aAt_iff_carrier_surjective g pivotRow raw hE hI (searchRankIsLinearRank g)).mp h
  exact surjective_of_support_subset hs raw this.2

end G4a

section Converse
/-- Weights: row 2 reads 1, rows 0 and 1 read 0. -/
def subToyRaw : Fin 3 → Fin 1 → ℚ := fun r _ => if r = 2 then 1 else 0

/-- The converse of the sub-block test fails: the sub-block over `T = {0,1}` is not onto, while the
full carrier over `S = {0,1,2}` is.  So `subblock_surjective` is conservative. -/
theorem subblock_converse_fails :
    ¬ Function.Surjective (functionals (K := ℚ) ({0, 1} : Finset (Fin 3)) subToyRaw) ∧
    Function.Surjective (functionals (K := ℚ) (Finset.univ : Finset (Fin 3)) subToyRaw) := by
  constructor
  · intro hs
    obtain ⟨m, hm⟩ := hs (fun _ => 1)
    have h0 := congrFun hm 0
    have : functionals (K := ℚ) ({0, 1} : Finset (Fin 3)) subToyRaw m 0 = 0 := by
      show ∑ r ∈ ({0, 1} : Finset (Fin 3)), subToyRaw r 0 * m.1 r = 0
      simp [subToyRaw]
    rw [this] at h0
    norm_num at h0
  · intro y
    refine ⟨⟨fun r => if r = 2 then y 0 else if r = 0 then -(y 0) else 0, fun r hr => ?_, ?_⟩, ?_⟩
    · exact absurd (Finset.mem_univ r) hr
    · simp [Fin.sum_univ_three]
    · funext k
      have hk : k = 0 := Subsingleton.elim _ _
      subst hk
      show ∑ r ∈ (Finset.univ : Finset (Fin 3)), subToyRaw r 0 *
        (if r = 2 then y 0 else if r = 0 then -(y 0) else 0) = y 0
      simp [Fin.sum_univ_three, subToyRaw]
end Converse

end PTOP.GuardChartPivot
#print axioms PTOP.GuardChartPivot.subblock_surjective
#print axioms PTOP.GuardChartPivot.surjective_of_support_subset
#print axioms PTOP.GuardChartPivot.G4aAt_full_carrier_surjective
#print axioms PTOP.GuardChartPivot.subblock_converse_fails
