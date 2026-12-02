import GuardSufficiencySearch

/-! Symbolic scheduled-chart completeness, for arbitrary size. No concrete
interpolation matrix or recurrence cell is evaluated. -/
noncomputable section
namespace PTOP.GuardSufficiencyChart
open PTOP.EndLink PTOP.GuardSufficiencySearch Module
attribute [local instance] Classical.propDecidable Classical.decEq
variable {k : Type*} [Field k] {n : Nat}

/-- The actual scheduled normalization builds a full triangular basis inside
its input span. This discharges a mathematical chart implication, not a native
elimination-loop refinement. -/
theorem scheduled_span_top (cols : Fin n → Fin n → k)
    (passed : scheduledChart cols) : Submodule.span k (Set.range cols) = ⊤ := by
  obtain ⟨piv,hpiv⟩ := passed
  let P := Submodule.span k (Set.range cols)
  have all : ∀ m, ∀ d : Fin n, d.val = m →
      (piv d d = 1 ∧ ∀ j : Fin n, j < d → piv d j = 0) ∧ piv d ∈ P := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro d hd
      let b : SearchState k n := ⟨piv,fun q => decide (q.val < d.val),
        (Finset.univ.filter (fun q : Fin n => decide (q.val < d.val) = true)).card⟩
      have hi : Inv b := by
        refine ⟨?_,rfl⟩
        intro q hq
        have hqd : q.val < d.val := by simpa [b] using hq
        exact (ih q.val (by omega) q rfl).1
      have hb : bspan b ≤ P := by
        apply Submodule.span_le.mpr
        rintro _ ⟨q,hq,rfl⟩
        have hqd : q.val < d.val := by simpa [b] using hq
        exact (ih q.val (by omega) q rfl).2
      let cast : Fin d.val → Fin n := fun p => ⟨p.val,by omega⟩
      let L := (List.finRange d.val).map cast
      let w := L.foldl (stepR b) (cols d)
      have heq : w = (List.finRange d.val).foldl (fun v p =>
          fun j => if p.val ≤ j.val then v j - v ⟨p.val,by omega⟩ * piv ⟨p.val,by omega⟩ j else v j)
          (cols d) := by
        dsimp [w,L]
        rw [List.foldl_map]
        congr 1
        funext v p
        unfold stepR
        have hu : b.used (cast p) = true := by simp [b,cast]
        rw [if_pos hu]
      have hsort : L.Pairwise (· < ·) := by
        simpa only [L,List.pairwise_map,Fin.lt_def] using List.pairwise_lt_finRange d.val
      have hmem (j : Fin n) (hj : j < d) : j ∈ L := by
        apply List.mem_map.mpr
        refine ⟨⟨j.val,Fin.lt_def.mp hj⟩,?_,?_⟩
        · exact List.mem_finRange _
        · exact Fin.ext rfl
      have hz (j : Fin n) (hj : j < d) : w j = 0 := by
        apply foldl_zero hi L hsort (cols d) j (hmem j hj)
        simp [b,Fin.lt_def.mp hj]
      have hw : w ∈ P := by
        have hdiff := hb (foldl_sub_mem hi L (cols d))
        have hc : cols d ∈ P := Submodule.subset_span ⟨d,rfl⟩
        have hsum := P.add_mem hdiff hc
        simpa using hsum
      have hpass : w d ≠ 0 ∧ piv d = fun j =>
          if d.val ≤ j.val then (w d)⁻¹*w j else w j := by
        simpa only [← heq] using hpiv d
      have hscalar : piv d = (w d)⁻¹ • w := by
        rw [hpass.2]
        funext j
        simp only [Pi.smul_apply,smul_eq_mul]
        by_cases hj : d.val ≤ j.val
        · rw [if_pos hj]
        · rw [if_neg hj,hz j (Fin.lt_def.mpr (by omega)),mul_zero]
      refine ⟨⟨?_,?_⟩,?_⟩
      · rw [hscalar]
        simpa only [Pi.smul_apply,smul_eq_mul] using inv_mul_cancel₀ hpass.1
      · intro j hj
        rw [hscalar]
        simp only [Pi.smul_apply,smul_eq_mul,hz j hj,mul_zero]
      · rw [hscalar]; exact P.smul_mem _ hw
  let b : SearchState k n := ⟨piv,fun _ => true,n⟩
  have hi : Inv b := by
    refine ⟨fun p _ => (all p.val p rfl).1,?_⟩
    simp [b]
  have hb : bspan b ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,_,rfl⟩
    exact (all p.val p rfl).2
  have hd : finrank k (bspan b) = n := (inv_rank hi).symm
  apply Submodule.eq_top_of_finrank_eq
  change finrank k P = _
  have hlow := Submodule.finrank_mono hb
  have hupp := Submodule.finrank_le P
  simp only [finrank_pi,Fintype.card_fin] at hupp ⊢
  omega

/-- Entry attachment: if the checked chart columns are images of explicit
source directions, the complete evaluation map is onto. -/
theorem evaluation_onto {V : Type*} [AddCommGroup V] [Module k V]
    (eval : V →ₗ[k] (Fin n → k)) (directions : Fin n → V)
    (cols : Fin n → Fin n → k)
    (AddedChartEntries : ∀ d, eval (directions d) = cols d)
    (passed : scheduledChart cols) : Function.Surjective eval := by
  apply LinearMap.range_eq_top.mp
  apply le_antisymm le_top
  rw [← scheduled_span_top cols passed]
  apply Submodule.span_le.mpr
  rintro _ ⟨d,rfl⟩
  exact ⟨directions d,AddedChartEntries d⟩

#print axioms scheduled_span_top
#print axioms evaluation_onto
end PTOP.GuardSufficiencyChart
