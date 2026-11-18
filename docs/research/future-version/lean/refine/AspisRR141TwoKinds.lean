import AspisRR141WindowGuessing

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round141
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.Round139
attribute [local instance] Classical.propDecidable

private theorem avg_le {T : Type} [Fintype T] (f g : T → ℚ)
    (h : ∀ t, f t ≤ g t) : mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun t _ => h t)) (Nat.cast_nonneg _)

private theorem avg_add {T : Type} [Fintype T] (f g : T → ℚ) :
    mean (fun t => f t + g t) = mean f + mean g := by
  simp [mean,Finset.sum_add_distrib,add_div]

/-- Different carrier alphabets are counted separately, then ADDED. This is
pointwise in the independent rest (hence in its programmed full suffix run).
No encoding of coins as answers, equality of cardinalities, or resampling.
`W₁,W₂` count windows of the indicated kind; `B₁,B₂` count block coordinates.
The arbitrary adaptive suffix has already been simulated against programmed
using programmed_blind; `run` keeps that simulation's WHOLE log. -/
theorem two_kind_window_bound {I T O A K : Type}
    [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype K] [Nonempty K] [DecidableEq K]
    (B₁ B₂ W₁ W₂ : Nat) (run : View I T O)
    (bad : (Fin B₁ → A) → (Fin B₂ → K) → I → Prop)
    (windows₁ : I → List A) (windows₂ : I → List K)
    (mapCarrier : ∀ v w i, bad v w i →
      (∃ k, v k ∈ windows₁ i) ∨ (∃ k, w k ∈ windows₂ i))
    (budget₁ : (run.1.flatMap (fun r => windows₁ r.1)).length ≤ W₁)
    (budget₂ : (run.1.flatMap (fun r => windows₂ r.1)).length ≤ W₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
    mean (fun v : Fin B₁ → A => mean (fun w : Fin B₂ → K =>
      if ∃ i a, (i,a) ∈ run.1 ∧ bad v w i then (1:ℚ) else 0)) ≤
      (W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) +
      (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ)) := by
  let qs₁ := run.1.flatMap (fun r => windows₁ r.1)
  let qs₂ := run.1.flatMap (fun r => windows₂ r.1)
  let f := fun v : Fin B₁ → A => if ∃ k, v k ∈ qs₁ then (1:ℚ) else 0
  let g := fun w : Fin B₂ → K => if ∃ k, w k ∈ qs₂ then (1:ℚ) else 0
  have point : ∀ v w, (if ∃ i a, (i,a) ∈ run.1 ∧ bad v w i then (1:ℚ) else 0) ≤
      f v + g w := by
    intro v w
    by_cases h : ∃ i a, (i,a) ∈ run.1 ∧ bad v w i
    · rw [ite_eq_left h]
      obtain ⟨i,a,hi,hb⟩ := h
      rcases mapCarrier v w i hb with ⟨k,hk⟩ | ⟨k,hk⟩
      · have hf : ∃ k, v k ∈ qs₁ := ⟨k,List.mem_flatMap.mpr ⟨(i,a),hi,hk⟩⟩
        simp only [f,ite_eq_left hf,g]
        split_ifs <;> norm_num
      · have hg : ∃ k, w k ∈ qs₂ := ⟨k,List.mem_flatMap.mpr ⟨(i,a),hi,hk⟩⟩
        simp only [g,ite_eq_left hg,f]
        split_ifs <;> norm_num
    · rw [ite_eq_right h]
      dsimp only [f,g]
      split_ifs <;> norm_num
  calc
    _ ≤ mean (fun v : Fin B₁ → A => mean (fun w : Fin B₂ → K => f v + g w)) :=
      avg_le _ _ (fun v => avg_le _ _ (fun w => point v w))
    _ = mean f + mean g := by
      simp_rw [avg_add,mean_const]
      rw [avg_add,mean_const]
    _ ≤ _ := add_le_add (window_list_bound B₁ W₁ qs₁ budget₁ range₁)
      (window_list_bound B₂ W₂ qs₂ budget₂ range₂)

#print axioms two_kind_window_bound
end AspisRR.Round141
