import AspisRR141Programmed

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round141
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.Round139 AspisGeneric
attribute [local instance] Classical.propDecidable
variable {I A O : Type}

/-- Enumerate the windows of the WHOLE programmed suffix simulation. The
simulation is blind, so this list depends only on rest, although the suffix
itself can adapt to every oracle answer and keep its complete log. -/
def enumerate (qs : List A) (history : List A) : Option A := qs[history.length]?

private theorem past_enumerate (qs : List A) (j : Nat) (h : j ≤ qs.length) :
    past (enumerate qs) j = (qs.take j).reverse := by
  induction j with
  | zero => simp [past]
  | succ j ih =>
    have hj : j < qs.length := by omega
    rw [past,ih (by omega)]
    simp only [enumerate,List.length_reverse,List.length_take,Nat.min_eq_left hj.le,
      List.getElem?_eq_getElem hj]
    rw [List.take_succ_eq_append_getElem hj,List.reverse_append]
    rfl

/-- The actual membership event is included in the generic first-hit event.
Repetitions remain in the list and consume budget. -/
theorem window_hit [Fintype A] [Nonempty A] [DecidableEq A] {B : Nat} (qs : List A) (v : Fin B → A) :
    (∃ k, v k ∈ qs) → hits (enumerate qs) v qs.length = true := by
  intro h
  cases hh : hits (enumerate qs) v qs.length with
  | true => rfl
  | false =>
    obtain ⟨k,hk⟩ := h
    have hm := (misses_iff (enumerate qs) v qs.length).mp hh k
    simp [available,past_enumerate qs qs.length (le_refl _),hk] at hm

private theorem hits_mono [DecidableEq A] {B : Nat} (choose : List A → Option A)
    (v : Fin B → A) (j W : Nat) (le : j ≤ W)
    (hit : hits choose v j = true) : hits choose v W = true := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  induction d with
  | zero => exact hit
  | succ d ih => simp [hits,ih]

/-- Fixed-list corollary of the adaptive lemma, not a fresh sampling at each
window. The single block is product-uniform once. -/
theorem window_list_bound [Fintype A] [Nonempty A] [DecidableEq A]
    (B W : Nat) (qs : List A) (budget : qs.length ≤ W)
    (range : W < Fintype.card A) :
    mean (fun v : Fin B → A => if ∃ k, v k ∈ qs then (1:ℚ) else 0) ≤
      (W:ℚ)*B/(Fintype.card A-(W:ℚ)) := by
  calc
    _ ≤ mean (fun v : Fin B → A =>
      if hits (enumerate qs) v W = true then (1:ℚ) else 0) := by
        unfold mean
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro v _
        by_cases h : ∃ k, v k ∈ qs
        · rw [ite_eq_left h,ite_eq_left (hits_mono (enumerate qs) v qs.length W budget (window_hit qs v h))]
        · rw [ite_eq_right h]
          split_ifs <;> norm_num
    _ ≤ _ := adaptive_guessing B W (enumerate qs) range

/-- Direct product-space theorem. A structural window map provides one
block coordinate per Hidden address, never an assumed probability bound.
Publication/suffix blindness is represented by their actual rest-only
simulation `run`, proved from AddressOnly by programmed_blind. -/
theorem hidden_window_bound {V : Type} [Fintype V]
    [Fintype A] [Nonempty A] [DecidableEq A]
    (weight : V → ℚ) (positive : ∀ x, 0 ≤ weight x)
    (normalized : ∑ x, weight x = 1) (B W : Nat)
    (run : V → View I A O) (hidden : V → (Fin B → A) → I → Prop)
    (windows : I → List A)
    (mapCarrier : ∀ x v i, hidden x v i → ∃ k, v k ∈ windows i)
    (budget : ∀ x, ((run x).1.flatMap (fun r => windows r.1)).length ≤ W)
    (range : W < Fintype.card A) :
    (∑ x, weight x * mean (fun v : Fin B → A =>
      if ∃ i a, (i,a) ∈ (run x).1 ∧ hidden x v i then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(Fintype.card A-(W:ℚ)) := by
  calc
    _ ≤ ∑ x, weight x * mean (fun v : Fin B → A =>
        if ∃ k, v k ∈ (run x).1.flatMap (fun r => windows r.1) then (1:ℚ) else 0) := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (positive x)
      unfold mean
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro v _
      by_cases h : ∃ i a, (i,a) ∈ (run x).1 ∧ hidden x v i
      · have original := h
        obtain ⟨i,a,hi,hb⟩ := h
        obtain ⟨k,hk⟩ := mapCarrier x v i hb
        have he : ∃ k, v k ∈ (run x).1.flatMap (fun r => windows r.1) :=
          ⟨k,List.mem_flatMap.mpr ⟨(i,a),hi,hk⟩⟩
        rw [ite_eq_left original,ite_eq_left he]
      · rw [ite_eq_right h]
        split_ifs <;> norm_num
    _ ≤ ∑ x, weight x * ((W:ℚ)*B/(Fintype.card A-(W:ℚ))) := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left
        (window_list_bound B W _ (budget x) range) (positive x)
    _ = _ := by rw [← Finset.sum_mul,normalized,one_mul]

#print axioms window_hit
#print axioms window_list_bound
#print axioms hidden_window_bound
end AspisRR.Round141
