import Rank9

noncomputable section
namespace V2.Coupling.R3.Count
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

variable {K V W J : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] (f : J → V →ₗ[K] W)

-- Count distinct supports. A common nonzero coordinate can be removed.
-- A zero coordinate restricts the parameter space to a proper subspace.
def supports (D : Submodule K V) (A : Finset J) (s : ℕ) : Finset (Finset J) :=
  A.powerset.filter fun B => B.card = s ∧ ∃ v ∈ D, B = A.filter (fun i => f i v ≠ 0)

theorem count (A : Finset J) (s d : ℕ) (D : Submodule K V) (hd : Module.finrank K D ≤ d) :
    (supports f D A s).card ≤ (s+d).choose s := by
  induction A using Finset.induction_on generalizing s d D with
  | empty =>
    have sub : supports f D ∅ s ⊆ {∅} := by
      intro B h
      obtain ⟨_,_,v,_,rfl⟩ := Finset.mem_filter.mp h
      simp
    exact (Finset.card_le_card sub).trans (by rw [Finset.card_singleton]; exact Nat.choose_pos (show s ≤ s+d by omega))
  | @insert i A hi ih =>
    by_cases hz : D ≤ LinearMap.ker (f i)
    · refine le_trans (Finset.card_le_card ?_) (ih s d D hd)
      intro B h
      obtain ⟨_,hs,v,hv,rfl⟩ := Finset.mem_filter.mp h
      have he := LinearMap.mem_ker.mp (hz hv)
      rw [Finset.filter_insert,ite_eq_right (not_not.mpr he)] at hs ⊢
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),hs,v,hv,rfl⟩
    let E := D ⊓ LinearMap.ker (f i)
    have lt : Module.finrank K E < Module.finrank K D :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left
        (fun eq => hz (eq ▸ (show E ≤ LinearMap.ker (f i) from inf_le_right))))
    cases d with
    | zero => omega
    | succ d =>
      cases s with
      | zero =>
        have sub : supports f D (insert i A) 0 ⊆ {∅} := by
          intro B h
          exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (Finset.mem_filter.mp h).2.1)
        simpa using Finset.card_le_card sub
      | succ s =>
        have sub : supports f D (insert i A) (s+1) ⊆
            (supports f D A s).image (insert i) ∪ supports f E A (s+1) := by
          intro B h
          obtain ⟨_,hs,v,hv,rfl⟩ := Finset.mem_filter.mp h
          rw [Finset.filter_insert] at hs ⊢
          apply Finset.mem_union.mpr
          split at hs
          next h =>
            rw [ite_eq_left h]
            rw [Finset.card_insert_of_notMem (fun m => hi (Finset.mem_filter.mp m).1)] at hs
            exact .inl (Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),Nat.succ.inj hs,v,hv,rfl⟩,rfl⟩)
          next h =>
            rw [ite_eq_right h]
            exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
              hs,v,⟨hv,LinearMap.mem_ker.mpr (not_not.mp h)⟩,rfl⟩)
        refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
        have a := Finset.card_image_le (s := supports f D A s) (f := insert i)
        refine (Nat.add_le_add (a.trans (ih s _ D hd)) (ih (s+1) d E (by omega))).trans ?_
        rw [show s+(d+1) = s+1+d by omega]
        exact (Nat.choose_succ_succ (s+1+d) s).symm.le

-- When 22 independent vectors exist, the support union of d of
-- them has at least 11*d - 10 elements. Apply this to each component.
private theorem binom (m : ℕ) : (11+m).choose 11 = (11+m).factorial /
    ((11 : ℕ).factorial * m.factorial) := by
  rw [Nat.choose_eq_factorial_div_factorial (by omega), Nat.add_sub_cancel_left]

theorem component (d n : ℕ) (lo : 1 ≤ d) (hi : d ≤ 11) (u : 11*d ≤ n+10) :
    (11+d).choose 11 ≤ 6400*n := by
  rw [binom]
  have h : (11+d).factorial / ((11 : ℕ).factorial * d.factorial) ≤ 6400 * (11*d-10) := by
    interval_cases d <;> decide
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

theorem lists (d : ℕ) (hd : d ≤ 21) : (11+d).choose 11 ≤ 6400*2097152 := by
  refine (Nat.choose_le_choose 11 (Nat.add_le_add_left hd 11)).trans ?_
  rw [binom]
  decide

def single : ℝ :=
  (Nat.choose 21 11 * Nat.factorial 11 : ℕ) * (6400*2097152 : ℝ) / (2097152 - 20)^11

theorem numeric : (2:ℝ)^20 * 8 * single < 1/2^130 := by
  unfold single
  rw [show Nat.choose 21 11 = 352716 by rw [Nat.choose_eq_factorial_div_factorial (by decide)]; rfl]
  norm_num [Nat.factorial]

#print axioms count
#print axioms component
#print axioms lists
#print axioms numeric
end V2.Coupling.R3.Count
