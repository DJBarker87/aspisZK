import Priv.P9.Sequence

noncomputable section
namespace V2.ZK.Honest.Trial.Lines
open V2.Sound V2.Sound.RO Finset
open scoped Classical
set_option autoImplicit false

variable {I : Type} [Fintype I] [Inhabited I]
local notation "U" => (Fintype.card I : ℚ)
local notation "b" => (1/(U-20))

attribute [-instance] Fintype.decidablePiFintype in
theorem first (big : 20 < U) (k : ℕ) (s : Finset I) (size : s.card ≤ 20)
    (z : I) (n : ℕ) (enough : k+1 ≤ n) :
    prob (event fun x : Fin n → I => pick n (k+1) s x (Fin.last k) = z) ≤ b := by
  have pos : 0 < U := by linarith only [big]
  induction n with
  | zero => omega
  | succ n ih =>
    let t := (Fin.consEquiv (fun _ : Fin (n+1) => I)).symm
    have one := V2.Sound.sections t (fun _ => event fun y => y = z)
      (fun _ => (single_mass z).le)
    by_cases h : n = k
    · apply le_trans _ (one.trans (one_div_le_one_div_of_le (by linarith) (by linarith)))
      apply prob_mono
      intro x hx
      rw [occurs,pick,if_neg (fun hh => hh.1 h),Fin.snoc_last] at hx
      rw [occurs,occurs]
      exact hx
    let rest := fun x : Fin n → I => pick n (k+1) s x (Fin.last k) = z
    have rep : prob (event fun x => (t x).1 ∈ s ∧ rest (t x).2) ≤ (20/U)*b := by
      rw [transport t (fun v => v.1 ∈ s ∧ rest v.2),independent (fun y => y ∈ s) rest]
      refine mul_le_mul ?_ (ih (by omega)) (by unfold prob; positivity) (by positivity)
      rw [show event (fun y => y ∈ s) = s by ext; simp,prob]
      exact div_le_div_of_nonneg_right (by exact_mod_cast size) pos.le
    have rate : 1/U + 20/U*b = b := by
      have hp : 0 < U-20 := by linarith only [big]
      field_simp
      ring
    apply le_trans _ ((prob_join one rep).trans_eq rate)
    apply prob_mono
    intro x hx
    rw [occurs,pick] at hx
    rw [mem_union]
    split at hx
    · rename_i e
      right; rw [occurs]; exact ⟨e.2,hx⟩
    · rw [Fin.snoc_last] at hx
      left; rw [occurs,occurs]; exact hx

#print axioms first
end V2.ZK.Honest.Trial.Lines
