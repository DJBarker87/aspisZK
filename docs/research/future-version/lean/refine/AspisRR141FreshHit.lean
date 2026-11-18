import AspisRR141WindowGuessing
import AspisRR141FiniteTape

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round141
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.Round139 AspisGeneric
attribute [local instance] Classical.propDecidable
variable {I A O R : Type}

theorem touched_log (bad : I → Prop) (H : I → A) (p : Program I A R) :
    touched bad H p ↔ ∃ i a, (i,a) ∈ (eval H p).1 ∧ bad i := by
  induction p with
  | done _ => simp [touched,eval]
  | ask i k ih =>
    simp only [touched,eval,List.mem_cons,Prod.mk.injEq]
    rw [ih]
    constructor
    · rintro (h | ⟨j,a,hj,h⟩)
      · exact ⟨i,H i,Or.inl ⟨rfl,rfl⟩,h⟩
      · exact ⟨j,a,Or.inr hj,h⟩
    · rintro ⟨j,a,(⟨rfl,rfl⟩ | hj),h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j,a,hj,h⟩

/-- The whole fresh-Hit theorem. The coordinates in `block` are sampled once
independently of `rest`; coin/tape placement is explicit data. `split` states
that varying that block changes only the designated carrier coordinates.
The named structural preconditions are AddressOnly, a window map and a
window budget. Neither independence of the publication nor a blind suffix
is assumed. Those are derived, with full suffix logs, inside this proof.
Coverage is needed by first_touch_hit_alias, not by the Hit bound itself. -/
theorem fresh_hit_bound {V C K : Type} [Fintype V]
    [DecidableEq I] [Fintype A] [Nonempty A] [DecidableEq A]
    (weight : V → ℚ) (positive : ∀ x, 0 ≤ weight x)
    (normalized : ∑ x, weight x = 1) (B W : Nat)
    (coinSet : Set C) (tapeSet : Set Nat)
    (coinInput : V → (Fin B → A) → C → K)
    (tapeInput : V → (Fin B → A) → Nat → A)
    (split : ∀ x v w, SameRest coinSet tapeSet (coinInput x v) (coinInput x w)
      (tapeInput x v) (tapeInput x w))
    (shared : I → Prop) (H : V → I → A) (p : (C → K) → Program I A O)
    (structureOnly : ∀ x, AddressOnly coinSet tapeSet shared (H x) p)
    (det : O → I → Option A) (suffix : V → O → Program I A R)
    (windows : I → List A)
    (mapCarrier : ∀ x v i,
      Hidden shared det (fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0).2
        (freshCache shared (fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0).1) i →
      ∃ k, v k ∈ windows i)
    (budget : ∀ x v,
      ((eval (programmed det
        (fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0).2 (H x))
        (suffix x (fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0).2)).1.flatMap
        (fun r => windows r.1)).length ≤ W)
    (range : W < Fintype.card A) :
    (∑ x, weight x * mean (fun v : Fin B → A =>
      if touched (Hidden shared det
          (fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0).2
          (freshCache shared (fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0).1))
        (programmed det (fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0).2 (H x))
        (suffix x (fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0).2)
      then (1:ℚ) else 0)) ≤ (W:ℚ)*B/(Fintype.card A-(W:ℚ)) := by
  let ref : Fin B → A := fun _ => Classical.choice (inferInstance : Nonempty A)
  let honestRun := fun x v => fresh shared (H x) (tapeInput x v) (p (coinInput x v)) 0
  let sim := fun x v => eval (programmed det (honestRun x v).2 (H x))
    (suffix x (honestRun x v).2)
  have blind : ∀ x v, sim x v = sim x ref := by
    intro x v
    exact programmed_blind coinSet tapeSet shared (H x) p det (suffix x)
      (structureOnly x) _ _ _ _ (split x v ref)
  have bound := hidden_window_bound weight positive normalized B W
    (fun x => sim x ref)
    (fun x v => Hidden shared det (honestRun x v).2 (freshCache shared (honestRun x v).1))
    windows mapCarrier (fun x => budget x ref) range
  convert bound using 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply mean_congr
  intro v
  change (if touched _ _ _ then (1:ℚ) else 0) = _
  rw [touched_log]
  change (if ∃ i a, (i,a) ∈ (sim x v).1 ∧ _ then (1:ℚ) else 0) = _
  simp only [blind x v]
  rfl

#print axioms touched_log
#print axioms fresh_hit_bound
end AspisRR.Round141
