import AspisRR148OffAlias

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round148
open Round147
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round139 (touched)
attribute [local instance] Classical.propDecidable
variable {I A O R : Type} [DecidableEq I]

theorem fresh_hit_bound {V C K : Type} [Fintype V]
    [DecidableEq I] [Fintype A] [Nonempty A] [DecidableEq A]
    (weight : V → ℚ) (positive : ∀ x, 0 ≤ weight x)
    (normalized : ∑ x, weight x = 1) (B W : Nat)
    (coinSet : Set C) (tapeSet : Set Nat)
    (coinInput : V → (Fin B → A) → C → K)
    (tapeInput : V → (Fin B → A) → Nat → A)
    (split : ∀ x v w, Round141.SameRest coinSet tapeSet (coinInput x v) (coinInput x w)
      (tapeInput x v) (tapeInput x w))
    (shared : I → Prop) (H : V → I → A) (p : (C → K) → Round146.Code I A O)
    (structureOnly : ∀ x, AddressOnlyOffAlias coinSet tapeSet shared (H x) p)
    (det : Option O → I → Option A) (suffix : V → Option O → Program I A R)
    (windows : I → List A)
    (mapCarrier : ∀ x v i,
      Round139.Hidden shared det (run shared (H x) (tapeInput x v) (p (coinInput x v))).2
        (Round139.freshCache shared (run shared (H x) (tapeInput x v) (p (coinInput x v))).1) i →
      ∃ k, v k ∈ windows i)
    (budget : ∀ x v,
      ((eval (Round139.programmed det
        (run shared (H x) (tapeInput x v) (p (coinInput x v))).2 (H x))
        (suffix x (run shared (H x) (tapeInput x v) (p (coinInput x v))).2)).1.flatMap
        (fun r => windows r.1)).length ≤ W)
    (range : W < Fintype.card A) :
    (∑ x, weight x * mean (fun v : Fin B → A =>
      if ¬Round146.Alias shared (H x) (tapeInput x v) (p (coinInput x v)) ∧
        touched (Round139.Hidden shared det
          (run shared (H x) (tapeInput x v) (p (coinInput x v))).2
          (Round139.freshCache shared (run shared (H x) (tapeInput x v) (p (coinInput x v))).1))
        (Round139.programmed det (run shared (H x) (tapeInput x v) (p (coinInput x v))).2 (H x))
        (suffix x (run shared (H x) (tapeInput x v) (p (coinInput x v))).2)
      then (1:ℚ) else 0)) ≤ (W:ℚ)*B/(Fintype.card A-(W:ℚ)) := by
  let safe := fun x v => ¬Round146.Alias shared (H x) (tapeInput x v) (p (coinInput x v))
  let ref := fun x => representative (safe x)
  let honestRun := fun x v => run shared (H x) (tapeInput x v) (p (coinInput x v))
  let sim := fun x v => eval (Round139.programmed det (honestRun x v).2 (H x))
    (suffix x (honestRun x v).2)
  have blind : ∀ x v, safe x v → sim x v = sim x (ref x) := by
    intro x v hv
    have eq := ((structureOnly x).1 _ _ _ _ (split x v (ref x)) hv
      (representative_safe (safe x) v hv)).1
    dsimp only [sim,honestRun]
    rw [eq]
  have bound := Round141.hidden_window_bound weight positive normalized B W
    (fun x => sim x (ref x))
    (fun x v i => safe x v ∧ Round139.Hidden shared det (honestRun x v).2
      (Round139.freshCache shared (honestRun x v).1) i)
    windows (fun x v i hi => mapCarrier x v i hi.2) (fun x => budget x (ref x)) range
  convert bound using 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply mean_congr
  intro v
  rw [Round141.touched_log]
  by_cases hv : safe x v
  · simp only [show (¬Round146.Alias shared (H x) (tapeInput x v)
        (p (coinInput x v))) = True from propext (iff_true_intro hv),true_and]
    change (if ∃ i a, (i,a) ∈ (sim x v).1 ∧ _ then (1:ℚ) else 0) = _
    simp only [blind x v hv,hv,true_and]
    rfl
  · simp only [show (¬Round146.Alias shared (H x) (tapeInput x v)
        (p (coinInput x v))) = False from propext (iff_false_intro hv),false_and,ite_false]
    simp only [show safe x v = False from propext (iff_false_intro hv),false_and,and_false,
      exists_const,exists_false,ite_false]

/-- Two alphabets, independent blocks, at one fixed rest. The simulation is
proved blind by the same structural predicate, not assumed blind. -/
theorem two_kind_window_bound {C K : Type}
    [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype K] [Nonempty K] [DecidableEq K]
    (B₁ B₂ W₁ W₂ : Nat) (coins : Set C) (slots : Set Nat)
    (ci : (Fin B₁ → A) → (Fin B₂ → K) → C → K)
    (ti : (Fin B₁ → A) → (Fin B₂ → K) → Nat → A)
    (split : ∀ v w v' w', Round141.SameRest coins slots (ci v w) (ci v' w') (ti v w) (ti v' w'))
    (S : I → Prop) (H : I → A) (p : (C → K) → Round146.Code I A O)
    (ao : AddressOnlyOffAlias coins slots S H p)
    (det : Option O → I → Option A) (post : Option O → Program I A R)
    (windows₁ : I → List A) (windows₂ : I → List K)
    (mapCarrier : ∀ v w i,
      Round139.Hidden S det (run S H (ti v w) (p (ci v w))).2
        (Round139.freshCache S (run S H (ti v w) (p (ci v w))).1) i →
      (∃ k, v k ∈ windows₁ i) ∨ (∃ k, w k ∈ windows₂ i))
    (budget₁ : ∀ v w, ((eval (Round139.programmed det (run S H (ti v w) (p (ci v w))).2 H)
      (post (run S H (ti v w) (p (ci v w))).2)).1.flatMap (fun r => windows₁ r.1)).length ≤ W₁)
    (budget₂ : ∀ v w, ((eval (Round139.programmed det (run S H (ti v w) (p (ci v w))).2 H)
      (post (run S H (ti v w) (p (ci v w))).2)).1.flatMap (fun r => windows₂ r.1)).length ≤ W₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
    mean (fun v : Fin B₁ → A => mean (fun w : Fin B₂ → K =>
      if ¬Round146.Alias S H (ti v w) (p (ci v w)) ∧
        touched (Round139.Hidden S det (run S H (ti v w) (p (ci v w))).2
        (Round139.freshCache S (run S H (ti v w) (p (ci v w))).1))
        (Round139.programmed det (run S H (ti v w) (p (ci v w))).2 H)
        (post (run S H (ti v w) (p (ci v w))).2) then (1:ℚ) else 0)) ≤
      (W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ)) := by
  let safe := fun q : (Fin B₁ → A) × (Fin B₂ → K) =>
    ¬Round146.Alias S H (ti q.1 q.2) (p (ci q.1 q.2))
  let ref := representative safe
  let sim := fun v w => eval (Round139.programmed det (run S H (ti v w) (p (ci v w))).2 H)
    (post (run S H (ti v w) (p (ci v w))).2)
  have blind : ∀ v w, safe (v,w) → sim v w = sim ref.1 ref.2 := by
    intro v w hv
    have eq := (ao.1 _ _ _ _ (split v w ref.1 ref.2) hv
      (representative_safe safe (v,w) hv)).1
    dsimp only [sim]
    rw [eq]
  have h := Round141.two_kind_window_bound B₁ B₂ W₁ W₂ (sim ref.1 ref.2)
    (fun v w i => safe (v,w) ∧ Round139.Hidden S det (run S H (ti v w) (p (ci v w))).2
      (Round139.freshCache S (run S H (ti v w) (p (ci v w))).1) i)
    windows₁ windows₂ (fun v w i hi => mapCarrier v w i hi.2)
    (budget₁ ref.1 ref.2) (budget₂ ref.1 ref.2) range₁ range₂
  convert h using 1
  apply mean_congr; intro v
  apply mean_congr; intro w
  rw [Round141.touched_log]
  by_cases hv : safe (v,w)
  · change (if safe (v,w) ∧ ∃ i a, (i,a) ∈ (sim v w).1 ∧ _ then (1:ℚ) else 0) = _
    simp only [blind v w hv,hv,true_and]
  · change (if safe (v,w) ∧ _ then (1:ℚ) else 0) = _
    simp only [hv,false_and,and_false,exists_const,exists_false,ite_false]

#print axioms fresh_hit_bound
#print axioms two_kind_window_bound
end AspisRR.Round148
