import AspisRR148Transfer

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round148
open Round147
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
variable {I A O R Z C K V : Type} [DecidableEq I]

private theorem avg_le {X : Type} [Fintype X] (f g : X → ℚ)
    (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)
private theorem avg_plus {X : Type} [Fintype X] (f g : X → ℚ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp [mean,Finset.sum_add_distrib,add_div]

/-- A literal finite product permutation, valid for ALL tests. This is the
structural independence interface; it never assumes an event or a bound. -/
theorem placement_law {T : Type} [Fintype V] [Fintype T]
    [Fintype C] [Fintype K] [Fintype I] [Fintype A] (n : Nat)
    (e : (V × T) ≃ ((C → K) × ((I → A) × (Fin n → A))))
    (f : ((C → K) × ((I → A) × (Fin n → A))) → ℚ) :
    mean (fun x => mean (fun v => f (e (x,v)))) =
      mean (fun c => mean (fun H => mean (fun u => f (c,(H,u))))) := by
  rw [← mean_prod]
  rw [mean_equiv e f]
  exact (mean_prod (fun c q => f (c,q))).trans
    (mean_congr (fun c => mean_prod (fun H u => f (c,(H,u)))))

/-- MODEL theorem for the actual memoised game. Independent uniform coins,
baseline and finite honest tape are reindexed by an explicit equivalence.
Safe Hit is bounded before adding the single Alias-or-PreAny mass. All alphabets remain parameters. -/
theorem actual_hidden_bound
    [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype C] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype V] [Nonempty V]
    (S : I → Prop) (default : A) (n B W : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (bounded : ∀ c, Round146.Bounded n (p c))
    (valid : ∀ c, Round146.Valid (p c) (fun _ => False))
    (coverage : ∀ c H, Coverage S det (p c) H)
    (e : (V × (Fin B → A)) ≃ ((C → K) × ((I → A) × (Fin n → A))))
    (H : V → I → A)
    (baseline : ∀ x v, (e (x,v)).2.1 = H x)
    (coins : Set C) (slots : Set Nat)
    (split : ∀ x v w, Round141.SameRest coins slots
      (e (x,v)).1 (e (x,w)).1
      (Round141.extend default (e (x,v)).2.2) (Round141.extend default (e (x,w)).2.2))
    (ao : ∀ x, AddressOnlyOffAlias coins slots S (H x) p)
    (windows : I → List A)
    (mapCarrier : ∀ x (v : (Fin B → A)) i,
      Round139.Hidden S det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
        (Round139.freshCache S
          (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).1) i →
      ∃ k, v k ∈ windows i)
    (budget : ∀ x (v : (Fin B → A)),
      ((eval (Round139.programmed det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
        (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
          (eval (H x) pre).2)).1.flatMap (fun r => windows r.1)).length ≤ W)
    (range : W < Fintype.card A) :
    mean (fun c : C → K => mean (fun base : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual base pre (p c) post))) ≤
      ((W:ℚ)*B/(Fintype.card A-(W:ℚ))) +
      mean (fun c : C → K => mean (fun base : I → A => mean (fun u : Fin n → A =>
        Round146.score (fun _ : Unit => Round146.Bad S base (Round141.extend default u) pre (p c)) ()))) := by
  let f := fun (q : (C → K) × ((I → A) × (Fin n → A))) =>
    if ¬Round146.Alias S q.2.1 (Round141.extend default q.2.2) (p q.1) ∧
      Hit S det q.2.1 (run S q.2.1 (Round141.extend default q.2.2) (p q.1))
      (post (run S q.2.1 (Round141.extend default q.2.2) (p q.1)).2 (eval q.2.1 pre).2)
      then (1:ℚ) else 0
  have transfer := avg_le _ _ (fun c =>
    actual_hidden_transfer S default n pre (p c) post det (bounded c) (valid c) (coverage c))
  simp only [avg_plus] at transfer
  have law := placement_law n e f
  have hitBound : mean (fun x => mean (fun v : (Fin B → A) => f (e (x,v)))) ≤ (W:ℚ)*B/(Fintype.card A-(W:ℚ)) := by
    refine (avg_le _ (fun _ : V => (W:ℚ)*B/(Fintype.card A-(W:ℚ))) (fun x => ?_)).trans (le_of_eq (mean_const _))
    have h := fresh_hit_bound (fun _ : Unit => (1:ℚ)) (by simp) (by simp) B W
      coins slots (fun _ v => (e (x,v)).1)
      (fun _ v => Round141.extend default (e (x,v)).2.2)
      (fun _ v w => split x v w) S (fun _ => H x) p (fun _ => ao x) det
      (fun _ pi => post pi (eval (H x) pre).2) windows
      (fun _ v => mapCarrier x v) (fun _ v => budget x v) range
    simpa only [Finset.univ_unique,Finset.sum_singleton,one_mul,f,Hit,baseline] using h
  rw [law] at hitBound
  dsimp only [f] at hitBound
  apply le_trans transfer
  exact add_le_add hitBound (le_refl _)

/-- MODEL theorem for the actual memoised game. Independent uniform coins,
baseline and finite honest tape are reindexed by an explicit equivalence.
Safe Hit is bounded before adding the single Alias-or-PreAny mass. All alphabets remain parameters. -/
theorem actual_hidden_two_kind_bound
    [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype C] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype V] [Nonempty V]
    (S : I → Prop) (default : A) (n B₁ B₂ W₁ W₂ : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (bounded : ∀ c, Round146.Bounded n (p c))
    (valid : ∀ c, Round146.Valid (p c) (fun _ => False))
    (coverage : ∀ c H, Coverage S det (p c) H)
    (e : (V × ((Fin B₁ → A) × (Fin B₂ → K))) ≃ ((C → K) × ((I → A) × (Fin n → A))))
    (H : V → I → A)
    (baseline : ∀ x v, (e (x,v)).2.1 = H x)
    (coins : Set C) (slots : Set Nat)
    (split : ∀ x v w, Round141.SameRest coins slots
      (e (x,v)).1 (e (x,w)).1
      (Round141.extend default (e (x,v)).2.2) (Round141.extend default (e (x,w)).2.2))
    (ao : ∀ x, AddressOnlyOffAlias coins slots S (H x) p)
    (windows₁ : I → List A) (windows₂ : I → List K)
    (mapCarrier : ∀ x (v : ((Fin B₁ → A) × (Fin B₂ → K))) i,
      Round139.Hidden S det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
        (Round139.freshCache S
          (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).1) i →
      (∃ k, v.1 k ∈ windows₁ i) ∨ (∃ k, v.2 k ∈ windows₂ i))
    (budget₁ : ∀ x (v : ((Fin B₁ → A) × (Fin B₂ → K))),
      ((eval (Round139.programmed det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
        (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
          (eval (H x) pre).2)).1.flatMap (fun r => windows₁ r.1)).length ≤ W₁)
    (budget₂ : ∀ x (v : ((Fin B₁ → A) × (Fin B₂ → K))),
      ((eval (Round139.programmed det
        (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2 (H x))
        (post (run S (H x) (Round141.extend default (e (x,v)).2.2) (p (e (x,v)).1)).2
          (eval (H x) pre).2)).1.flatMap (fun r => windows₂ r.1)).length ≤ W₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
    mean (fun c : C → K => mean (fun base : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual base pre (p c) post))) ≤
      ((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      mean (fun c : C → K => mean (fun base : I → A => mean (fun u : Fin n → A =>
        Round146.score (fun _ : Unit => Round146.Bad S base (Round141.extend default u) pre (p c)) ()))) := by
  let f := fun (q : (C → K) × ((I → A) × (Fin n → A))) =>
    if ¬Round146.Alias S q.2.1 (Round141.extend default q.2.2) (p q.1) ∧
      Hit S det q.2.1 (run S q.2.1 (Round141.extend default q.2.2) (p q.1))
      (post (run S q.2.1 (Round141.extend default q.2.2) (p q.1)).2 (eval q.2.1 pre).2)
      then (1:ℚ) else 0
  have transfer := avg_le _ _ (fun c =>
    actual_hidden_transfer S default n pre (p c) post det (bounded c) (valid c) (coverage c))
  simp only [avg_plus] at transfer
  have law := placement_law n e f
  have hitBound : mean (fun x => mean (fun v : ((Fin B₁ → A) × (Fin B₂ → K)) => f (e (x,v)))) ≤ (W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ)) := by
    refine (avg_le _ (fun _ : V => (W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) (fun x => ?_)).trans (le_of_eq (mean_const _))
    have h := two_kind_window_bound B₁ B₂ W₁ W₂ coins slots
      (fun v w => (e (x,(v,w))).1)
      (fun v w => Round141.extend default (e (x,(v,w))).2.2)
      (fun v w v' w' => split x (v,w) (v',w')) S (H x) p (ao x) det
      (fun pi => post pi (eval (H x) pre).2) windows₁ windows₂
      (fun v w => mapCarrier x (v,w))
      (fun v w => budget₁ x (v,w)) (fun v w => budget₂ x (v,w)) range₁ range₂
    rw [← mean_prod] at h
    simpa only [f,Hit,baseline] using h
  rw [law] at hitBound
  dsimp only [f] at hitBound
  apply le_trans transfer
  exact add_le_add hitBound (le_refl _)

#print axioms placement_law
#print axioms actual_hidden_bound
#print axioms actual_hidden_two_kind_bound
end AspisRR.Round148
