import AspisRR147Programmed

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round147
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round139 (touched)
attribute [local instance] Classical.propDecidable
variable {I A O R : Type} [DecidableEq I]

/-- Original modes, with a flag precisely when this ask uses its tape slot.
CACHE misses abort; successful CACHE/MEMO hits discard the slot. Shared asks
also discard it. The index advances on every successful ask. -/
def trace (S : I → Prop) (H : I → A) (u : Nat → A) :
    Round146.Code I A O → Table I A → Nat → List (Round146.Mode × Bool)
  | .done _, _, _ => []
  | .ask m i k, own, j =>
    let hit := fun a => (m,false) :: trace S H u (k a) own (j+1)
    let renew := fun _ : Unit =>
      let a := if S i then H i else u j
      (m,decide (¬S i)) :: trace S H u (k a) (put own i a) (j+1)
    match m with
    | .cache => match own i with | none => [] | some a => hit a
    | .memo => match own i with | none => renew () | some a => hit a
    | .renew => renew ()

abbrev run (S : I → Prop) (H : I → A) (u : Nat → A) (p : Round146.Code I A O) :=
  Round146.fresh S H (fun _ => none) u p

/-- Structural carrier-oblivious mode selection. Compare two honest runs
with only designated carrier inputs changed. No suffix, event or probability
occurs. In addition to the round-141 observations, retain ORIGINAL modes.
A designated tape carrier MUST actually be consumed, never a discarded slot. -/
def AddressOnly {C K : Type} (coins : Set C) (slots : Set Nat)
    (S : I → Prop) (H : I → A) (p : (C → K) → Round146.Code I A O) : Prop :=
  (∀ c d u v, Round141.SameRest coins slots c d u v →
    let r := run S H u (p c)
    let s := run S H v (p d)
    r.2 = s.2 ∧ r.1.length = s.1.length ∧
    r.1.map (fun x => decide (S x.1)) = s.1.map (fun x => decide (S x.1)) ∧
    (∀ j, j ∉ slots → r.1[j]?.map Prod.snd = s.1[j]?.map Prod.snd) ∧
    (trace S H u (p c) (fun _ => none) 0).map Prod.fst =
      (trace S H v (p d) (fun _ => none) 0).map Prod.fst) ∧
  (∀ c u j, j ∈ slots →
    ((trace S H u (p c) (fun _ => none) 0)[j]?).map Prod.snd = some true)

theorem programmed_blind {C K : Type} (coins : Set C) (slots : Set Nat)
    (S : I → Prop) (H : I → A) (p : (C → K) → Round146.Code I A O)
    (det : Option O → I → Option A) (suffix : Option O → Program I A R)
    (structureOnly : AddressOnly coins slots S H p)
    (c d : C → K) (u v : Nat → A) (rest : Round141.SameRest coins slots c d u v) :
    eval (Round139.programmed det (run S H u (p c)).2 H) (suffix (run S H u (p c)).2) =
    eval (Round139.programmed det (run S H v (p d)).2 H) (suffix (run S H v (p d)).2) := by
  rw [(structureOnly.1 c d u v rest).1]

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
    (structureOnly : ∀ x, AddressOnly coinSet tapeSet shared (H x) p)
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
      if touched (Round139.Hidden shared det
          (run shared (H x) (tapeInput x v) (p (coinInput x v))).2
          (Round139.freshCache shared (run shared (H x) (tapeInput x v) (p (coinInput x v))).1))
        (Round139.programmed det (run shared (H x) (tapeInput x v) (p (coinInput x v))).2 (H x))
        (suffix x (run shared (H x) (tapeInput x v) (p (coinInput x v))).2)
      then (1:ℚ) else 0)) ≤ (W:ℚ)*B/(Fintype.card A-(W:ℚ)) := by
  let ref : Fin B → A := fun _ => Classical.choice (inferInstance : Nonempty A)
  let honestRun := fun x v => run shared (H x) (tapeInput x v) (p (coinInput x v))
  let sim := fun x v => eval (Round139.programmed det (honestRun x v).2 (H x))
    (suffix x (honestRun x v).2)
  have blind : ∀ x v, sim x v = sim x ref := by
    intro x v
    exact programmed_blind coinSet tapeSet shared (H x) p det (suffix x)
      (structureOnly x) _ _ _ _ (split x v ref)
  have bound := Round141.hidden_window_bound weight positive normalized B W
    (fun x => sim x ref)
    (fun x v => Round139.Hidden shared det (honestRun x v).2 (Round139.freshCache shared (honestRun x v).1))
    windows mapCarrier (fun x => budget x ref) range
  convert bound using 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply mean_congr
  intro v
  change (if touched _ _ _ then (1:ℚ) else 0) = _
  rw [Round141.touched_log]
  change (if ∃ i a, (i,a) ∈ (sim x v).1 ∧ _ then (1:ℚ) else 0) = _
  simp only [blind x v]
  rfl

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
    (ao : AddressOnly coins slots S H p)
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
      if touched (Round139.Hidden S det (run S H (ti v w) (p (ci v w))).2
        (Round139.freshCache S (run S H (ti v w) (p (ci v w))).1))
        (Round139.programmed det (run S H (ti v w) (p (ci v w))).2 H)
        (post (run S H (ti v w) (p (ci v w))).2) then (1:ℚ) else 0)) ≤
      (W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ)) := by
  let v₀ : Fin B₁ → A := fun _ => Classical.choice inferInstance
  let w₀ : Fin B₂ → K := fun _ => Classical.choice inferInstance
  let sim := fun v w => eval (Round139.programmed det (run S H (ti v w) (p (ci v w))).2 H)
    (post (run S H (ti v w) (p (ci v w))).2)
  have blind : ∀ v w, sim v w = sim v₀ w₀ := fun v w =>
    programmed_blind coins slots S H p det post ao _ _ _ _ (split v w v₀ w₀)
  have h := Round141.two_kind_window_bound B₁ B₂ W₁ W₂ (sim v₀ w₀)
    (fun v w => Round139.Hidden S det (run S H (ti v w) (p (ci v w))).2
      (Round139.freshCache S (run S H (ti v w) (p (ci v w))).1))
    windows₁ windows₂ mapCarrier (budget₁ v₀ w₀) (budget₂ v₀ w₀) range₁ range₂
  convert h using 1
  apply mean_congr; intro v
  apply mean_congr; intro w
  rw [Round141.touched_log]
  change (if ∃ i a, (i,a) ∈ (sim v w).1 ∧ _ then (1:ℚ) else 0) = _
  simp only [blind v w]

#print axioms programmed_blind
#print axioms fresh_hit_bound
#print axioms two_kind_window_bound
end AspisRR.Round147
