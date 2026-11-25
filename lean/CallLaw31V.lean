import ComposeTerminal31P

/-! Pass 37 (CallLaw31V).  NEW file; imports ComposeTerminal31P only; no existing file edited.
Generic bounded-call lemmas for `call31` / `callLaw31` that do NOT need the per-attempt target law to be the law of a tape
function.  Setting: a tape space X with the uniform weight, attempt functions g k : X -> O, a retry predicate r, a "good"
predicate on X, and target laws v k : O -> Q.  `SplitLaw good (g k) (v k)` says that v k contains the good part of the push of
g k and exceeds it only by a nonnegative remainder of total mass at most that of the not-good tapes.  Then the call law of
the targets is sandwiched by the tape masses of the "all executed attempts good" event (call_mass_ge31V), and of the event
"some executed attempt is not good, or the event holds" (call_mass_le31V).  Used to restate the composition without a
validity premise at not-good (pole) challenges. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.CallLaw31V
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot PTOP.CallLawPivot PTOP.ComposeTerminal31P
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- Every executed attempt (all earlier attempts of the call retried) is good. -/
def GE {X O : Type} (g : Nat → X → O) (r : O → Prop) (good : X → Prop) (n k : Nat) (t : Fin n → X) : Prop :=
  ∀ i : Fin n, (∀ i' : Fin n, i'.val < i.val → r (g (k + i'.val) (t i'))) → good (t i)

theorem GE_cons {X O : Type} (g : Nat → X → O) (r : O → Prop) (good : X → Prop) (n k : Nat) (x : X)
    (t : Fin n → X) :
    GE g r good (n+1) k (Fin.cons x t) ↔ good x ∧ (r (g k x) → GE g r good n (k+1) t) := by
  constructor
  · intro h
    have h0 : good x := by
      have := h 0 (fun i' hi' => absurd hi' (by simp))
      simpa using this
    refine ⟨h0, fun hr j hj => ?_⟩
    have := h j.succ (fun i' hi' => by
      rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨i'', rfl⟩
      · simpa using hr
      · have h1 := hj i'' (by simpa [Fin.val_succ] using hi')
        have e : k + (i''.val + 1) = k + 1 + i''.val := by omega
        simpa [Fin.cons_succ, Fin.val_succ, e] using h1)
    simpa using this
  · rintro ⟨h0, h1⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro _; simpa using h0
    · intro hp
      have hr : r (g k x) := by
        have := hp 0 (by simp [Fin.succ_pos])
        simpa using this
      have := h1 hr j (fun i' hi' => by
        have h2 := hp i'.succ (by simpa [Fin.val_succ] using hi')
        have e : k + (i'.val + 1) = k + 1 + i'.val := by omega
        simpa [Fin.cons_succ, Fin.val_succ, e] using h2)
      simpa using this

theorem call31_cons {X O : Type} (g : Nat → X → O) (r : O → Prop) (n k : Nat) (x : X) (t : Fin n → X) :
    call31 g r (n+1) k (Fin.cons x t) =
      if r (g k x) then (call31 g r n (k+1) t).map (fun z => (z.1.succ, z.2)) else some (0, g k x) := by
  simp only [call31, Fin.cons_zero, Fin.tail_cons]

/-- One step of the call law, at the level of event masses. -/
theorem mass_callLaw31_succ {O : Type} [Fintype O] (v : Nat → O → ℚ) (r : O → Prop) (n k : Nat)
    (e : CallLawPivot.Publication O (n+1) → Prop) :
    mass (callLaw31 v r (n+1) k) e =
      (∑ o, if r o then 0 else if e (some (0, o)) then v k o else 0) +
      rho (v k) r * mass (callLaw31 v r n (k+1)) (fun z => e (z.map (fun p => (p.1.succ, p.2)))) := by
  unfold mass
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_succ, callLaw31, Fin.cases_zero,
    Fin.cases_succ, Option.map_none, Option.map_some]
  simp only [Finset.mul_sum, mul_add, mul_ite, mul_zero]
  have e1 : (∑ o, if e (some (0, o)) then (if r o then (0:ℚ) else v k o) else 0) =
      ∑ o, if r o then 0 else if e (some (0, o)) then v k o else 0 := by
    apply Finset.sum_congr rfl; intro o _
    by_cases h1 : r o <;> by_cases h2 : e (some (0, o)) <;> simp [h1, h2]
  rw [e1]
  ring

theorem avg_push {X O : Type} [Fintype X] [Nonempty X] [Fintype O] (good : X → Prop) (g : X → O) (ψ : O → ℚ) :
    average (fun x => if good x then ψ (g x) else 0) =
      ∑ o, mass (uniform : X → ℚ) (fun x => good x ∧ g x = o) * ψ o := by
  unfold average mass uniform
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : good x
  · simp [hx, div_eq_mul_inv, mul_comm]
  · simp [hx]

theorem avg_push_not {X O : Type} [Fintype X] [Nonempty X] [Fintype O] (good : X → Prop) (g : X → O) (ψ : O → ℚ) :
    average (fun x => if good x then ψ (g x) else 1) =
      (∑ o, mass (uniform : X → ℚ) (fun x => good x ∧ g x = o) * ψ o) + mass (uniform : X → ℚ) (fun x => ¬ good x) := by
  rw [← avg_push, mass_uniform_average, ← average_add]
  apply congrArg average
  funext x
  by_cases hx : good x <;> simp [hx]

/-- Nonnegativity of the call law masses. -/
theorem call_mass_nonneg31V {O : Type} [Fintype O] (v : Nat → O → ℚ) (r : O → Prop) (hv : ∀ k o, 0 ≤ v k o) :
    ∀ (n k : Nat) (e : CallLawPivot.Publication O n → Prop), 0 ≤ mass (callLaw31 v r n k) e := by
  intro n
  induction n with
  | zero =>
    intro k e
    unfold mass
    simp only [Fintype.sum_option, callLaw31]
    simp
    split_ifs <;> simp
  | succ n ih =>
    intro k e
    rw [mass_callLaw31_succ]
    have hr : 0 ≤ rho (v k) r := mass_nonneg _ (hv k) _
    refine add_nonneg (Finset.sum_nonneg (fun o _ => ?_)) (mul_nonneg hr (ih (k+1) _))
    split_ifs <;> simp [hv k o]

/-- Upper bound 1 for sub-probability targets. -/
theorem call_mass_le_one31V {O : Type} [Fintype O] (v : Nat → O → ℚ) (r : O → Prop) (hv : ∀ k o, 0 ≤ v k o)
    (h1 : ∀ k, ∑ o, v k o ≤ 1) :
    ∀ (n k : Nat) (e : CallLawPivot.Publication O n → Prop), mass (callLaw31 v r n k) e ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro k e
    unfold mass
    simp only [Fintype.sum_option, callLaw31]
    simp
    split_ifs <;> simp
  | succ n ih =>
    intro k e
    rw [mass_callLaw31_succ]
    have hr : 0 ≤ rho (v k) r := mass_nonneg _ (hv k) _
    have hA : (∑ o, if r o then (0:ℚ) else if e (some (0, o)) then v k o else 0) ≤ ∑ o, if r o then (0:ℚ) else v k o := by
      apply Finset.sum_le_sum; intro o _
      split_ifs <;> simp [hv k o]
    have hT := ih (k+1) (fun z => e (z.map (fun p => (p.1.succ, p.2))))
    have hrho : rho (v k) r * mass (callLaw31 v r n (k+1)) (fun z => e (z.map (fun p => (p.1.succ, p.2)))) ≤ rho (v k) r := by
      calc _ ≤ rho (v k) r * 1 := mul_le_mul_of_nonneg_left hT hr
        _ = _ := mul_one _
    have hsum : (∑ o, if r o then (0:ℚ) else v k o) + rho (v k) r = ∑ o, v k o := by
      unfold rho mass
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro o _
      split_ifs <;> simp
    linarith [h1 k]

/-- The target laws split along `good`. -/
def SplitLaw {X O : Type} [Fintype X] [Nonempty X] [Fintype O] (good : X → Prop) (gk : X → O) (vk : O → ℚ) : Prop :=
  (∀ o, mass (uniform : X → ℚ) (fun x => good x ∧ gk x = o) ≤ vk o) ∧
  ∃ ν : O → ℚ, (∀ o, 0 ≤ ν o) ∧ (∑ o, ν o ≤ mass (uniform : X → ℚ) (fun x => ¬ good x)) ∧
    ∀ o, vk o ≤ mass (uniform : X → ℚ) (fun x => good x ∧ gk x = o) + ν o

section Bounds
variable {X O : Type} [Fintype X] [Nonempty X] [Fintype O]
  (g : Nat → X → O) (r : O → Prop) (good : X → Prop) (v : Nat → O → ℚ)

theorem call_mass_ge31V (hs : ∀ k, SplitLaw good (g k) (v k)) :
    ∀ (n k : Nat) (e : CallLawPivot.Publication O n → Prop),
      mass (uniform : (Fin n → X) → ℚ) (fun t => GE g r good n k t ∧ e (call31 g r n k t)) ≤
        mass (callLaw31 v r n k) e := by
  have hlow : ∀ k o, mass (uniform : X → ℚ) (fun x => good x ∧ g k x = o) ≤ v k o := fun k o => (hs k).1 o
  have hv : ∀ k o, 0 ≤ v k o := fun k o =>
    (mass_nonneg _ (fun _ => uniform_nonneg _) _).trans (hlow k o)
  intro n
  induction n with
  | zero =>
    intro k e
    rw [mass_uniform_average]
    unfold mass
    simp only [Fintype.sum_option, callLaw31, call31]
    simp [GE]
    split_ifs <;> simp [average_const]
  | succ n ih =>
    intro k e
    rw [mass_callLaw31_succ]
    set e' : CallLawPivot.Publication O n → Prop := fun z => e (z.map (fun p => (p.1.succ, p.2))) with he'
    set Mn := mass (uniform : (Fin n → X) → ℚ) (fun t => GE g r good n (k+1) t ∧ e' (call31 g r n (k+1) t)) with hMn
    have hMn0 : 0 ≤ Mn := mass_nonneg _ (fun _ => uniform_nonneg _) _
    have hL : mass (uniform : (Fin (n+1) → X) → ℚ) (fun t => GE g r good (n+1) k t ∧ e (call31 g r (n+1) k t)) =
        ∑ o, mass (uniform : X → ℚ) (fun x => good x ∧ g k x = o) *
          (if r o then Mn else if e (some (0, o)) then 1 else 0) := by
      rw [mass_uniform_average, average_tape_succ, ← avg_push]
      apply congrArg average
      funext x
      by_cases hx : good x
      · simp only [hx, ite_true]
        by_cases hr : r (g k x)
        · have : ∀ t : Fin n → X, ((GE g r good (n+1) k (Fin.cons x t) ∧ e (call31 g r (n+1) k (Fin.cons x t))) ↔
              (GE g r good n (k+1) t ∧ e' (call31 g r n (k+1) t))) := by
            intro t
            rw [GE_cons, call31_cons]
            simp [hx, hr, he']
          simp only [this, hr, ite_true]
          rw [hMn, mass_uniform_average]
          apply congrArg average; funext t
          by_cases h : GE g r good n (k+1) t ∧ e' (call31 g r n (k+1) t) <;> simp [h]
        · have : ∀ t : Fin n → X, ((GE g r good (n+1) k (Fin.cons x t) ∧ e (call31 g r (n+1) k (Fin.cons x t))) ↔
              e (some (0, g k x))) := by
            intro t
            rw [GE_cons, call31_cons]
            simp [hx, hr]
          simp only [this, hr, ite_false]
          by_cases he : e (some (0, g k x)) <;> simp [he, average_const]
      · have : ∀ t : Fin n → X, ¬ (GE g r good (n+1) k (Fin.cons x t) ∧ e (call31 g r (n+1) k (Fin.cons x t))) := by
          intro t h
          exact hx ((GE_cons g r good n k x t).mp h.1).1
        simp [hx, this, average_const]
    rw [hL]
    have hρ : 0 ≤ rho (v k) r := mass_nonneg _ (hv k) _
    have step : (∑ o, mass (uniform : X → ℚ) (fun x => good x ∧ g k x = o) *
          (if r o then Mn else if e (some (0, o)) then 1 else 0)) ≤
        ∑ o, v k o * (if r o then Mn else if e (some (0, o)) then 1 else 0) := by
      apply Finset.sum_le_sum; intro o _
      apply mul_le_mul_of_nonneg_right (hlow k o)
      split_ifs <;> simp [hMn0]
    have split : (∑ o, v k o * (if r o then Mn else if e (some (0, o)) then 1 else 0)) =
        (∑ o, if r o then 0 else if e (some (0, o)) then v k o else 0) + rho (v k) r * Mn := by
      unfold rho mass
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro o _
      by_cases h1 : r o <;> by_cases h2 : e (some (0, o)) <;> simp [h1, h2]
    have ihm := ih (k+1) e'
    have hr2 : rho (v k) r * Mn ≤ rho (v k) r * mass (callLaw31 v r n (k+1)) e' :=
      mul_le_mul_of_nonneg_left ihm hρ
    linarith

theorem sum_chi31V (good : X → Prop) (gk : X → O) :
    ∑ o, mass (uniform : X → ℚ) (fun x => good x ∧ gk x = o) = mass (uniform : X → ℚ) good := by
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  by_cases hx : good x <;> simp [hx]

theorem mass_split31V (good : X → Prop) :
    mass (uniform : X → ℚ) good + mass (uniform : X → ℚ) (fun x => ¬ good x) = 1 := by
  rw [mass_uniform_average, mass_uniform_average, ← average_add]
  calc average (fun x => _) = average (fun _ : X => (1:ℚ)) :=
        congrArg average (funext fun x => by by_cases hx : good x <;> simp [hx])
    _ = 1 := average_const 1

theorem splitlaw_sum_le31V (gk : X → O) (vk : O → ℚ) (hs : SplitLaw good gk vk) : ∑ o, vk o ≤ 1 := by
  obtain ⟨_, ν, _, hν1, hup⟩ := hs
  have h1 : ∑ o, vk o ≤ ∑ o, (mass (uniform : X → ℚ) (fun x => good x ∧ gk x = o) + ν o) :=
    Finset.sum_le_sum (fun o _ => hup o)
  rw [Finset.sum_add_distrib, sum_chi31V] at h1
  have := mass_split31V good
  linarith

theorem call_mass_le31V (hs : ∀ k, SplitLaw good (g k) (v k)) :
    ∀ (n k : Nat) (e : CallLawPivot.Publication O n → Prop),
      mass (callLaw31 v r n k) e ≤
        mass (uniform : (Fin n → X) → ℚ) (fun t => ¬ GE g r good n k t ∨ e (call31 g r n k t)) := by
  have hlow : ∀ k o, mass (uniform : X → ℚ) (fun x => good x ∧ g k x = o) ≤ v k o := fun k o => (hs k).1 o
  have hv : ∀ k o, 0 ≤ v k o := fun k o =>
    (mass_nonneg _ (fun _ => uniform_nonneg _) _).trans (hlow k o)
  have hm : ∀ k, ∑ o, v k o ≤ 1 := fun k => splitlaw_sum_le31V good (g k) (v k) (hs k)
  choose ν hν0 hν1 hup using fun k => (hs k).2
  intro n
  induction n with
  | zero =>
    intro k e
    rw [mass_uniform_average]
    unfold mass
    simp only [Fintype.sum_option, callLaw31, call31]
    simp [GE]
    split_ifs <;> simp [average_const]
  | succ n ih =>
    intro k e
    rw [mass_callLaw31_succ]
    set e' : CallLawPivot.Publication O n → Prop := fun z => e (z.map (fun p => (p.1.succ, p.2))) with he'
    set Un := mass (uniform : (Fin n → X) → ℚ) (fun t => ¬ GE g r good n (k+1) t ∨ e' (call31 g r n (k+1) t)) with hUn
    have hUn0 : 0 ≤ Un := mass_nonneg _ (fun _ => uniform_nonneg _) _
    have hL : mass (uniform : (Fin (n+1) → X) → ℚ) (fun t => ¬ GE g r good (n+1) k t ∨ e (call31 g r (n+1) k t)) =
        (∑ o, mass (uniform : X → ℚ) (fun x => good x ∧ g k x = o) *
          (if r o then Un else if e (some (0, o)) then 1 else 0)) + mass (uniform : X → ℚ) (fun x => ¬ good x) := by
      rw [mass_uniform_average, average_tape_succ, ← avg_push_not]
      apply congrArg average
      funext x
      by_cases hx : good x
      · simp only [hx, ite_true]
        by_cases hr : r (g k x)
        · have : ∀ t : Fin n → X, ((¬ GE g r good (n+1) k (Fin.cons x t) ∨ e (call31 g r (n+1) k (Fin.cons x t))) ↔
              (¬ GE g r good n (k+1) t ∨ e' (call31 g r n (k+1) t))) := by
            intro t
            rw [GE_cons, call31_cons]
            simp [hx, hr, he']
          simp only [this, hr, ite_true]
          rw [hUn, mass_uniform_average]
          apply congrArg average; funext t
          by_cases h : ¬ GE g r good n (k+1) t ∨ e' (call31 g r n (k+1) t) <;> simp [h]
        · have : ∀ t : Fin n → X, ((¬ GE g r good (n+1) k (Fin.cons x t) ∨ e (call31 g r (n+1) k (Fin.cons x t))) ↔
              e (some (0, g k x))) := by
            intro t
            rw [GE_cons, call31_cons]
            simp [hx, hr]
          simp only [this, hr, ite_false]
          by_cases he : e (some (0, g k x)) <;> simp [he, average_const]
      · have : ∀ t : Fin n → X, (¬ GE g r good (n+1) k (Fin.cons x t) ∨ e (call31 g r (n+1) k (Fin.cons x t))) := by
          intro t
          left
          intro h
          exact hx ((GE_cons g r good n k x t).mp h).1
        simp [hx, this, average_const]
    rw [hL]
    have hT0 : 0 ≤ mass (callLaw31 v r n (k+1)) e' := call_mass_nonneg31V v r hv n (k+1) e'
    have hT1 : mass (callLaw31 v r n (k+1)) e' ≤ 1 := call_mass_le_one31V v r hv hm n (k+1) e'
    have ihm := ih (k+1) e'
    set T' := mass (callLaw31 v r n (k+1)) e' with hT'
    have point : ∀ o, (if r o then (0:ℚ) else if e (some (0, o)) then v k o else 0) + (if r o then v k o else 0) * T' ≤
        mass (uniform : X → ℚ) (fun x => good x ∧ g k x = o) * (if r o then Un else if e (some (0, o)) then 1 else 0) + ν k o := by
      intro o
      have c0 : 0 ≤ mass (uniform : X → ℚ) (fun x => good x ∧ g k x = o) := mass_nonneg _ (fun _ => uniform_nonneg _) _
      have hu := hup k o
      have hn := hν0 k o
      by_cases h1 : r o
      · simp only [h1, ite_true, zero_add]
        have a1 : v k o * T' ≤ (mass (uniform : X → ℚ) (fun x => good x ∧ g k x = o) + ν k o) * T' :=
          mul_le_mul_of_nonneg_right hu hT0
        have a2 : mass (uniform : X → ℚ) (fun x => good x ∧ g k x = o) * T' ≤
            mass (uniform : X → ℚ) (fun x => good x ∧ g k x = o) * Un := mul_le_mul_of_nonneg_left ihm c0
        have a3 : ν k o * T' ≤ ν k o := by nlinarith
        nlinarith
      · by_cases h2 : e (some (0, o))
        · simp only [h1, h2, ite_true, ite_false, zero_mul, add_zero]
          nlinarith
        · simp only [h1, h2, ite_false, zero_mul, add_zero, mul_zero, zero_add]
          exact hn
    have hsum : (∑ o, if r o then (0:ℚ) else if e (some (0, o)) then v k o else 0) + rho (v k) r * T' =
        ∑ o, ((if r o then (0:ℚ) else if e (some (0, o)) then v k o else 0) + (if r o then v k o else 0) * T') := by
      unfold rho mass
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    rw [hsum]
    calc _ ≤ ∑ o, (mass (uniform : X → ℚ) (fun x => good x ∧ g k x = o) *
            (if r o then Un else if e (some (0, o)) then 1 else 0) + ν k o) := Finset.sum_le_sum (fun o _ => point o)
      _ = (∑ o, mass (uniform : X → ℚ) (fun x => good x ∧ g k x = o) *
            (if r o then Un else if e (some (0, o)) then 1 else 0)) + ∑ o, ν k o := Finset.sum_add_distrib
      _ ≤ _ := by linarith [hν1 k]

end Bounds

end PTOP.CallLaw31V
end
