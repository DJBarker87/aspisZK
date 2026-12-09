import ComposeTerminal31P
import AspisCompleteV2Row8

/-! Row 15, the cap of 8. In the privacy lane's independent attempt model the call is
`ComposeTerminal31P.call31 f retry n k` on a tape `Fin n → X` with the uniform law (one independent slice per
attempt, attempt `j` using `f (k+j)`); `call_product31` is its exact product law. Here: the event "no publication
after n attempts" (all n attempts retried) has mass the PRODUCT of the per-attempt refusal masses, hence at most
`ρ^n` when each is at most ρ; and a per-attempt refusal mass is at most the sum over any list of events that
cover the refusals (union bound). Assumed: the staged/independent model (the transfer to the real sequential run
is `approx_model46` off `BadT38`, not re-proved here), uniformity of each slice, and a COVER of the retried outcomes
by the listed events. Nothing here bounds any listed event. -/
set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators
namespace AspisRefine.CompleteV2Refusal
open PTOP.PrivacyGame PTOP.T1AssemblyPivot PTOP.CallLawPivot PTOP.ComposeTerminal31P

theorem exhaust_mass_eq {X O : Type} [Fintype X] [Nonempty X] [Fintype O]
    (f : Nat → X → O) (r : O → Prop) (n k : Nat) :
    mass (uniform : (Fin n → X) → ℚ) (fun t => call31 f r n k t = none) =
      callLaw31 (fun j => push uniform (f j)) r n k none := by
  have h := congrFun (call_product31 f r n k) none
  exact h

theorem callLaw31_none_prod {O : Type} [Fintype O] (w : Nat → O → ℚ) (r : O → Prop) (n k : Nat) :
    callLaw31 w r n k none = ∏ j ∈ Finset.range n, rho (w (k + j)) r := by
  induction n generalizing k with
  | zero => simp [callLaw31]
  | succ n ih =>
    rw [callLaw31, ih (k+1), Finset.prod_range_succ']
    simp only [Nat.add_zero, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    congr 2
    omega

/-- All n attempts refused: the product of the per-attempt refusal masses. -/
theorem exhaust_mass_prod {X O : Type} [Fintype X] [Nonempty X] [Fintype O]
    (f : Nat → X → O) (r : O → Prop) (n k : Nat) :
    mass (uniform : (Fin n → X) → ℚ) (fun t => call31 f r n k t = none) =
      ∏ j ∈ Finset.range n, mass (uniform : X → ℚ) (fun x => r (f (k + j) x)) := by
  rw [exhaust_mass_eq, callLaw31_none_prod]
  apply Finset.prod_congr rfl
  intro j _
  unfold rho
  rw [push_event]

theorem prod_le_pow_aux (a : Nat → ℚ) (ρ : ℚ) (n : Nat) (h0 : ∀ j, 0 ≤ a j)
    (h1 : ∀ j < n, a j ≤ ρ) : ∏ j ∈ Finset.range n, a j ≤ ρ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have hn : 0 ≤ ∏ j ∈ Finset.range n, a j := Finset.prod_nonneg (fun j _ => h0 j)
    have hρ : 0 ≤ ρ := le_trans (h0 n) (h1 n (Nat.lt_succ_self n))
    exact mul_le_mul (ih (fun j hj => h1 j (Nat.lt_succ_of_lt hj))) (h1 n (Nat.lt_succ_self n)) (h0 n)
      (pow_nonneg hρ n)

theorem exhaust_le_pow {X O : Type} [Fintype X] [Nonempty X] [Fintype O]
    (f : Nat → X → O) (r : O → Prop) (n k : Nat) (ρ : ℚ)
    (h : ∀ j < n, mass (uniform : X → ℚ) (fun x => r (f (k + j) x)) ≤ ρ) :
    mass (uniform : (Fin n → X) → ℚ) (fun t => call31 f r n k t = none) ≤ ρ ^ n := by
  rw [exhaust_mass_prod]
  have hnn : ∀ j, 0 ≤ mass (uniform : X → ℚ) (fun x => r (f (k + j) x)) := fun j =>
    mass_nonneg _ (fun x => by unfold uniform; positivity) _
  exact prod_le_pow_aux (fun j => mass (uniform : X → ℚ) (fun x => r (f (k + j) x))) ρ n hnn h

/-- Union bound over a list of events covering the retried outcomes. -/
theorem mass_list_union {X : Type} [Fintype X] (w : X → ℚ) (hw : ∀ x, 0 ≤ w x)
    (L : List (X → Prop)) :
    mass w (fun x => ∃ e ∈ L, e x) ≤ (L.map (mass w)).sum := by
  induction L with
  | nil => simp [mass]
  | cons e L ih =>
    have h1 : mass w (fun x => ∃ e' ∈ e :: L, e' x) ≤ mass w (fun x => e x ∨ ∃ e' ∈ L, e' x) :=
      mass_mono w hw (fun x hx => by
        obtain ⟨e', he', hx'⟩ := hx
        rcases List.mem_cons.mp he' with rfl | h
        · exact Or.inl hx'
        · exact Or.inr ⟨e', h, hx'⟩)
    have h2 := mass_union w hw e (fun x => ∃ e' ∈ L, e' x)
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- The cap bound from class bounds: if every retried outcome of every attempt lies in one of the listed
events, and the listed events have mass at most `bound` per attempt, the call exhausts with mass at most
`bound^n`. -/
theorem exhaust_le_pow_of_cover {X O : Type} [Fintype X] [Nonempty X] [Fintype O]
    (f : Nat → X → O) (r : O → Prop) (n k : Nat) (L : Nat → List (X → Prop)) (bound : ℚ)
    (cover : ∀ j < n, ∀ x, r (f (k + j) x) → ∃ e ∈ L j, e x)
    (sum : ∀ j < n, ((L j).map (mass (uniform : X → ℚ))).sum ≤ bound) :
    mass (uniform : (Fin n → X) → ℚ) (fun t => call31 f r n k t = none) ≤ bound ^ n := by
  apply exhaust_le_pow
  intro j hj
  calc mass (uniform : X → ℚ) (fun x => r (f (k + j) x))
      ≤ mass (uniform : X → ℚ) (fun x => ∃ e ∈ L j, e x) :=
        mass_mono _ (fun x => by unfold uniform; positivity) (fun x hx => cover j hj x hx)
    _ ≤ ((L j).map (mass (uniform : X → ℚ))).sum :=
        mass_list_union _ (fun x => by unfold uniform; positivity) _
    _ ≤ bound := sum j hj

#print axioms exhaust_mass_eq
#print axioms callLaw31_none_prod
#print axioms exhaust_mass_prod
#print axioms exhaust_le_pow
#print axioms mass_list_union
#print axioms exhaust_le_pow_of_cover
end AspisRefine.CompleteV2Refusal
end
