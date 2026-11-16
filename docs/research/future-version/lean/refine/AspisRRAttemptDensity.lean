import AspisRRComposition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-! Finite, adaptive whole-call density schema. H is the COMPLETE state,
including the prior table, rejected-attempt log and publication/bottom status.
U includes every adversary-chosen field and witness. No simulator instance.
An absorbing published state is padded by identity transitions up to n slots. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.AttemptDensity

variable {U H : Type} {m : Nat}

/-- A common enumeration of the finite support of each conditional attempt.
The transition retains all internal records; terminal tests may inspect them. -/
def mass (weight : U → H → Fin m → ℚ) (next : U → H → Fin m → H)
    (test : H → ℚ) (u : U) : Nat → H → ℚ
  | 0, h => test h
  | n+1, h => ∑ i, weight u h i * mass weight next test u n (next u h i)

/-- Explicit additive expansion from per-attempt error densities. This includes
cross terms, rather than silently identifying per-attempt and per-call errors. -/
def excess (s e : U → H → Fin m → ℚ) (next : U → H → Fin m → H)
    (test : H → ℚ) (u : U) : Nat → H → ℚ
  | 0, _ => 0
  | n+1, h => ∑ i, (s u h i * excess s e next test u n (next u h i) +
      e u h i * mass (fun u h i => s u h i + e u h i) next test u n (next u h i))

theorem mass_nonneg (w : U → H → Fin m → ℚ) (next : U → H → Fin m → H)
    (test : H → ℚ) (hw : ∀ u h i, 0 ≤ w u h i) (ht : ∀ h, 0 ≤ test h)
    (u : U) (n : Nat) (h : H) : 0 ≤ mass w next test u n h := by
  induction n generalizing h with
  | zero => exact ht h
  | succ n ih => exact Finset.sum_nonneg fun i _ => mul_nonneg (hw u h i) (ih _)

theorem augmented_mass (s e : U → H → Fin m → ℚ)
    (next : U → H → Fin m → H) (test : H → ℚ) (u : U) (n : Nat) (h : H) :
    mass (fun u h i => s u h i + e u h i) next test u n h =
      mass s next test u n h + excess s e next test u n h := by
  induction n generalizing h with
  | zero => simp only [mass, excess, add_zero]
  | succ n ih =>
    simp only [mass, excess, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih (next u h i)]
    ring

/-- Derives the WHOLE call bound from conditional POINTWISE attempt densities,
for every u and complete prior state h. No per-call bound is a hypothesis.
For probability instantiations, weights must additionally be normalized and
test is an event indicator (or a bounded continuation's success probability).
Eight slots give A^8, including bottom and all retained rejected table entries. -/
theorem whole_call (r s e : U → H → Fin m → ℚ)
    (next : U → H → Fin m → H) (test : H → ℚ) (A : ℚ)
    (hA : 0 ≤ A) (hr : ∀ u h i, 0 ≤ r u h i)
    (hs : ∀ u h i, 0 ≤ s u h i) (he : ∀ u h i, 0 ≤ e u h i)
    (ht : ∀ h, 0 ≤ test h)
    (density : ∀ u h i, r u h i ≤ A * (s u h i + e u h i))
    (u : U) (n : Nat) (h : H) :
    mass r next test u n h ≤ A^n *
      (mass s next test u n h + excess s e next test u n h) := by
  rw [← augmented_mass]
  induction n generalizing h with
  | zero => simp only [mass, pow_zero, one_mul, le_refl]
  | succ n ih =>
    simp only [mass, pow_succ, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hn := mass_nonneg (fun u h i => s u h i + e u h i) next test
      (fun u h i => add_nonneg (hs u h i) (he u h i)) ht u n (next u h i)
    have hi := ih (next u h i)
    have hd := density u h i
    calc
      r u h i * mass r next test u n (next u h i) ≤
          r u h i * (A^n * mass (fun u h i => s u h i + e u h i)
            next test u n (next u h i)) := mul_le_mul_of_nonneg_left hi (hr u h i)
      _ ≤ (A * (s u h i + e u h i)) *
          (A^n * mass (fun u h i => s u h i + e u h i) next test u n (next u h i)) :=
        mul_le_mul_of_nonneg_right hd (mul_nonneg (pow_nonneg hA n) hn)
      _ = _ := by ring

/-- With no additive discrepancy the correction is exactly A^n. -/
theorem excess_zero (s : U → H → Fin m → ℚ) (next : U → H → Fin m → H)
    (test : H → ℚ) (u : U) (n : Nat) (h : H) :
    excess s (fun _ _ _ => 0) next test u n h = 0 := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [excess, ih, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]

/-- Conditional probability kernels on the full attempt records. -/
def IsKernel (w : U → H → Fin m → ℚ) : Prop :=
  (∀ u h i, 0 ≤ w u h i) ∧ ∀ u h, ∑ i, w u h i = 1

def indicator (E : H → Prop) (h : H) : ℚ := by
  classical
  exact if E h then 1 else 0

/-- Event probability, with a complete-state event, not a publication marginal. -/
def Pr (w : U → H → Fin m → ℚ) (next : U → H → Fin m → H)
    (E : H → Prop) (u : U) (n : Nat) (h : H) : ℚ :=
  mass w next (indicator E) u n h

theorem excess_nonneg (s e : U → H → Fin m → ℚ)
    (next : U → H → Fin m → H) (test : H → ℚ)
    (hs : ∀ u h i, 0 ≤ s u h i) (he : ∀ u h i, 0 ≤ e u h i)
    (ht : ∀ h, 0 ≤ test h) (u : U) (n : Nat) (h : H) :
    0 ≤ excess s e next test u n h := by
  induction n generalizing h with
  | zero => exact le_refl 0
  | succ n ih =>
    apply Finset.sum_nonneg
    intro i _
    exact add_nonneg (mul_nonneg (hs u h i) (ih _))
      (mul_nonneg (he u h i) (mass_nonneg _ next test
        (fun u h i => add_nonneg (hs u h i) (he u h i)) ht u n _))

/-- Probability specialization with the pole factor and eight entered slots.
All chosen fields are universally quantified in u, and all prior tables and
within-call histories in h. The error is DERIVED by the explicit excess
recursion from per-attempt additive densities e. S1's single factor is not
inferred: this schema instead gives the sharp generic eighth-power factor. -/
theorem whole_call_eight (r s e : U → H → Fin m → ℚ)
    (next : U → H → Fin m → H) (E : H → Prop) (δ : ℚ)
    (hδ : δ < 1) (hr : IsKernel r) (hs : IsKernel s)
    (he : ∀ u h i, 0 ≤ e u h i)
    (density : ∀ u h i, r u h i ≤ poleFactor δ * (s u h i + e u h i))
    (u : U) (h : H) :
    Pr r next E u 8 h ≤ poleFactor δ ^ 8 *
      (Pr s next E u 8 h + excess s e next (indicator E) u 8 h) := by
  classical
  exact whole_call r s e next (indicator E) (poleFactor δ)
    (le_of_lt (inv_pos.mpr (by linarith : 0 < 1-δ))) hr.1 hs.1 he
    (fun h => by unfold indicator; split <;> norm_num) density u 8 h

theorem mass_le_one (s : U → H → Fin m → ℚ)
    (next : U → H → Fin m → H) (test : H → ℚ)
    (hs : IsKernel s) (ht : ∀ h, test h ≤ 1) (u : U) (n : Nat) (h : H) :
    mass s next test u n h ≤ 1 := by
  induction n generalizing h with
  | zero => exact ht h
  | succ n ih =>
    calc
      _ ≤ ∑ i, s u h i * 1 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (ih _) (hs.1 u h i)
      _ = 1 := by simpa only [mul_one] using hs.2 u h

/-- Integrate pointwise density only against a bounded continuation. The
per-attempt additive charge is the total mass of e, not a per-call premise. -/
theorem integrate_density (r s e : Fin m → ℚ) (f : Fin m → ℚ) (A ε : ℚ)
    (hA : 0 ≤ A) (he : ∀ i, 0 ≤ e i) (hf0 : ∀ i, 0 ≤ f i)
    (hf1 : ∀ i, f i ≤ 1) (herr : ∑ i, e i ≤ ε)
    (density : ∀ i, r i ≤ A * (s i + e i)) :
    ∑ i, r i * f i ≤ A * ((∑ i, s i * f i) + ε) := by
  have hevent : (∑ i, e i * f i) ≤ ε := by
    calc
      (∑ i, e i * f i) ≤ ∑ i, e i := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf1 i) (he i)
      _ ≤ ε := herr
  calc
    _ ≤ ∑ i, A * (s i + e i) * f i := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (density i) (hf0 i)
    _ = A * ((∑ i, s i * f i) + ∑ i, e i * f i) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← add_mul, mul_assoc]
    _ ≤ A * ((∑ i, s i * f i) + ε) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl (∑ i, s i * f i)) hevent) hA

/-- A convenient linear additive envelope: normalized real kernels avoid error
cross terms. From conditional attempt densities and ∑e ≤ ε at EVERY history,
the full n-slot call is bounded by A^n*(ideal+n*ε). This covers arbitrary bounded
continuations, so the event may observe published proofs, bottom, or the entire
retained table. No per-call probability inequality is assumed. -/
theorem whole_call_linear (r s e : U → H → Fin m → ℚ)
    (next : U → H → Fin m → H) (test : H → ℚ) (A ε : ℚ)
    (hA : 1 ≤ A) (hε : 0 ≤ ε) (hr : IsKernel r) (hs : IsKernel s)
    (he : ∀ u h i, 0 ≤ e u h i) (herr : ∀ u h, ∑ i, e u h i ≤ ε)
    (ht0 : ∀ h, 0 ≤ test h) (ht1 : ∀ h, test h ≤ 1)
    (density : ∀ u h i, r u h i ≤ A * (s u h i + e u h i))
    (u : U) (n : Nat) (h : H) :
    mass r next test u n h ≤ A^n * (mass s next test u n h + (n : ℚ)*ε) := by
  have hA0 : 0 ≤ A := by linarith
  induction n generalizing h with
  | zero => simp only [mass, pow_zero, Nat.cast_zero, zero_mul, add_zero, one_mul, le_refl]
  | succ n ih =>
    have step := integrate_density (r u h) (s u h) (e u h)
      (fun i => mass s next test u n (next u h i)) A ε hA0 (he u h)
      (fun i => mass_nonneg s next test hs.1 ht0 u n _)
      (fun i => mass_le_one s next test hs ht1 u n _) (herr u h) (density u h)
    change (∑ i, r u h i * mass r next test u n (next u h i)) ≤ _
    calc
      _ ≤ ∑ i, (A^n * (r u h i * mass s next test u n (next u h i)) +
          (A^n * ((n : ℚ)*ε)) * r u h i) := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ r u h i * (A^n * (mass s next test u n (next u h i) + (n : ℚ)*ε)) :=
            mul_le_mul_of_nonneg_left (ih _) (hr.1 u h i)
          _ = _ := by ring
      _ = A^n * (∑ i, r u h i * mass s next test u n (next u h i)) +
          A^n * ((n : ℚ)*ε) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr.2 u h, mul_one]
      _ ≤ A^n * (A * ((∑ i, s u h i * mass s next test u n (next u h i)) + ε)) +
          A^n * ((n : ℚ)*ε) :=
        add_le_add (mul_le_mul_of_nonneg_left step (pow_nonneg hA0 n))
          (le_refl (A^n * ((n : ℚ)*ε)))
      _ ≤ _ := by
        change A^n * (A * (mass s next test u (n+1) h + ε)) + A^n * ((n : ℚ)*ε) ≤ _
        have extra := mul_nonneg (pow_nonneg hA0 n)
          (mul_nonneg (by linarith : 0 ≤ A-1) (mul_nonneg (Nat.cast_nonneg n) hε))
        simp only [pow_succ, Nat.cast_add, Nat.cast_one]
        nlinarith

/-- Two outcomes: index zero rejects, index one publishes. Once published,
state false is absorbing. True after eight slots is precisely bottom. -/
def binary (q : ℚ) : Unit → Bool → Fin 2 → ℚ :=
  fun _ _ i => if i = 0 then q else 1-q

def retainBottom : Unit → Bool → Fin 2 → Bool :=
  fun _ h i => h && decide (i = 0)

theorem binary_law (q : ℚ) (hq : 0 ≤ q) (hq1 : q ≤ 1) : IsKernel (binary q) := by
  constructor
  · intro u h i
    unfold binary
    split <;> linarith
  · intro u h
    simp [binary, Fin.sum_univ_succ]

/-- Symbolic computation of bottom, avoiding expansion of the retry tree. -/
theorem binary_bottom (q : ℚ) (n : Nat) (h : Bool) :
    mass (binary q) retainBottom (fun h => if h then 1 else 0) () n h =
      if h then q^n else 0 := by
  induction n generalizing h with
  | zero => cases h <;> simp [mass]
  | succ n ih =>
    cases h <;> simp [mass, binary, retainBottom, Fin.sum_univ_succ, ih, pow_succ']

/-- A full normalized-kernel counterexample, zero additive error. Real is the
ideal draw conditioned on its non-pole half. It always rejects; ideal rejects
with probability 1/2. The event bottom needs no visible attempt count. -/
theorem bottom_kernel_counterexample :
    IsKernel (binary 1) ∧ IsKernel (binary (1/2)) ∧
    (∀ u h i, binary 1 u h i ≤ (2 : ℚ) * binary (1/2) u h i) ∧
    ¬ mass (binary 1) retainBottom (fun h => if h then 1 else 0) () 8 true ≤
      2 * mass (binary (1/2)) retainBottom (fun h => if h then 1 else 0) () 8 true := by
  refine ⟨binary_law 1 (by norm_num) (by norm_num),
    binary_law (1/2) (by norm_num) (by norm_num), ?_, ?_⟩
  · intro u h i
    unfold binary
    split <;> norm_num
  · rw [binary_bottom, binary_bottom]
    norm_num

/-- Normalized two-outcome attempt: real always rejects; ideal rejects with
probability 1/2. Both point densities satisfy r ≤ 2*s, with zero additive error.
All eight rejections produce bottom, so Pr_real[bottom]=1 and Pr_ideal[bottom]
=(1/2)^8. Single-factor domination fails, while the eighth power is sharp.
This also models conditioning the ideal draw on its non-pole half. -/
theorem bottom_single_factor_counterexample :
    (0 : ℚ) ≤ 2 * (1/2) ∧ (1 : ℚ) ≤ 2 * (1/2) ∧
    (1/2 : ℚ) + 1/2 = 1 ∧
    ¬ (1 : ℚ) ≤ 2 * (1/2)^8 ∧ (1 : ℚ) = 2^8 * (1/2)^8 := by
  norm_num

#print axioms mass_nonneg
#print axioms augmented_mass
#print axioms whole_call
#print axioms excess_zero
#print axioms excess_nonneg
#print axioms whole_call_eight
#print axioms mass_le_one
#print axioms integrate_density
#print axioms whole_call_linear
#print axioms binary_law
#print axioms binary_bottom
#print axioms bottom_kernel_counterexample
#print axioms bottom_single_factor_counterexample
end AspisRR.AttemptDensity
end
