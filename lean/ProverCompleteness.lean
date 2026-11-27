import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-! Authored model, not emitted Lean. Source pin dd3a383a63f81e33cd14c9b36a846dd8580a1aa7.
The degree hypothesis below is separately-polynomial degree: every one-coordinate
restriction has a polynomial representative of degree <= d. Only inputs of the
fixed arity are used; the list presentation avoids choosing an order on Fin n.
No assertion here identifies a Rust oracle or compiler relation with this model. -/
noncomputable section
namespace ProverCompleteness
open Polynomial
variable {K : Type*} [Field K]

/-- Boolean-cube sum, first coordinate first, including the zero-dimensional cube. -/
def cube {R : Type*} [Add R] (n : ℕ) (f : List K → R) : R :=
  match n with
  | 0 => f []
  | n + 1 => cube n (fun s => f (0 :: s)) + cube n (fun s => f (1 :: s))

lemma cube_eval (n : ℕ) (f : List K → K[X]) (x : K) :
    (cube n f).eval x = cube n (fun s => (f s).eval x) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [cube, eval_add, ih]

lemma cube_degree (n d : ℕ) (f : List K → K[X])
    (h : ∀ s, (f s).degree ≤ (d : WithBot ℕ)) :
    (cube n f).degree ≤ (d : WithBot ℕ) := by
  induction n generalizing f with
  | zero => exact h []
  | succ n ih =>
    exact (degree_add_le _ _).trans (max_le (ih _ (fun s => h (0 :: s)))
      (ih _ (fun s => h (1 :: s))))

/-- The first weight-bearing hypothesis, stated as coordinate restrictions.
For a fixed n it suffices that this holds when a.length + b.length + 1 = n. -/
structure DegreeModel (F : List K → K) (d : ℕ) where
  restriction : List K → List K → K[X]
  degree_le : ∀ a b, (restriction a b).degree ≤ (d : WithBot ℕ)
  represents : ∀ a b x, (restriction a b).eval x = F (a ++ x :: b)

noncomputable def roundPoly {F : List K → K} {d : ℕ}
    (M : DegreeModel F d) (a : List K) (r : ℕ) : K[X] :=
  cube r (M.restriction a)

lemma round_degree {F : List K → K} {d : ℕ} (M : DegreeModel F d)
    (a : List K) (r : ℕ) : (roundPoly M a r).degree ≤ (d : WithBot ℕ) :=
  cube_degree r d _ (M.degree_le a)

lemma round_eval {F : List K → K} {d : ℕ} (M : DegreeModel F d)
    (a : List K) (r : ℕ) (x : K) :
    (roundPoly M a r).eval x = cube r (fun s => F (a ++ x :: s)) := by
  unfold roundPoly
  rw [cube_eval]
  simp only [M.represents]

/-- Actual Lagrange message, at any injective node family with > d nodes.
The Rust instance uses s=univ : Finset (Fin 28), v i=(i.val : QM31). -/
noncomputable def message {ι : Type*} [DecidableEq ι] {F : List K → K} {d : ℕ}
    (M : DegreeModel F d) (s : Finset ι) (v : ι → K) (a : List K) (r : ℕ) : K[X] :=
  Lagrange.interpolate s v (fun i => cube r (fun b => F (a ++ v i :: b)))

lemma message_exact {ι : Type*} [DecidableEq ι] {F : List K → K} {d : ℕ}
    (M : DegreeModel F d) (s : Finset ι) (v : ι → K)
    (hinj : Set.InjOn v s) (hsize : (d : WithBot ℕ) < (s.card : WithBot ℕ))
    (a : List K) (r : ℕ) : message M s v a r = roundPoly M a r := by
  unfold message
  exact (Lagrange.eq_interpolate_of_eval_eq
    (fun i => cube r (fun b => F (a ++ v i :: b))) hinj
    ((round_degree M a r).trans_lt hsize)
    (fun i _ => round_eval M a r (v i))).symm

/-- Running is updated by evaluating the sent polynomial at the next challenge.
At the empty suffix the proposition is precisely the Terminal check. -/
def Checks {ι : Type*} [DecidableEq ι] {F : List K → K} {d : ℕ}
    (M : DegreeModel F d) (s : Finset ι) (v : ι → K) : List K → List K → K → Prop
  | [], a, running => F a = running
  | x :: xs, a, running =>
    let p := message M s v a xs.length
    p.eval 0 + p.eval 1 = running ∧ Checks M s v xs (a ++ [x]) (p.eval x)

/-- Every Boundary and Terminal equation, for EVERY challenge list.
The second weight-bearing hypothesis is the initial Boolean-sum identity.
0 and 1 may be among the nodes (as in Rust), but exact interpolation does
not actually require that extra restriction. -/
theorem sumcheck_complete {ι : Type*} [DecidableEq ι] {F : List K → K} {d : ℕ}
    (M : DegreeModel F d) (s : Finset ι) (v : ι → K)
    (hinj : Set.InjOn v s) (hsize : (d : WithBot ℕ) < (s.card : WithBot ℕ))
    (challenges a : List K) (initial : K)
    (hclaim : initial = cube challenges.length (fun b => F (a ++ b))) :
    Checks M s v challenges a initial := by
  induction challenges generalizing a initial with
  | nil => simpa [Checks, cube] using hclaim.symm
  | cons x xs ih =>
    constructor
    · rw [message_exact M s v hinj hsize, round_eval, round_eval, hclaim]
      rfl
    · apply ih
      rw [message_exact M s v hinj hsize, round_eval]
      simp only [List.append_assoc, List.singleton_append]

/-- The concrete sample count and degree. Distinctness is supplied by the
standard characteristic of the embedded M31 elements in QM31. -/
theorem sumcheck28_complete {F : List K → K} (M : DegreeModel F 27)
    (hinj : Function.Injective (fun i : Fin 28 => (i.val : K)))
    (alpha : List K) (initial : K)
    (hclaim : initial = cube alpha.length F) :
    Checks M Finset.univ (fun i : Fin 28 => (i.val : K)) alpha [] initial := by
  apply sumcheck_complete M Finset.univ _ (fun i _ j _ h => hinj h)
  · norm_num
  · simpa using hclaim

lemma cube_add (n : ℕ) (f g : List K → K) :
    cube n (fun b => f b + g b) = cube n f + cube n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [cube, ih]; ring

lemma cube_mul (n : ℕ) (eta : K) (f : List K → K) :
    cube n (fun b => eta * f b) = eta * cube n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [cube, ih]; ring

/-- The compiler-relation attachment must give the terminal Boolean sum ZERO;
row14 supplies the Boolean sum of mask (including the D extra). -/
theorem initial_from_relation (n : ℕ) (mask terminal : List K → K) (eta claim : K)
    (hm : claim = cube n mask) (ht : cube n terminal = 0) :
    claim = cube n (fun b => mask b + eta * terminal b) := by
  rw [cube_add, cube_mul, ht, mul_zero, add_zero, hm]

/-- Each active link uses the SAME weight on both endpoints. -/
def helper {ι : Type*} (s : Finset ι) (w p c : ι → K) (chi : K) : K :=
  ∑ i ∈ s, (w i / (chi - p i) - w i / (chi - c i))

/-- Off-pole is retained for source fidelity; field total division makes the
algebraic cancellation valid even at poles, where the Rust returns an error. -/
theorem helper_complete {ι ρ : Type*} (s : Finset ι) (rows : Finset ρ)
    (w p c : ι → K) (padding : ρ → K) (chi : K)
    (links : ∀ i ∈ s, w i ≠ 0 → p i = c i)
    (_offPole : ∀ i ∈ s, w i ≠ 0 → chi ≠ p i ∧ chi ≠ c i)
    (pad : ∑ r ∈ rows, padding r = 0) :
    helper s w p c chi + ∑ r ∈ rows, padding r = 0 := by
  rw [pad, add_zero]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hw : w i = 0
  · simp [hw]
  · rw [links i hi hw, sub_self]

/-- One unequal active link alone cannot vanish away from its poles. -/
theorem single_link_nonzero (w p c chi : K) (hw : w ≠ 0) (hpc : p ≠ c)
    (hp : chi ≠ p) (hc : chi ≠ c) : w / (chi - p) - w / (chi - c) ≠ 0 := by
  intro h
  have hp' : chi - p ≠ 0 := sub_ne_zero.mpr hp
  have hc' : chi - c ≠ 0 := sub_ne_zero.mpr hc
  field_simp at h
  have : w * (p - c) = 0 := by linear_combination h
  exact hpc (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw))

/-- Counterexample to the proposed aggregate converse: two swapped links cancel. -/
theorem swapped_links_cancel (w p c chi : K) :
    (w / (chi - p) - w / (chi - c)) +
    (w / (chi - c) - w / (chi - p)) = 0 := by ring

/-- Cleared-denominator aggregate. Tuple = (weight, producer, consumer). -/
def denominator : List (K × K × K) → K[X]
  | [] => 1
  | (_, p, c) :: ls => (X - C p) * (X - C c) * denominator ls

def numerator : List (K × K × K) → K[X]
  | [] => 0
  | (w, p, c) :: ls => C (w * (p - c)) * denominator ls +
      (X - C p) * (X - C c) * numerator ls

def total : List (K × K × K) → K → K
  | [], _ => 0
  | (w, p, c) :: ls, chi => w / (chi - p) - w / (chi - c) + total ls chi

def offPoles (ls : List (K × K × K)) (chi : K) : Prop :=
  ∀ w p c, (w, p, c) ∈ ls → chi ≠ p ∧ chi ≠ c

lemma cleared (ls : List (K × K × K)) (chi : K) (h : offPoles ls chi) :
    (numerator ls).eval chi = total ls chi * (denominator ls).eval chi := by
  induction ls with
  | nil => simp [numerator, total, denominator]
  | cons l ls ih =>
    rcases l with ⟨w, p, c⟩
    have hh := h w p c (by simp)
    have ht : offPoles ls chi := fun w p c hm => h w p c (by simp [hm])
    have hp : chi - p ≠ 0 := sub_ne_zero.mpr hh.1
    have hc : chi - c ≠ 0 := sub_ne_zero.mpr hh.2
    simp only [numerator, denominator, total, eval_add, eval_mul, eval_sub, eval_X, eval_C]
    rw [ih ht]
    field_simp
    <;> ring

lemma degree_bounds (ls : List (K × K × K)) :
    (denominator ls).natDegree ≤ 2 * ls.length ∧
    (numerator ls).natDegree ≤ 2 * ls.length := by
  induction ls with
  | nil => simp [denominator, numerator]
  | cons l ls ih =>
    rcases l with ⟨w, p, c⟩
    have hd : ((X - C p) * (X - C c) : K[X]).natDegree ≤ 2 := by
      calc
        _ ≤ (X - C p : K[X]).natDegree + (X - C c : K[X]).natDegree := natDegree_mul_le
        _ = 2 := by simp
    constructor
    · change (((X - C p) * (X - C c)) * denominator ls).natDegree ≤ _
      have hh := (natDegree_mul_le (p := (X - C p) * (X - C c))
        (q := denominator ls)).trans (Nat.add_le_add hd ih.1)
      simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm] using hh
    · change (C (w * (p - c)) * denominator ls +
        (X - C p) * (X - C c) * numerator ls).natDegree ≤ _
      apply (natDegree_add_le _ _).trans
      apply max_le
      · have hh := (natDegree_mul_le (p := C (w * (p - c)))
          (q := denominator ls))
        simp only [natDegree_C, zero_add] at hh
        have ht := hh.trans ih.1
        simp only [List.length_cons]
        omega
      · have hh := (natDegree_mul_le (p := (X - C p) * (X - C c))
          (q := numerator ls)).trans (Nat.add_le_add hd ih.2)
        simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm] using hh

/-- Valid aggregate converse: require the AGGREGATE numerator to be nonzero.
Among any finite set of off-pole chi, at most 2*m can pass a bad total.
This conservative bound includes zero-weight links; no independence premise. -/
theorem aggregate_exception_bound (ls : List (K × K × K))
    (hn : numerator ls ≠ 0) (bad : Finset K)
    (hb : ∀ chi ∈ bad, offPoles ls chi ∧ total ls chi = 0) :
    bad.card ≤ 2 * ls.length := by
  classical
  have hsub : bad ⊆ (numerator ls).roots.toFinset := by
    intro chi hc
    rw [Multiset.mem_toFinset, mem_roots hn]
    change (numerator ls).eval chi = 0
    rw [cleared ls chi (hb chi hc).1, (hb chi hc).2, zero_mul]
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (degree_bounds ls).2))

/-- Compression is polynomial coefficient encoding. Equal tagged tuples give
identical compressed values for every lambda. -/
def coeffPoly : List K → K[X]
  | [] => 0
  | a :: xs => C a + X * coeffPoly xs

def compress (tag : K) (values : List K) (lambda : K) : K :=
  tag + lambda * (coeffPoly values).eval lambda

theorem compression_equal (tag : K) (a b : List K) (h : a = b) (lambda : K) :
    compress tag a lambda = compress tag b lambda := by rw [h]

/-- Generic collision bound for unequal compression polynomials; for fixed
length L tagged tuples degree <= L, hence at most L exceptional lambda. -/
theorem compression_collision_bound (p q : K[X]) (hne : p ≠ q)
    (bad : Finset K) (h : ∀ x ∈ bad, p.eval x = q.eval x) :
    bad.card ≤ (p - q).natDegree := by
  classical
  have hn : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hs : bad ⊆ (p - q).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hn]
    change (p - q).eval x = 0
    simp [h x hx]
  exact (Finset.card_le_card hs).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' _))

#print axioms sumcheck_complete
#print axioms sumcheck28_complete
#print axioms initial_from_relation
#print axioms helper_complete
#print axioms single_link_nonzero
#print axioms swapped_links_cancel
#print axioms aggregate_exception_bound
#print axioms compression_equal
#print axioms compression_collision_bound
end ProverCompleteness
