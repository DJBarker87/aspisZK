import Mathlib.Tactic

/-! Finite product-tape bounded leakage, in ORIGINAL mass. Authored mathematics,
not emitted code. Rest contains all independent randomness, including the
observer's blind cached oracle table, other independent carriers, and consumer
answers. A carrier is a root draw or a fresh answer at a distinct sealed site.
Repeated sites reuse their draw; they are not fresh independent carriers.

The off-event factorization below is the precise interface to a lazy Split
execution: run the observer against its independent table even after a Hit.
Before the first Hit that blind run has the real view. All public non-oracle
information about c must factor through ell; full disclosure is handled by
removing that site's sealed event, never by asserting secrecy after disclosure.
Consumer answers can be coordinates of Rest, independently of c. Publishing
such an answer (e.g. an ancestor root) costs no leakage values provided neither
its operand nor an answer/operand link is revealed outside Hit. Using that
answer later as a carrier requires a separate instance. An answer with a
revealed link is NOT covered by this interface.
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.OracleLeak

variable {C R L O Y : Type*} [Fintype C] [Fintype R] [Fintype L]

/-- Selection may depend arbitrarily on the carrier; no renormalization. -/
abbrev winners (keep : C → Prop) (ell : C → L) (view : L → Y)
    (g : Y → O) (enc : C → O) :=
  {c : C // keep c ∧ g (view (ell c)) = enc c}

/-- At most one winning carrier per leakage value, by operand injectivity. -/
theorem winner_count (keep : C → Prop) (ell : C → L) (view : L → Y)
    (g : Y → O) (enc : C → O) (hi : Function.Injective enc) :
    Fintype.card (winners keep ell view g enc) ≤ Fintype.card L := by
  apply Fintype.card_le_of_injective (fun c => ell c.val)
  intro a b h
  apply Subtype.ext
  apply hi
  exact a.property.2.symm.trans ((congrArg (fun l => g (view l)) h).trans b.property.2)

/-- Product law: C uniform, R with arbitrary independent probability weights.
This is exactly the probability of the selected equality, computed by counting
C for each rest tape. No conditioning by keep or its mass occurs. -/
def mass (w : R → ℚ) (keep : R → C → Prop) (ell : R → C → L)
    (view : R → L → Y) (g : Y → O) (enc : R → C → O) : ℚ :=
  ∑ r, w r * (Fintype.card (winners (keep r) (ell r) (view r) g (enc r)) /
    (Fintype.card C : ℚ))

theorem bounded_leakage (w : R → ℚ) (hw : ∀ r, 0 ≤ w r)
    (hs : ∑ r, w r = 1) (keep : R → C → Prop) (ell : R → C → L)
    (view : R → L → Y) (g : Y → O) (enc : R → C → O)
    (hi : ∀ r, Function.Injective (enc r)) :
    mass w keep ell view g enc ≤ (Fintype.card L : ℚ) / Fintype.card C := by
  unfold mass
  calc
    _ ≤ ∑ r, w r * ((Fintype.card L : ℚ) / Fintype.card C) := by
      apply Finset.sum_le_sum
      intro r _
      apply mul_le_mul_of_nonneg_left _ (hw r)
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (winner_count (keep r) (ell r) (view r) g (enc r) (hi r))) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

/-- Actual adaptive views need factor only on retained tapes (no earlier Hit,
sealed, selected, no earlier Alias, etc.). Blind continuation supplies view.
The premise is a functional factorization, not a probability bound. -/
theorem split_view_count (keep : C → Prop) (ell : C → L)
    (blind : L → Y) (actual : C → Y) (g : Y → O) (enc : C → O)
    (hi : Function.Injective enc)
    (off : ∀ c, keep c → actual c = blind (ell c)) :
    Fintype.card {c : C // keep c ∧ g (actual c) = enc c} ≤ Fintype.card L := by
  apply Fintype.card_le_of_injective (fun c => ell c.val)
  intro a b h
  apply Subtype.ext
  apply hi
  have ha := a.property.2
  have hb := b.property.2
  rw [off a.val a.property.1] at ha
  rw [off b.val b.property.1] at hb
  exact ha.symm.trans ((congrArg (fun l => g (blind l)) h).trans hb)

/-- The original-mass exposure statement for the ACTUAL view. Put no earlier
Hit in keep. Rest is independent before any keep deletion. This allows
carrier-dependent stopping, selection and disclosure without dividing by them. -/
theorem chain_exposure (w : R → ℚ) (hw : ∀ r, 0 ≤ w r)
    (hs : ∑ r, w r = 1) (keep : R → C → Prop) (ell : R → C → L)
    (blind : R → L → Y) (actual : R → C → Y) (g : Y → O)
    (enc : R → C → O) (hi : ∀ r, Function.Injective (enc r))
    (off : ∀ r c, keep r c → actual r c = blind r (ell r c)) :
    (∑ r, w r * (Fintype.card {c : C // keep r c ∧ g (actual r c) = enc r c} /
      (Fintype.card C : ℚ))) ≤ (Fintype.card L : ℚ) / Fintype.card C := by
  calc
    _ ≤ ∑ r, w r * ((Fintype.card L : ℚ) / Fintype.card C) := by
      apply Finset.sum_le_sum
      intro r _
      apply mul_le_mul_of_nonneg_left _ (hw r)
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (split_view_count (keep r) (ell r) (blind r) (actual r) g (enc r)
          (hi r) (off r))) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

/-- Adaptive own-query answers factor through independent table t and ell.
The table is sampled once, so equal addresses reuse one value. Distinct
addresses have independent uniform answers when t has the uniform product
law. The observer can use its entire earlier answer list in next. -/
def blindAnswers {A B : Type*} (t : R → A → B)
    (next : R → L → List B → A) (r : R) (l : L) : ℕ → List B
  | 0 => []
  | n+1 => let past := blindAnswers t next r l n
           past ++ [t r (next r l past)]

/-- One instance per different-carrier pair: the competitor may depend on
Rest (including its own carrier) and ell, but not otherwise on this carrier.
The same statement covers every public-view prover operand. -/
theorem competitor (w : R → ℚ) (hw : ∀ r, 0 ≤ w r)
    (hs : ∑ r, w r = 1) (keep : R → C → Prop) (ell : R → C → L)
    (operand : R → L → O) (enc : R → C → O)
    (hi : ∀ r, Function.Injective (enc r)) :
    mass w keep ell operand id enc ≤ (Fintype.card L : ℚ) / Fintype.card C :=
  bounded_leakage w hw hs keep ell operand id enc hi

/-- Finite union in original mass. Applies equally to observer guesses,
public-view prover operands, and different-carrier pairs (the other carrier
is in independent Rest). No extra Alias class for public-view guesses. -/
theorem union_mass {Ω I : Type*} [Fintype Ω] [Fintype I]
    (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x) (bad : I → Ω → Prop) (a : ℚ)
    (hb : ∀ i, (∑ x, if bad i x then w x else 0) ≤ a) :
    (∑ x, if ∃ i, bad i x then w x else 0) ≤ Fintype.card I * a := by
  classical
  calc
    _ ≤ ∑ x, ∑ i, if bad i x then w x else 0 := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs with h
      · obtain ⟨i, hi⟩ := h
        have hh := Finset.single_le_sum (f := fun j => if bad j x then w x else 0)
          (fun j _ => by split_ifs <;> simp [hw x]) (Finset.mem_univ i)
        simpa [hi] using hh
      · exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [hw x])
    _ = ∑ i, ∑ x, if bad i x then w x else 0 := Finset.sum_comm
    _ ≤ ∑ _ : I, a := Finset.sum_le_sum (fun i _ => hb i)
    _ = _ := by simp

/-- Q adaptive queries, N sealed candidates; per-cell charges are supplied by
bounded_leakage on the blind product tape, with first-Hit event deletion. -/
theorem query_hit {Ω : Type*} [Fintype Ω] (Q N V M : ℕ)
    (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x)
    (bad : (Fin Q × Fin N) → Ω → Prop)
    (hb : ∀ i, (∑ x, if bad i x then w x else 0) ≤ (V : ℚ) / M) :
    (∑ x, if ∃ i, bad i x then w x else 0) ≤ Q * N * ((V : ℚ) / M) := by
  simpa [Nat.cast_mul, mul_assoc] using union_mass w hw bad ((V : ℚ) / M) hb

#print axioms winner_count
#print axioms bounded_leakage
#print axioms split_view_count
#print axioms chain_exposure
#print axioms competitor
#print axioms union_mass
#print axioms query_hit
end PTOP.OracleLeak
