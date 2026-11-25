import OracleSplit
import OracleLeak
import OracleBudget
import EndRecord
import MaskSampler

/-! Authored finite, per-publication privacy game. Optional queries pad a
bounded adaptive next-function program without adding real oracle calls.
The observer split preserves the publication and replaces only its hidden
table coordinates. S1 is an unconditional, observer-free JOINT law, not a
claim about publication marginals. In particular its concrete discharge must
already account for aliases. No concrete program attachment is asserted. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.PrivacyGame

def mass {X : Type*} [Fintype X] (w : X → ℚ) (e : X → Prop) : ℚ :=
  ∑ x, if e x then w x else 0

def uniform {X : Type*} [Fintype X] (_x : X) : ℚ := 1 / Fintype.card X

theorem mass_nonneg {X : Type*} [Fintype X] (w : X → ℚ)
    (hw : ∀ x, 0 ≤ w x) (e : X → Prop) : 0 ≤ mass w e := by
  exact Finset.sum_nonneg (fun x _ => by split_ifs <;> simp [hw x])

theorem mass_mono {X : Type*} [Fintype X] (w : X → ℚ)
    (hw : ∀ x, 0 ≤ w x) {e f : X → Prop} (h : ∀ x, e x → f x) :
    mass w e ≤ mass w f := by
  apply Finset.sum_le_sum
  intro x _
  by_cases he : e x <;> by_cases hf : f x <;> simp_all

theorem mass_union {X : Type*} [Fintype X] (w : X → ℚ)
    (hw : ∀ x, 0 ≤ w x) (e f : X → Prop) :
    mass w (fun x => e x ∨ f x) ≤ mass w e + mass w f := by
  rw [mass, mass, mass, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases he : e x <;> by_cases hf : f x <;> simp [he, hf, hw x]

/-- Equality of individual atoms of a finite pushforward law. -/
def SameLaw {X Y Z : Type*} [Fintype X] [Fintype Y]
    (w : X → ℚ) (f : X → Z) (v : Y → ℚ) (g : Y → Z) : Prop :=
  ∀ z, mass w (fun x => f x = z) = mass v (fun y => g y = z)

theorem mass_map {X Z : Type*} [Fintype X] [Fintype Z]
    (w : X → ℚ) (f : X → Z) (e : Z → Prop) :
    mass w (fun x => e (f x)) =
      ∑ z, if e z then mass w (fun x => f x = z) else 0 := by
  calc
    _ = ∑ x, ∑ z, if f x = z then (if e z then w x else 0) else 0 := by
      simp [mass]
    _ = ∑ z, ∑ x, if f x = z then (if e z then w x else 0) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : e z <;> simp [hz, mass]

theorem law_event {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {w : X → ℚ} {v : Y → ℚ} {f : X → Z} {g : Y → Z}
    (h : SameLaw w f v g) (e : Z → Prop) :
    mass w (fun x => e (f x)) = mass v (fun y => e (g y)) := by
  rw [mass_map, mass_map]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : e z
  · simpa only [hz, ↓reduceIte] using h z
  · simp only [hz, ↓reduceIte]

/-- A useful form of identical-until-bad. The public bad flag is transported
jointly with the output; hidden failures need only be charged on the left.
No conditional probabilities or survivor renormalization are used. -/
theorem identical_until_bad {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℚ) (v : Y → ℚ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (real split : X → Prop) (ideal : Y → Prop)
    (hit pre : X → Prop) (preI : Y → Prop)
    (off : ∀ x, ¬hit x → (real x ↔ split x))
    (goodLaw : mass w (fun x => split x ∧ ¬pre x) =
      mass v (fun y => ideal y ∧ ¬preI y))
    (preLaw : mass w pre = mass v preI) :
    |mass w real - mass v ideal| ≤ mass w (fun x => hit x ∨ pre x) := by
  have upperR : mass w real ≤ mass w (fun x => split x ∧ ¬pre x) +
      mass w (fun x => hit x ∨ pre x) := by
    rw [mass, mass, mass, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have hx := off x
    by_cases hh : hit x <;> by_cases hp : pre x <;>
      by_cases hr : real x <;> by_cases hs : split x <;> simp_all [hw x]
  have lowerI : mass v (fun y => ideal y ∧ ¬preI y) ≤ mass v ideal :=
    mass_mono v hv (fun _ h => h.1)
  have upperI : mass v ideal ≤ mass v (fun y => ideal y ∧ ¬preI y) +
      mass v preI := by
    rw [mass, mass, mass, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    by_cases hi : ideal y <;> by_cases hp : preI y <;> simp [hi, hp, hv y]
  have lowerR : mass w (fun x => split x ∧ ¬pre x) + mass w pre ≤
      mass w real + mass w (fun x => hit x ∨ pre x) := by
    simp only [mass]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have hx := off x
    by_cases hh : hit x <;> by_cases hp : pre x <;>
      by_cases hr : real x <;> by_cases hs : split x <;> simp_all [hw x]
  rw [abs_le]
  constructor <;> linarith

/-- Deterministic adaptive trace transport, derived from the imported split
lemma. The avoidance condition is on the original execution. -/
theorem trace_agree {A B : Type*} (h k : A → B) (hid : A → Prop)
    (next : List B → A) (n : ℕ)
    (agree : ∀ a, ¬hid a → h a = k a)
    (avoid : ∀ j < n, ¬hid (next (OracleSplit.answers h next j))) :
    OracleSplit.answers h next n = OracleSplit.answers k next n := by
  have hs : OracleSplit.split hid k h = h := by
    funext a
    by_cases ha : hid a
    · simp [OracleSplit.split, ha]
    · simp [OracleSplit.split, ha, ← agree a ha]
  have hh := OracleSplit.same_trace_off_hit hid k h next n
    (by simpa only [hs] using avoid)
  simpa only [hs] using hh.symm

abbrev Timed (A B : Type*) := List (Option B) × Option A

def table {A B : Type*} (h : A → B) (a : Timed A B) : Option B := a.2.map h

def marked {A B : Type*} (hid : A → Prop) (a : Timed A B) : Prop :=
  ∃ x, a.2 = some x ∧ hid x

/-- `none` consumes no query. The first phase cannot inspect pi. The second
phase may use all earlier answers, hence any state retained by D1. A fixed
Q-slot horizon represents every deterministic observer using at most Q calls;
independent observer coins can be fixed and subsequently averaged. -/
structure Observer (A B Pi : Type*) (Q : ℕ) where
  inFirst : List (Option B) → Bool
  firstClosed : ∀ t u, inFirst t = false → inFirst (t ++ u) = false
  before : List (Option B) → Option A
  after : Pi → List (Option B) → Option A
  output : Pi → List (Option B) → Bool

def Observer.next {A B Pi : Type*} {Q : ℕ} (d : Observer A B Pi Q)
    (pi : Pi) (past : List (Option B)) : Timed A B :=
  (past, if d.inFirst past = true then d.before past else d.after pi past)

def trace {A B Pi : Type*} {Q : ℕ} (d : Observer A B Pi Q)
    (h : Timed A B → Option B) (pi : Pi) (n : ℕ) : List (Option B) :=
  OracleSplit.answers h (d.next pi) n

def touched {A B Pi : Type*} {Q : ℕ} (d : Observer A B Pi Q)
    (h : Timed A B → Option B) (pi : Pi) (bad : Timed A B → Prop) : Prop :=
  ∃ j < Q, bad (d.next pi (trace d h pi j))

theorem trace_off_touched {A B Pi : Type*} {Q : ℕ}
    (d : Observer A B Pi Q) (h k : Timed A B → Option B) (pi : Pi)
    (bad : Timed A B → Prop) (agree : ∀ a, ¬bad a → h a = k a)
    (off : ¬touched d h pi bad) (n : ℕ) (hn : n ≤ Q) :
    trace d h pi n = trace d k pi n := by
  apply trace_agree h k bad (d.next pi) n agree
  intro j hj hb
  exact off ⟨j, Nat.lt_of_lt_of_le hj hn, hb⟩

theorem touched_invariant {A B Pi : Type*} {Q : ℕ}
    (d : Observer A B Pi Q) (h k : Timed A B → Option B) (pi : Pi)
    (bad : Timed A B → Prop) (agree : ∀ a, ¬bad a → h a = k a) :
    touched d h pi bad ↔ touched d k pi bad := by
  have one : ∀ (u v : Timed A B → Option B),
      (∀ a, ¬bad a → u a = v a) →
      ¬touched d u pi bad → ¬touched d v pi bad := by
    intro u v ha ho ⟨j, hj, hb⟩
    have ht := trace_off_touched d u v pi bad ha ho j (Nat.le_of_lt hj)
    exact ho ⟨j, hj, by simpa only [← ht] using hb⟩
  exact not_iff_not.mp ⟨one h k agree, one k h (fun a ha => (agree a ha).symm)⟩

/-- The prover has its own bounded adaptive query schedule. Every executed
read, including refused attempts, belongs to `reads`; output is the COMPLETE
published value (including refusal outcome, errors, and visible controls).
`distinct` labels only pairs that a concrete freshness argument treats as
different; cached intentional repetitions need not be labelled. -/
structure Prover (A B Pi : Type*) where
  slots : ℕ
  next : List (Option B) → Option A
  output : List (Option B) → Pi
  distinct : ℕ → ℕ → Prop

def Prover.past {A B Pi : Type*} (p : Prover A B Pi) (h : A → B) (n : ℕ) :=
  OracleSplit.answers (fun a : Option A => a.map h) p.next n

def Prover.publish {A B Pi : Type*} (p : Prover A B Pi) (h : A → B) : Pi :=
  p.output (p.past h p.slots)

def Prover.reads {A B Pi : Type*} (p : Prover A B Pi) (h : A → B) (a : A) : Prop :=
  ∃ j < p.slots, p.next (p.past h j) = some a

def Prover.aliases {A B Pi : Type*} (p : Prover A B Pi) (h : A → B) : Prop :=
  ∃ j k a, j < k ∧ k < p.slots ∧ p.distinct j k ∧
    p.next (p.past h j) = some a ∧ p.next (p.past h k) = some a

def hidden {A B Pi : Type*} (det : Pi → A → Option B)
    (p : Prover A B Pi) (h : A → B) (a : A) : Prop :=
  p.reads h a ∧ det (p.publish h) a = none

def programmed {A B Pi : Type*} (det : Pi → A → Option B)
    (pi : Pi) (h : A → B) (a : A) : B := (det pi a).getD (h a)

def preMarked {A B Pi : Type*} {Q : ℕ} (d : Observer A B Pi Q)
    (det : Pi → A → Option B) (pi : Pi) (a : Timed A B) : Prop :=
  d.inFirst a.1 = true ∧ ∃ x b, a.2 = some x ∧ det pi x = some b

/-- Exact ideal schedule: the raw uniform H is used by D1; D2 uses det(pi)
where defined and the SAME H elsewhere. pi is sampled independently from the
public law. Earlier answers are retained, even if programming contradicts them. -/
def idealTable {A B Pi : Type*} {Q : ℕ} (d : Observer A B Pi Q)
    (det : Pi → A → Option B) (pi : Pi) (h : A → B)
    (a : Timed A B) : Option B :=
  if d.inFirst a.1 = true then table h a else table (programmed det pi h) a

theorem ideal_agrees {A B Pi : Type*} {Q : ℕ} (d : Observer A B Pi Q)
    (det : Pi → A → Option B) (pi : Pi) (h : A → B) (a : Timed A B)
    (ha : ¬preMarked d det pi a) :
    idealTable d det pi h a = table (programmed det pi h) a := by
  by_cases ht : d.inFirst a.1 = true
  · simp only [idealTable, ht, ↓reduceIte]
    rcases a with ⟨j, a⟩
    cases a with
    | none => rfl
    | some a =>
      have hd : det pi a = none := by
        cases he : det pi a with
        | none => rfl
        | some b => exact False.elim (ha ⟨ht, a, b, rfl, he⟩)
      simp [table, programmed, hd]
  · simp [idealTable, ht]

/-- S2: agreement of the whole observer view, not just the terminal bit.
pi is literally shared. This holds off Hit alone; Pre is needed for the
separate ideal-preprocessing transport, not for this deterministic split. -/
theorem same_view_off_hit {A B Pi : Type*} {Q : ℕ}
    (d : Observer A B Pi Q) (p : Prover A B Pi) (det : Pi → A → Option B)
    (h fresh : A → B)
    (off : ¬touched d (table h) (p.publish h) (marked (hidden det p h))) :
    (p.publish h, trace d (table h) (p.publish h) Q) =
    (p.publish h, trace d (table (OracleSplit.split (hidden det p h) h fresh))
      (p.publish h) Q) := by
  congr 1
  apply trace_off_touched d _ _ _ _ _ off Q le_rfl
  intro a ha
  rcases a with ⟨j, a⟩
  cases a with
  | none => rfl
  | some a =>
    have hh : ¬hidden det p h a := fun hc => ha ⟨a, rfl, hc⟩
    simp [table, OracleSplit.split, hh]

section Game
variable {A B Pi C : Type*} [Fintype A] [Fintype B] [Fintype Pi] [Fintype C]

abbrev RealTape (A B C : Type*) := (A → B) × C × (A → B)
abbrev IdealTape (A B Pi : Type*) := Pi × (A → B)

def realWeight : RealTape A B C → ℚ := uniform

def idealWeight (pub : Pi → ℚ) (x : IdealTape A B Pi) : ℚ :=
  pub x.1 * uniform x.2

theorem realWeight_total [Nonempty B] [Nonempty C] :
    (∑ x : RealTape A B C, realWeight x) = 1 := by
  have hn : (Fintype.card (RealTape A B C) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [realWeight, uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem idealWeight_total [Nonempty B] (pub : Pi → ℚ) (hp : ∑ pi, pub pi = 1) :
    (∑ x : IdealTape A B Pi, idealWeight pub x) = 1 := by
  have hn : (Fintype.card (A → B) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [idealWeight, uniform, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have he (pi : Pi) : (Fintype.card (A → B) : ℚ) *
      (pub pi * (1 / Fintype.card (A → B))) = pub pi := by field_simp
  simp_rw [he]
  exact hp

def splitPair (p : C → Prover A B Pi) (det : Pi → A → Option B)
    (x : RealTape A B C) : Pi × (A → B) :=
  ((p x.2.1).publish x.1,
    OracleSplit.split (hidden det (p x.2.1) x.1) x.1 x.2.2)

def idealPair (det : Pi → A → Option B) (x : IdealTape A B Pi) : Pi × (A → B) :=
  (x.1, programmed det x.1 x.2)

/-- S1, explicit pointwise joint law, with no observer in its type. The ideal
side uses ONLY the public pub and det. A witness may parameterize p, never pub
or det. Fresh filling of hidden coordinates is included so that the law is a
well-typed total-table law; marginal publication equality is insufficient. -/
def BlindLaw (p : C → Prover A B Pi) (pub : Pi → ℚ) (det : Pi → A → Option B) : Prop :=
  SameLaw (realWeight (A := A) (B := B) (C := C)) (splitPair p det)
    (idealWeight pub) (idealPair det)

def Hit {Q : ℕ} (d : Observer A B Pi Q) (p : C → Prover A B Pi)
    (det : Pi → A → Option B) (x : RealTape A B C) : Prop :=
  touched d (table x.1) ((p x.2.1).publish x.1) (marked (hidden det (p x.2.1) x.1))

def Pre {Q : ℕ} (d : Observer A B Pi Q) (p : C → Prover A B Pi)
    (det : Pi → A → Option B) (x : RealTape A B C) : Prop :=
  touched d (table x.1) ((p x.2.1).publish x.1)
    (preMarked d det ((p x.2.1).publish x.1))

def Alias (p : C → Prover A B Pi) (x : RealTape A B C) : Prop :=
  (p x.2.1).aliases x.1

def realOut {Q : ℕ} (d : Observer A B Pi Q) (p : C → Prover A B Pi)
    (x : RealTape A B C) : Bool :=
  let pi := (p x.2.1).publish x.1
  d.output pi (trace d (table x.1) pi Q)

def idealOut {Q : ℕ} (d : Observer A B Pi Q) (det : Pi → A → Option B)
    (x : IdealTape A B Pi) : Bool :=
  d.output x.1 (trace d (idealTable d det x.1 x.2) x.1 Q)

/-- The complete published value is sampled witness-free on the right.
All observers with at most Q queries are quantified through d. The bound is
on ORIGINAL real mass; Pre and Alias are on that same tape. No S2 premise,
conclusion-shaped probability premise, or oracle-independent observer is used.
S5 is not needed for the generic theorem: all visible refusal information must
already be in Pi. Omitting refused-attempt contents is a concrete S1 obligation. -/
private theorem privacy_game_at [Nonempty B] [Nonempty C] {Q : ℕ} (p : C → Prover A B Pi)
    (pub : Pi → ℚ) (pub_nonneg : ∀ pi, 0 ≤ pub pi)
    (pub_total : ∑ pi, pub pi = 1) (det : Pi → A → Option B)
    (s1 : BlindLaw p pub det) (d : Observer A B Pi Q) :
    |mass realWeight (fun x => realOut d p x = true) -
      mass (idealWeight pub) (fun x => idealOut d det x = true)| ≤
    mass realWeight (Hit d p det) +
      mass realWeight (fun x => Pre d p det x ∨ Alias p x) := by
  let b : (Pi × (A → B)) → Prop := fun z =>
    touched d (table z.2) z.1 (preMarked d det z.1)
  let out : (Pi × (A → B)) → Prop := fun z =>
    d.output z.1 (trace d (table z.2) z.1 Q) = true
  let preI : IdealTape A B Pi → Prop := fun x =>
    touched d (idealTable d det x.1 x.2) x.1 (preMarked d det x.1)
  have hi (x : IdealTape A B Pi) : preI x ↔ b (idealPair det x) :=
    touched_invariant d _ _ _ _ (ideal_agrees d det x.1 x.2)
  have ht (x : IdealTape A B Pi) (hx : ¬preI x) :
      idealOut d det x = d.output x.1 (trace d (table (programmed det x.1 x.2)) x.1 Q) := by
    rw [idealOut, trace_off_touched d _ _ _ _ (ideal_agrees d det x.1 x.2) hx Q le_rfl]
  have hg : mass realWeight (fun x => out (splitPair p det x) ∧ ¬b (splitPair p det x)) =
      mass (idealWeight pub) (fun x => idealOut d det x = true ∧ ¬preI x) := by
    rw [law_event s1 (fun z => out z ∧ ¬b z)]
    apply Finset.sum_congr rfl
    intro x _
    have he : (out (idealPair det x) ∧ ¬b (idealPair det x)) ↔
        (idealOut d det x = true ∧ ¬preI x) := by
      by_cases hx : preI x
      · simp [hx, (hi x).mp hx]
      · rw [ht x hx]
        exact and_congr Iff.rfl (not_congr (hi x).symm)
    by_cases hx : out (idealPair det x) ∧ ¬b (idealPair det x)
    · have hy := he.mp hx
      simp only [hx, hy, ↓reduceIte]
    · have hy : ¬(idealOut d det x = true ∧ ¬preI x) := fun hy => hx (he.mpr hy)
      simp only [hx, hy, ↓reduceIte]
  have hb : mass realWeight (fun x => b (splitPair p det x)) =
      mass (idealWeight pub) preI := by
    rw [law_event s1 b]
    apply Finset.sum_congr rfl
    intro x _
    simp only [hi x]
  have hw : ∀ x : RealTape A B C, 0 ≤ realWeight x := by
    intro x
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hv : ∀ x : IdealTape A B Pi, 0 ≤ idealWeight pub x := by
    intro x
    exact mul_nonneg (pub_nonneg x.1) (div_nonneg zero_le_one (Nat.cast_nonneg _))
  have hoff (x : RealTape A B C) (hx : ¬Hit d p det x) :
      (realOut d p x = true ↔ out (splitPair p det x)) := by
    have hh := congrArg Prod.snd (same_view_off_hit d (p x.2.1) det x.1 x.2.2 hx)
    dsimp only at hh
    change d.output ((p x.2.1).publish x.1) _ = true ↔
      d.output ((p x.2.1).publish x.1) _ = true
    dsimp only [splitPair]
    rw [hh]
  have bound := identical_until_bad realWeight (idealWeight pub) hw hv
    (fun x => realOut d p x = true) (fun x => out (splitPair p det x))
    (fun x => idealOut d det x = true) (Hit d p det)
    (fun x => b (splitPair p det x)) preI hoff hg hb
  have hbad : mass realWeight (fun x => Hit d p det x ∨ b (splitPair p det x)) ≤
      mass realWeight (fun x => Hit d p det x ∨ Pre d p det x) := by
    apply mass_mono realWeight hw
    intro x hx
    rcases hx with hh | hp
    · exact Or.inl hh
    · by_cases hh : Hit d p det x
      · exact Or.inl hh
      · right
        rcases hp with ⟨j, hj, hb⟩
        have he := trace_off_touched d (table x.1) (table (splitPair p det x).2)
          (splitPair p det x).1 (marked (hidden det (p x.2.1) x.1))
          (by
            intro a ha
            rcases a with ⟨k, a⟩
            cases a with
            | none => rfl
            | some a =>
              have hn : ¬hidden det (p x.2.1) x.1 a := fun hc => ha ⟨a, rfl, hc⟩
              simp [splitPair, table, OracleSplit.split, hn]) hh j (Nat.le_of_lt hj)
        dsimp only [splitPair] at he hb
        exact ⟨j, hj, by rw [← he] at hb; exact hb⟩
  have hpre : mass realWeight (Pre d p det) ≤
      mass realWeight (fun x => Pre d p det x ∨ Alias p x) :=
    mass_mono realWeight hw (fun _ hp => Or.inl hp)
  have hunion := mass_union realWeight hw (Hit d p det) (Pre d p det)
  exact (bound.trans hbad).trans (hunion.trans (add_le_add (le_refl (mass realWeight (Hit d p det))) hpre))

def productWeight {O X : Type*} (ow : O → ℚ) (w : X → ℚ) (z : O × X) : ℚ :=
  ow z.1 * w z.2

theorem mass_product {O X : Type*} [Fintype O] [Fintype X]
    (ow : O → ℚ) (w : X → ℚ) (e : O × X → Prop) :
    mass (productWeight ow w) e = ∑ o, ow o * mass w (fun x => e (o,x)) := by
  simp only [mass, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : e (o,x) <;> simp [productWeight, hx]

/-- ONE generic composition for a whole witness family and ALL randomized
two-phase Q-query observers. The SAME pub and det are fixed before the witness
is quantified. Observer coins have an arbitrary independent finite law ow.
Every failure mass is on the original real tape, including observer coins.
The ideal publication and oracle programming do not reference the witness. -/
theorem privacy_game {W O : Type*} [Fintype O] [Nonempty B] [Nonempty C]
    {Q : ℕ} (family : W → C → Prover A B Pi) (valid : W → Prop)
    (pub : Pi → ℚ) (pub_nonneg : ∀ pi, 0 ≤ pub pi) (pub_total : ∑ pi, pub pi = 1)
    (det : Pi → A → Option B) (s1 : ∀ w, valid w → BlindLaw (family w) pub det)
    (ow : O → ℚ) (ow_nonneg : ∀ o, 0 ≤ ow o) (ow_total : ∑ o, ow o = 1) :
    ∀ w, valid w → ∀ d : O → Observer A B Pi Q,
    |mass (productWeight ow realWeight) (fun z => realOut (d z.1) (family w) z.2 = true) -
      mass (productWeight ow (idealWeight pub)) (fun z => idealOut (d z.1) det z.2 = true)| ≤
    mass (productWeight ow realWeight) (fun z => Hit (d z.1) (family w) det z.2) +
      mass (productWeight ow realWeight) (fun z => Pre (d z.1) (family w) det z.2 ∨
        Alias (family w) z.2) := by
  intro w hw d
  simp only [mass_product]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ o, |ow o * mass realWeight (fun x => realOut (d o) (family w) x = true) -
        ow o * mass (idealWeight pub) (fun x => idealOut (d o) det x = true)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro o _
      rw [← mul_sub, abs_mul, abs_of_nonneg (ow_nonneg o), ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (privacy_game_at (family w) pub pub_nonneg pub_total det (s1 w hw) (d o))
        (ow_nonneg o)

end Game

/-! The exposure interface below makes S3 and S4 structural rather than
assuming any per-cell probability. Each cell has an independent product
representation (Rest, Carrier). S4 factors its retained actual view through
the leakage alphabet; Rest must include the independent cached blind table.
The keep event may contain first-Hit, selection, refusal, and no earlier Alias.
No posterior is normalized. -/
section Exposure
variable {X R C L Y O : Type*} [Fintype X] [Fintype R] [Fintype C] [Fintype L]

theorem hit_from_carriers [Nonempty C] (Q N : ℕ) (w : X → ℚ) (hw : ∀ x, 0 ≤ w x)
    (rest : (Fin Q × Fin N) → X → R) (carrier : (Fin Q × Fin N) → X → C)
    (wr : (Fin Q × Fin N) → R → ℚ)
    (wr_nonneg : ∀ i r, 0 ≤ wr i r) (wr_total : ∀ i, ∑ r, wr i r = 1)
    (s3 : ∀ i, SameLaw w (fun x => (rest i x, carrier i x))
      (fun z : R × C => wr i z.1 / Fintype.card C) id)
    (enc : (Fin Q × Fin N) → R → C → O)
    (injective : ∀ i r, Function.Injective (enc i r))
    (keep : (Fin Q × Fin N) → X → Prop)
    (ell : (Fin Q × Fin N) → R → C → L)
    (blind : (Fin Q × Fin N) → R → L → Y)
    (actual : (Fin Q × Fin N) → X → Y) (guess : Y → O)
    (s4 : ∀ i x, keep i x → actual i x = blind i (rest i x)
      (ell i (rest i x) (carrier i x))) :
    mass w (fun x => ∃ i, keep i x ∧ guess (actual i x) =
      enc i (rest i x) (carrier i x)) ≤
      Q * N * ((Fintype.card L : ℚ) / Fintype.card C) := by
  have cells : ∀ i, mass w (fun x => keep i x ∧
      guess (actual i x) = enc i (rest i x) (carrier i x)) ≤
      (Fintype.card L : ℚ) / Fintype.card C := by
    intro i
    have hs := mass_mono w hw (e := fun x => keep i x ∧
      guess (actual i x) = enc i (rest i x) (carrier i x))
      (f := fun x => guess (blind i (rest i x) (ell i (rest i x) (carrier i x))) =
        enc i (rest i x) (carrier i x)) (by
          intro x hx
          simpa only [s4 i x hx.1] using hx.2)
    have hl := law_event (s3 i) (fun z : R × C =>
      guess (blind i z.1 (ell i z.1 z.2)) = enc i z.1 z.2)
    have hc := OracleLeak.bounded_leakage (wr i) (wr_nonneg i) (wr_total i)
      (fun _ _ => True) (ell i) (blind i) guess (enc i) (injective i)
    have he : mass (fun z : R × C => wr i z.1 / Fintype.card C)
        (fun z => guess (blind i z.1 (ell i z.1 z.2)) = enc i z.1 z.2) =
        OracleLeak.mass (wr i) (fun _ _ => True) (ell i) (blind i) guess (enc i) := by
      simp only [mass, Fintype.sum_prod_type, OracleLeak.mass]
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_filter]
      simp [OracleLeak.winners, Fintype.card_subtype, div_eq_mul_inv,
        mul_assoc, mul_comm, mul_left_comm]
    exact hs.trans (hl.le.trans (he.le.trans hc))
  have hu := OracleLeak.query_hit Q N (Fintype.card L) (Fintype.card C) w hw
    (fun i x => keep i x ∧ guess (actual i x) = enc i (rest i x) (carrier i x)) cells
  convert hu using 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ∃ i, keep i x ∧ guess (actual i x) = enc i (rest i x) (carrier i x)
  · simp [hx]
  · simp [hx]

end Exposure

section GameExposure
variable {A B Pi Coins R C L : Type*}
    [Fintype A] [Fintype B] [Fintype Pi] [Fintype Coins]
    [Fintype R] [Fintype C] [Fintype L]

def BeforeHit {Q : ℕ} (d : Observer A B Pi Q) (p : Coins → Prover A B Pi)
    (det : Pi → A → Option B) (x : RealTape A B Coins) (j : ℕ) : Prop :=
  ∀ k < j, ¬marked (hidden det (p x.2.1) x.1)
    (d.next ((p x.2.1).publish x.1) (trace d (table x.1) ((p x.2.1).publish x.1) k))

theorem prefix_before_hit {Q : ℕ} (d : Observer A B Pi Q)
    (p : Coins → Prover A B Pi) (det : Pi → A → Option B)
    (x : RealTape A B Coins) (j : ℕ) (hj : BeforeHit d p det x j) :
    (((p x.2.1).publish x.1), trace d (table x.1) ((p x.2.1).publish x.1) j) =
    ((splitPair p det x).1, trace d (table (splitPair p det x).2)
      (splitPair p det x).1 j) := by
  dsimp only [splitPair]
  congr 1
  apply trace_agree _ _ (marked (hidden det (p x.2.1) x.1)) _ j _ hj
  intro a ha
  rcases a with ⟨past, a⟩
  cases a with
  | none => rfl
  | some a =>
    have hn : ¬hidden det (p x.2.1) x.1 a := fun hc => ha ⟨a, rfl, hc⟩
    simp [table, splitPair, OracleSplit.split, hn]

/-- S3 is a product law for the carrier and ALL remaining randomness and an
injective address encoding on sealed sites. `cover` is only a read inventory,
not an exposure bound. S4 factors the public value and cached blind table,
on sealed sites, through Rest and at most card L leakage values. In particular
it is observer-free. The ACTUAL adaptive prefix factorization is derived here
from S2 on first-Hit cells; it is not another hypothesis. -/
theorem game_hit_bound [Nonempty B] [Nonempty Coins] [Nonempty C] {Q N : ℕ} (d : Observer A B Pi Q)
    (p : Coins → Prover A B Pi) (det : Pi → A → Option B)
    (site : Fin N → RealTape A B Coins → A)
    (cover : ∀ x a, hidden det (p x.2.1) x.1 a → ∃ i, site i x = a)
    (rest : (Fin Q × Fin N) → RealTape A B Coins → R)
    (carrier : (Fin Q × Fin N) → RealTape A B Coins → C)
    (wr : (Fin Q × Fin N) → R → ℚ)
    (wr_nonneg : ∀ i r, 0 ≤ wr i r) (wr_total : ∀ i, ∑ r, wr i r = 1)
    (s3 : ∀ i, SameLaw realWeight (fun x => (rest i x, carrier i x))
      (fun z : R × C => wr i z.1 / Fintype.card C) id)
    (enc : (Fin Q × Fin N) → R → C → A)
    (injective : ∀ i r, Function.Injective (enc i r))
    (address : ∀ i x, hidden det (p x.2.1) x.1 (site i.2 x) →
      site i.2 x = enc i (rest i x) (carrier i x))
    (ell : (Fin Q × Fin N) → R → C → L)
    (blind : (Fin Q × Fin N) → R → L → Pi × (A → B))
    (s4 : ∀ i x, hidden det (p x.2.1) x.1 (site i.2 x) →
      splitPair p det x = blind i (rest i x) (ell i (rest i x) (carrier i x))) :
    mass realWeight (Hit d p det) ≤ Q * N *
      ((Fintype.card L : ℚ) / Fintype.card C) := by
  let keep : (Fin Q × Fin N) → RealTape A B Coins → Prop := fun i x =>
    BeforeHit d p det x i.1 ∧ hidden det (p x.2.1) x.1 (site i.2 x)
  let actual : (Fin Q × Fin N) → RealTape A B Coins → Pi × List (Option B) := fun i x =>
    ((p x.2.1).publish x.1, trace d (table x.1) ((p x.2.1).publish x.1) i.1)
  let blindView : (Fin Q × Fin N) → R → L → Pi × List (Option B) := fun i r l =>
    ((blind i r l).1, trace d (table (blind i r l).2) (blind i r l).1 i.1)
  let guess : Pi × List (Option B) → Option A := fun z => (d.next z.1 z.2).2
  have off : ∀ i x, keep i x → actual i x =
      blindView i (rest i x) (ell i (rest i x) (carrier i x)) := by
    intro i x hx
    exact (prefix_before_hit d p det x i.1 hx.1).trans
      (congrArg (fun z : Pi × (A → B) =>
        (z.1, trace d (table z.2) z.1 i.1)) (s4 i x hx.2))
  have events (x : RealTape A B Coins) : Hit d p det x ↔
      ∃ i, keep i x ∧ guess (actual i x) = some (enc i (rest i x) (carrier i x)) := by
    constructor
    · intro hx
      change ∃ j < Q, _ at hx
      obtain ⟨a, ha, hh⟩ := (Nat.find_spec hx).2
      obtain ⟨n, hn⟩ := cover x a hh
      let i : Fin Q × Fin N := (⟨Nat.find hx, (Nat.find_spec hx).1⟩, n)
      have hs : hidden det (p x.2.1) x.1 (site n x) := by rw [hn]; exact hh
      refine ⟨i, ⟨?_, hs⟩, ?_⟩
      · intro k hk hb
        exact Nat.find_min hx hk ⟨Nat.lt_trans hk (Nat.find_spec hx).1, hb⟩
      · change (d.next _ _).2 = some _
        rw [← address i x hs]
        simpa only [i, hn] using ha
    · rintro ⟨i, hk, he⟩
      refine ⟨i.1, i.1.isLt, site i.2 x, ?_, hk.2⟩
      change (d.next _ _).2 = some _
      rw [address i x hk.2]
      exact he
  have hw : ∀ x : RealTape A B Coins, 0 ≤ realWeight x := by
    intro x
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hb := hit_from_carriers Q N realWeight hw rest carrier wr wr_nonneg wr_total
    s3 (fun i r c => some (enc i r c))
    (fun i r a b h => injective i r (Option.some.inj h)) keep ell blindView actual guess off
  have he : Hit d p det = (fun x => ∃ i, keep i x ∧
      guess (actual i x) = some (enc i (rest i x) (carrier i x))) :=
    funext (fun x => propext (events x))
  rw [he]
  exact hb
end GameExposure

/-- Arithmetic-only specialization. V=9 means the ENTIRE retained view has
at most nine carrier-dependent outcomes, not merely the refusal counter.
N=nTotal=25574312 counts all eight attempts, including refused reads;
M=2^256-1 safely bounds seed and digest carriers. The sharper mixed-carrier
rate and the Pre-or-Alias charge are explicit hypotheses here, not inferred
from a refusal inventory. The d term is an additional explicit arithmetic
allowance. No concrete attachment or computational sampling claim is made. -/
theorem numeric_corollary {A B Pi C W O : Type*}
    [Fintype A] [Fintype B] [Fintype Pi] [Fintype C] [Fintype O]
    [Nonempty B] [Nonempty C] {Q : ℕ}
    (family : W → C → Prover A B Pi) (valid : W → Prop) (pub : Pi → ℚ)
    (pub_nonneg : ∀ pi, 0 ≤ pub pi) (pub_total : ∑ pi, pub pi = 1)
    (det : Pi → A → Option B) (s1 : ∀ w, valid w → BlindLaw (family w) pub det)
    (ow : O → ℚ) (ow_nonneg : ∀ o, 0 ≤ ow o) (ow_total : ∑ o, ow o = 1)
    (w : W) (hw : valid w) (obs : O → Observer A B Pi Q)
    (hit_rate : mass (productWeight ow realWeight)
      (fun z => Hit (obs z.1) (family w) det z.2) ≤ Q * OracleBudget.hitRate)
    (pre_alias : mass (productWeight ow realWeight)
      (fun z => Pre (obs z.1) (family w) det z.2 ∨ Alias (family w) z.2) ≤
      OracleBudget.aliasBudget)
    (queries : Q ≤ 2^127) (d : ℚ) (hd : d < 1/(2:ℚ)^113) :
    16*d + 2*|mass (productWeight ow realWeight)
      (fun z => realOut (obs z.1) (family w) z.2 = true) -
      mass (productWeight ow (idealWeight pub))
        (fun z => idealOut (obs z.1) det z.2 = true)| < 1/(2:ℚ)^100 := by
  have composed := privacy_game family valid pub pub_nonneg pub_total det s1
    ow ow_nonneg ow_total w hw obs
  have h : |mass (productWeight ow realWeight)
      (fun z => realOut (obs z.1) (family w) z.2 = true) -
      mass (productWeight ow (idealWeight pub))
        (fun z => idealOut (obs z.1) det z.2 = true)| ≤ OracleBudget.gRO Q := by
    exact composed.trans (add_le_add hit_rate pre_alias)
  have hm := OracleBudget.gRO_mono queries
  have ht := OracleBudget.targetBudget d hd
  exact lt_of_le_of_lt (add_le_add (le_refl (16*d))
    (mul_le_mul_of_nonneg_left (h.trans hm) (by norm_num : (0:ℚ) ≤ 2))) ht

#print axioms realWeight_total
#print axioms idealWeight_total
#print axioms same_view_off_hit
#print axioms privacy_game
#print axioms hit_from_carriers
#print axioms game_hit_bound
#print axioms numeric_corollary
end PTOP.PrivacyGame
