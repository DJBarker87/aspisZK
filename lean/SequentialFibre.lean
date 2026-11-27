import Mathlib.Tactic

/-! Authored finite model, not translator output. Histories are newest-first.
`joint` is the joint atom mass of the retained history and current hidden seed.
A retry retains the history and replaces the seed with a fresh independent uniform
seed. Public stops are public kernels (use an absorbing public stop symbol).
No record function is required to be linear. -/
noncomputable section
open scoped BigOperators
namespace PTOP.SequentialFibre
attribute [local instance] Classical.propDecidable
variable {W R Y : Type*} [Fintype R] [DecidableEq R] [DecidableEq Y]

inductive Step (W R Y : Type*) where
  | kernel (kernel : Y → ℚ)
  | record (f : W → R → Y) (support : Finset Y)
  | retry (kernel : Y → ℚ)

variable (step : List Y → Step W R Y)

/-- All records in the current attempt; earlier attempts remain in history. -/
def consistent (w : W) : List Y → Finset R
  | [] => Finset.univ
  | y :: h => match step h with
    | .kernel _ => consistent w h
    | .record f _ => (consistent w h).filter (fun r => f w r = y)
    | .retry _ => Finset.univ

/-- Common likelihood of each consistent seed; initial seed is uniform. -/
def weight (w : W) : List Y → ℚ
  | [] => 1 / Fintype.card R
  | y :: h => match step h with
    | .kernel k => k y * weight w h
    | .record _ _ => weight w h
    | .retry k => k y * (weight w h * (consistent step w h).card) / Fintype.card R

def real (w : W) (h : List Y) : ℚ := weight step w h * (consistent step w h).card

def joint (w : W) (h : List Y) (r : R) : ℚ :=
  if r ∈ consistent step w h then weight step w h else 0

def simulator : List Y → ℚ
  | [] => 1
  | y :: h => simulator h * match step h with
    | .kernel k => k y
    | .record _ s => if y ∈ s then 1 / s.card else 0
    | .retry k => k y

/-- Exact natural-number counting condition, including zero outside support. -/
def Balanced (e : Finset R) (f : R → Y) (s : Finset Y) : Prop :=
  ∀ y, if y ∈ s then (e.filter (fun r => f r = y)).card * s.card = e.card
    else (e.filter (fun r => f r = y)).card = 0

/-- The only source-instance record premise. It is needed only on reached
histories, for each witness in the domain (restrict W to that subtype). -/
def RecordCondition : Prop := ∀ (w : W) (h : List Y) (f : W → R → Y) (s : Finset Y),
  step h = .record f s → real step w h ≠ 0 →
  Balanced (consistent step w h) (f w) s

theorem joint_sum (w : W) (h : List Y) :
    ∑ r, joint step w h r = real step w h := by
  classical
  simp [joint, real, Finset.sum_ite_mem, mul_comm]

theorem joint_initial (r : R) (w : W) :
    joint step w [] r = 1 / Fintype.card R := by simp [joint, consistent, weight]

theorem joint_public (w : W) (h : List Y) (y : Y) (k : Y → ℚ)
    (hs : step h = .kernel k) (r : R) :
    joint step w (y::h) r = k y * joint step w h r := by
  simp [joint, consistent, weight, hs, mul_ite]

theorem joint_record (w : W) (h : List Y) (y : Y) (f : W → R → Y)
    (s : Finset Y) (hs : step h = .record f s) (r : R) :
    joint step w (y::h) r = if f w r = y then joint step w h r else 0 := by
  simp only [joint, consistent, weight, hs, Finset.mem_filter]
  split_ifs <;> simp_all

theorem joint_retry (w : W) (h : List Y) (y : Y) (k : Y → ℚ)
    (hs : step h = .retry k) (r : R) :
    joint step w (y::h) r = k y * (∑ old, joint step w h old) / Fintype.card R := by
  rw [joint_sum]
  simp [joint, consistent, weight, hs, real]

/-- No normalization at a zero-mass history is used. -/
theorem record_null (w : W) (h : List Y) (y : Y) (f : W → R → Y)
    (s : Finset Y) (hs : step h = .record f s) (hz : real step w h = 0) :
    real step w (y::h) = 0 := by
  unfold real at *
  rcases mul_eq_zero.mp hz with hw | he
  · simp [weight, hs, hw]
  · have hc : (consistent step w h).card = 0 := by exact_mod_cast he
    have empty := Finset.card_eq_zero.mp hc
    simp [consistent, hs, empty]

/-- Complete atom-law equality for every finite horizon, hence for every event
on complete bounded transcripts. It includes all stopped/retried histories.
Public kernels must be probability kernels for these atom weights to be laws;
this theorem does not need to assume their normalization to establish equality. -/
theorem complete_transcript [Nonempty R] (condition : RecordCondition step)
    (w : W) (h : List Y) : real step w h = simulator step h := by
  induction h with
  | nil => simp [real, weight, consistent, simulator, Fintype.card_ne_zero]
  | cons y h ih =>
    cases hs : step h with
    | kernel k => simpa [real, weight, consistent, simulator, hs, mul_assoc, mul_comm,
        mul_left_comm] using congrArg (fun x : ℚ => k y * x) ih
    | retry k =>
      have hr : (Fintype.card R : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [real, weight, consistent, simulator, hs, Finset.card_univ]
      rw [div_mul_cancel₀ _ hr]
      simpa [real, mul_comm, mul_left_comm, mul_assoc] using congrArg (fun x : ℚ => k y * x) ih
    | record f s =>
      by_cases hz : real step w h = 0
      · have hz' : simulator step h = 0 := ih.symm.trans hz
        simp [record_null step w h y f s hs hz, simulator, hs, hz']
      · have hb := condition w h f s hs hz y
        by_cases hy : y ∈ s
        · simp only [hy, ↓reduceIte] at hb
          have hn : (consistent step w h).card ≠ 0 := by
            intro he; apply hz; simp [real, he]
          have sn : s.card ≠ 0 := by intro he; simp [he] at hb; exact hn hb.symm
          have sq : (s.card : ℚ) ≠ 0 := by exact_mod_cast sn
          have hbq : ((consistent step w h).filter (fun r => f w r = y)).card *
              (s.card : ℚ) = (consistent step w h).card := by exact_mod_cast hb
          simp only [real, weight, consistent, simulator, hs, hy, ↓reduceIte]
          rw [← ih]
          unfold real
          rw [mul_one_div]
          apply (eq_div_iff sq).2
          calc
            _ = weight step w h *
                (((consistent step w h).filter (fun r => f w r = y)).card * (s.card : ℚ)) := by ring
            _ = _ := by rw [hbq]
        · simp only [hy, ↓reduceIte] at hb
          simp [real, weight, consistent, simulator, hs, hy, hb]

theorem witness_independent [Nonempty R] (condition : RecordCondition step)
    (w₀ w₁ : W) (h : List Y) : real step w₀ h = real step w₁ h := by
  rw [complete_transcript step condition, complete_transcript step condition]

/-- Conditional uniformity on the actual consistent set, not on a fresh
product residual. This identity is valid even at zero mass. -/
theorem posterior_identity (w : W) (h : List Y) (r : R) :
    joint step w h r * (consistent step w h).card =
      if r ∈ consistent step w h then real step w h else 0 := by
  simp [joint, real, ite_mul]

/-- Equal cardinal fibres and a supported image give the counting condition. -/
theorem balanced_of_equal (e : Finset R) (f : R → Y) (s : Finset Y)
    (inside : ∀ r ∈ e, f r ∈ s)
    (equal : ∀ y ∈ s, ∀ z ∈ s,
      (e.filter (fun r => f r = y)).card = (e.filter (fun r => f r = z)).card) :
    Balanced e f s := by
  intro y
  split_ifs with hy
  · have hc := Finset.card_eq_sum_card_fiberwise inside
    calc
      _ = ∑ z ∈ s, (e.filter (fun r => f r = y)).card := by simp [mul_comm]
      _ = ∑ z ∈ s, (e.filter (fun r => f r = z)).card := by
        apply Finset.sum_congr rfl; intro z hz; exact equal y hy z hz
      _ = e.card := hc.symm
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨hr,he⟩ := Finset.mem_filter.mp hr
    exact hy (he ▸ inside r hr)

section Affine
variable {A T : Type*} [Fintype A] [DecidableEq A] [AddCommGroup A]
  [DecidableEq T] [AddCommGroup T]

/-- Translation preserves a coset of K exactly. -/
theorem coset_translate (K : AddSubgroup A) (a₀ d a : A) (hd : d ∈ K) :
    a + d - a₀ ∈ K ↔ a - a₀ ∈ K := by
  have he : a + d - a₀ = (a - a₀) + d := by abel
  rw [he]
  constructor
  · intro h; have := K.sub_mem h hd; simpa using this
  · intro h; exact K.add_mem h hd

/-- Affine sufficient condition: the current feasible set is a coset and its
actual affine image is the same public support. Linearity over a field is a
special case of this additive-group statement. -/
theorem affine_balanced (K : AddSubgroup A) (L : A →+ T) (a₀ : A) (c : T)
    (e : Finset A) (s : Finset T)
    (coset : ∀ a, a ∈ e ↔ a - a₀ ∈ K)
    (image : e.image (fun a => L a + c) = s) :
    Balanced e (fun a => L a + c) s := by
  apply balanced_of_equal
  · intro a ha; rw [← image]; exact Finset.mem_image_of_mem _ ha
  · intro y hy z hz
    rw [← image] at hy hz
    obtain ⟨ay,hay,hey⟩ := Finset.mem_image.mp hy
    obtain ⟨az,haz,hez⟩ := Finset.mem_image.mp hz
    have hd : az - ay ∈ K := by
      have := K.sub_mem ((coset az).mp haz) ((coset ay).mp hay)
      convert this using 1 <;> abel
    have hdelta : L (az - ay) = z - y := by
      rw [map_sub]; rw [← hey, ← hez]; abel
    apply Finset.card_bij (fun a _ => a + (az - ay))
    · intro a ha
      obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
      apply Finset.mem_filter.mpr
      constructor
      · exact (coset _).mpr ((coset_translate K a₀ (az-ay) a hd).mpr ((coset a).mp ha))
      · rw [map_add, hdelta]; rw [← he]; abel
    · intro a ha b hb hab
      exact add_right_cancel hab
    · intro b hb
      obtain ⟨hb,he⟩ := Finset.mem_filter.mp hb
      refine ⟨b - (az-ay), ?_, by abel⟩
      apply Finset.mem_filter.mpr
      constructor
      · apply (coset _).mpr
        have hh := (coset_translate K a₀ (-(az-ay)) b (K.neg_mem hd)).mpr ((coset b).mp hb)
        simpa only [sub_eq_add_neg] using hh
      · rw [map_sub, hdelta]; rw [← he]; abel

/-- A record affine in both blocks intersects the old joint affine feasible
set with an affine hyperplane; differences lie in the old direction kernel
intersected with the new record kernel. This does NOT give a product posterior. -/
theorem affine_record_update {B : Type*} [AddCommGroup B]
    (K : AddSubgroup A) (P : A →+ B) (e : Set A) (a₀ a₁ : A) (v : B)
    (coset : ∀ a, a ∈ e ↔ a - a₀ ∈ K) (ha₁ : a₁ ∈ e) (hv : P a₁ = v) :
    ∀ a, (a ∈ e ∧ P a = v) ↔ a - a₁ ∈ K ⊓ P.ker := by
  intro a
  have ha₀ := (coset a₁).mp ha₁
  constructor
  · rintro ⟨ha,hv'⟩
    constructor
    · have hh := K.sub_mem ((coset a).mp ha) ha₀
      have he : a - a₀ - (a₁ - a₀) = a - a₁ := by abel
      rw [he] at hh
      exact hh
    · change P (a-a₁) = 0; rw [map_sub, hv', hv, sub_self]
  · rintro ⟨ha,hp⟩
    constructor
    · apply (coset a).mpr
      have hh := K.add_mem ha ha₀
      have he : (a-a₁)+(a₁-a₀) = a-a₀ := by abel
      rw [he] at hh
      exact hh
    · change P (a-a₁) = 0 at hp
      rw [map_sub, hv, sub_eq_zero] at hp
      exact hp
end Affine

section Block
variable {A B T : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [AddCommGroup A] [AddCommGroup T] [DecidableEq T]

def slice (e : Finset (A × B)) (b : B) : Finset A :=
  Finset.univ.filter (fun a => (a,b) ∈ e)

theorem card_slices (e : Finset (A × B)) : e.card = ∑ b, (slice e b).card := by
  have h := Finset.card_eq_sum_card_fiberwise (s := e) (t := Finset.univ)
    (f := Prod.snd) (by intro p hp; exact Finset.mem_univ _)
  rw [h]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [← he] using hp
  · intro p hp q hq he
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    exact Prod.ext he (hp'.trans hq'.symm)
  · intro a ha
    refine ⟨(a,b), ?_, rfl⟩
    simpa [slice] using ha

/-- Summing balanced slices needs no independence or uniformity of the b
posterior. Empty b-slices are permitted. -/
theorem balanced_slices (e : Finset (A × B)) (f : A × B → T) (s : Finset T)
    (each : ∀ b, Balanced (slice e b) (fun a => f (a,b)) s) :
    Balanced e f s := by
  intro y
  have hf := card_slices (e.filter (fun p => f p = y))
  have he := card_slices e
  have hs : ∀ b, slice (e.filter (fun p => f p = y)) b =
      (slice e b).filter (fun a => f (a,b) = y) := by
    intro b; ext a; simp [slice]
  simp_rw [hs] at hf
  split_ifs with hy
  · rw [hf, Finset.sum_mul, he]
    apply Finset.sum_congr rfl
    intro b hb
    simpa only [hy, ↓reduceIte] using each b y
  · rw [hf]
    apply Finset.sum_eq_zero
    intro b hb
    simpa only [hy, ↓reduceIte] using each b y

/-- Block sufficient condition. Carry this slice-coset invariant on the actual
E_w(h), with one common direction K and common affine image S, at EVERY reached
record. Centres and the supported b-set may depend on witness/history/b. -/
theorem block_balanced (e : Finset (A × B)) (K : AddSubgroup A) (L : A →+ T)
    (N : B → T) (s : Finset T) (a₀ : B → A)
    (cosets : ∀ b, (slice e b) = ∅ ∨
      (∀ a, a ∈ slice e b ↔ a - a₀ b ∈ K))
    (images : ∀ b, (slice e b).Nonempty →
      (slice e b).image (fun a => L a + N b) = s) :
    Balanced e (fun p => L p.1 + N p.2) s := by
  apply balanced_slices
  intro b
  rcases cosets b with empty | coset
  · intro y; simp [empty]
  · have ne : (slice e b).Nonempty := by
      refine ⟨a₀ b, (coset _).mpr ?_⟩; simp
    exact affine_balanced K L (a₀ b) (N b) (slice e b) s coset (images b ne)

/-- For f(a,b)=L a+N b, conditioning on y changes each nonempty a-slice
from a₀(b)+K to a₁(b)+(K ∩ ker L), provided a₁ is feasible. Thus K is updated
uniformly across b and w, but b support/centres can change. For a record affine
in both blocks use N(b)=M b+c; the JOINT direction is intersected with the
kernel of (a,b)↦L a+M b (affine_record_update). Reusability still requires the
next common-image condition; it is not implied by being affine. -/
theorem block_record_update (K : AddSubgroup A) (L : A →+ T)
    (e : Finset (A × B)) (N : B → T) (a₀ a₁ : B → A) (y : T)
    (old : ∀ b a, a ∈ slice e b ↔ a - a₀ b ∈ K)
    (feasible : ∀ b, (a₁ b,b) ∈ e ∧ L (a₁ b) + N b = y) :
    ∀ b a, (a,b) ∈ e.filter (fun p => L p.1 + N p.2 = y) ↔
      a - a₁ b ∈ K ⊓ L.ker := by
  intro b a
  have h := affine_record_update K L {x | (x,b) ∈ e} (a₀ b) (a₁ b)
    (y - N b) (by intro x; simpa [slice] using old b x)
    (feasible b).1 ((eq_sub_iff_add_eq).mpr (feasible b).2) a
  simpa [Finset.mem_filter, eq_sub_iff_add_eq] using h
end Block

#print axioms block_balanced
#print axioms block_record_update
#print axioms affine_balanced
#print axioms affine_record_update
#print axioms complete_transcript
#print axioms witness_independent
#print axioms joint_retry
#print axioms posterior_identity
end PTOP.SequentialFibre
