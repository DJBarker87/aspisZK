import P4.Oracle
import Sound.Transcript

open Finset
open scoped Classical
noncomputable section
namespace V2.Sound.RO

variable {P X Y : Type} [Fintype X] [Fintype Y]

/-- A partial sampler can reject. No conditioning on success. -/
def Density (draw : X → Option Y) (b : ℚ) :=
  ∀ y, prob (event fun x => draw x = some y) ≤ b / Fintype.card Y

theorem transfer {draw : X → Option Y} {b : ℚ} (h : Density draw b) (E : Y → Prop) :
    prob (event fun x => ∃ y, draw x = some y ∧ E y) ≤ b * prob (event E) := by
  apply le_trans _ (show (event E).card * (b / (Fintype.card Y : ℚ)) =
      b * prob (event E) by unfold prob; ring).le
  apply charge (event E) (fun y => event (fun x => draw x = some y)) _ (fun y _ => h y)
  intro x hx
  obtain ⟨y,hy,he⟩ := occurs.mp hx
  exact ⟨y,occurs.mpr he,occurs.mpr hy⟩

variable (s : Test → Stage)

abbrev Sampler (X : Type) := ∀ i, X → Option (s i).coins

/-- The first read fixes the discrepancy table before the oracle answers. -/
abbrev Book (P X : Type) := Log P X → Key P → ∀ i, (s i).message

def fault (sample : Sampler s X) (book : Book s P X) : Fault P X :=
  fun l k x => match k with
  | .ask i n p d r => ∃ y, sample i x = some y ∧ (s i).bad (book l (.ask i n p d r) i) y
  | _ => False

theorem local_error (sample : Sampler s X) (book : Book s P X)
    (b : Test → ℚ) (nonneg : ∀ i, 0 ≤ b i)
    (density : ∀ i, Density (sample i) (b i))
    (rbr : ∀ i t, prob (event ((s i).bad t)) ≤ cost i)
    {ε : ℚ} (cap : ∀ i, b i * cost i ≤ ε)
    (l : Log P X) (k : Key P) : prob (event (fault s sample book l k)) ≤ ε := by
  have pos := (mul_nonneg (nonneg .eta) (cost_nonneg .eta)).trans (cap .eta)
  cases k with
  | ask i n p d r =>
    have h := rbr i (book l (.ask i n p d r) i)
    exact (transfer (density i) _).trans ((mul_le_mul_of_nonneg_left h (nonneg i)).trans (cap i))
  | _ =>
    rw [prob, show event _ = (∅ : Finset X) from by ext x; simp [occurs, fault],
      Finset.card_empty, Nat.cast_zero, zero_div]
    exact pos

def exactDraw : Sampler s (Tape s) := fun i x => some (x i)

theorem exact_density (i : Test) : Density (exactDraw s i) 1 := by
  intro y
  have h := sections (Equiv.piSplitAt i (fun j => (s j).coins))
    (fun _ => event fun x => x = y) (fun _ => (single_mass y).le)
  apply le_trans _ h
  apply prob_mono
  intro x hx
  rw [occurs] at hx ⊢
  exact occurs.mpr (Option.some.inj hx)

theorem scaled {b : ℚ} (hb : 0 ≤ b) (i : Test) :
    b * cost i ≤ b * R := by
  apply mul_le_mul_of_nonneg_left _ hb
  exact single_le_sum (fun j _ => cost_nonneg j) (all_tests i)

#print axioms transfer
#print axioms local_error
#print axioms exact_density
#print axioms scaled
end V2.Sound.RO
