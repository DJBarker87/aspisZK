import Weighted7
import Game7

noncomputable section
namespace V2.Closeout7
open Finset Sound Sound.RO Sound.RO.Exchange Sound.IOP Sound.Geom Cost2 Campaign
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

/-- Only parsed challenge requests incur a field error. Every request
still contributes to the hash term. -/
def price : Key Bytes → ℚ
  | .ask i _ _ _ _ => cost i
  | _ => 0

/-- Allow ten equality and ten masked rows, six final rounds, and as many
copy or auxiliary requests as there are calls in the verifier. -/
def submission : ℚ :=
  R + 9 * (cost .equality + cost .masked) + 5 * cost .finalRounds + 1369 * cost .copy

def allowance (Q k : ℕ) : ℚ := Q * readLimit + k * submission

/-- A deterministic condition on the byte strings requested along every
possible execution. It involves neither acceptance nor extraction. -/
def ScheduleFits (u : User) (L Q k : ℕ) : Prop :=
  L ≤ Q + 1369*k ∧ ∀ y : Words L,
    ∑ i : Fin L, price (parse (request u i (past i y))) ≤ allowance Q k

local notation "e₀" => v2EquivF_comp
local notation "D₀" => v2Geometry
local notation "S" => Sound.IOP.Game D₀ Record.excluded

private theorem impossible {A : Type} [Fintype A] :
    prob (event fun _ : A => False) ≤ factor * 0 := by
  rw [mul_zero, prob, show event (fun _ : A => False) = ∅ by ext; simp]
  simp only [card_empty, Nat.cast_zero, zero_div, le_refl]

theorem stage_bound (l : Log Bytes (Raw (v2 e₀))) (b : Key Bytes) :
    prob (event (Pin3.markedBad l b)) ≤ factor * price b := by
  have pos : 0 ≤ factor := zero_le_one.trans (by
    unfold factor
    exact le_trans (le_max_left _ _) (le_max_left _ _))
  cases b with
  | ask i n p d r =>
    have density : Density (grouped (v2 e₀) S Pin3.pack i) factor := fun z =>
      (grouped_density (v2 e₀) S Pin3.pack i z).trans
        (div_le_div_of_nonneg_right (limits e₀ i) (Nat.cast_nonneg _))
    exact (RO.transfer density _).trans
      (mul_le_mul_of_nonneg_left (per_stage D₀ v2_proximity i
        (Exchange.book D₀ v2Codes Pin3.reader l (.ask i n p d r) i)) pos)
  | _ => exact impossible

def error (Q k L : ℕ) : ℚ := factor * allowance Q k + J L

theorem missing {u : User} {L Q k : ℕ} (fits : ScheduleFits u L Q k) :
    prob (event fun y => ¬ Pin3.covered u L (byteRun u L [] y)) ≤ error Q k L := by
  have pos : 0 ≤ factor := zero_le_one.trans (by
    unfold factor
    exact le_trans (le_max_left _ _) (le_max_left _ _))
  rw [bytes e₀ u (once (proposed e₀ u)) (fun t => ¬ Pin3.covered u L t)]
  have h := sections (Equiv.refl (Group e₀ L × Noise e₀ L))
    (fun d => event fun w => ¬Clean Pin3.markedBad (liftLog e₀ u d w))
    (fun d => weighted (reads e₀ u d) Pin3.markedBad (fun b => factor * price b)
      stage_bound (causal e₀ u d) (cap := factor * allowance Q k) (fun w => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (fits.2 (exposed e₀ u d w)) pos))
  apply le_trans _ h
  apply prob_mono
  rintro ⟨w,d⟩ hw
  rw [occurs,occurs]
  exact fun ok => occurs.mp hw ⟨_,realisation e₀ u d w,ok⟩

#print axioms missing
end V2.Closeout7
