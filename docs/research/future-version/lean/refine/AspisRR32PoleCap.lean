import AspisRR23TargetGuards
import AspisRRPublicErasureCut

/-! Parameterised pole allowance. The pole observer still requires the existing
source admissibility contract. No cardinality claim about the client is made. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round32
open AspisRR AspisRR.Fixed AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

def deltaBar (poleCap : Nat) : ℚ :=
  (poleCap : ℚ) * reductionMultiplicity / rawChallengeCount

def PoleSetBound {K : Type} (poleCap : Nat) (poles : AspisRR.Repaired.PoleObserver K) : Prop :=
  ∀ x w h lambda, AspisR1.LiteralProtocol.relation x w →
    (poles w h lambda).card ≤ poleCap

def S1Fixed (poleCap : Nat) (S : AspisRR.Simulator) (real : RealCall)
    (reachable : History → Prop) (εSim : Nat → ℚ) : Prop :=
  S1 S real reachable (deltaBar poleCap) εSim

theorem deltaBar_856 : deltaBar 856 = AspisRR.Fixed.deltaBar := rfl

theorem poles_856 {K : Type} (poles : AspisRR.Repaired.PoleObserver K) :
    PoleSetBound 856 poles ↔ AspisRR.Repaired.PoleSetBoundFixed poles := Iff.rfl

theorem S1_856 (S : AspisRR.Simulator) (real : RealCall)
    (reachable : History → Prop) (εSim : Nat → ℚ) :
    S1Fixed 856 S real reachable εSim ↔ AspisRR.Fixed.S1Fixed S real reachable εSim := Iff.rfl

theorem deltaBar_nonneg (poleCap : Nat) : 0 ≤ deltaBar poleCap := by
  unfold deltaBar
  positivity

/-- Exact domain, rather than assuming every Nat allowance is a probability. -/
theorem deltaBar_lt_one_iff (poleCap : Nat) :
    deltaBar poleCap < 1 ↔ poleCap * reductionMultiplicity < rawChallengeCount := by
  have hn : (0 : ℚ) < rawChallengeCount := by norm_num [rawChallengeCount]
  rw [deltaBar, div_lt_one hn]
  exact_mod_cast (Iff.rfl : poleCap * reductionMultiplicity < rawChallengeCount ↔ _)

theorem deltaBar_1088_range : 0 ≤ deltaBar 1088 ∧ deltaBar 1088 < 1 := by
  constructor
  · exact deltaBar_nonneg _
  · rw [deltaBar_lt_one_iff]
    norm_num [reductionMultiplicity, rawChallengeCount, fieldChallengeCount]

theorem abort_satisfies_S1 (poleCap : Nat)
    (range : poleCap * reductionMultiplicity < rawChallengeCount) :
    S1Fixed poleCap abortSimulator abortReal (fun _ => True) (fun _ => 0) := by
  have hd := (deltaBar_lt_one_iff poleCap).2 range
  refine ⟨deltaBar_nonneg _, hd, ?_⟩
  intro h hh x w valid
  have factor : 1 ≤ poleFactor (deltaBar poleCap) := by
    have positive : 0 < 1 - deltaBar poleCap := by linarith
    have inverse := mul_inv_cancel₀ (ne_of_gt positive)
    have nonnegative : 0 ≤ (1 - deltaBar poleCap)⁻¹ := le_of_lt (inv_pos.mpr positive)
    unfold poleFactor
    nlinarith [deltaBar_nonneg poleCap]
  refine ⟨?_, ?_, ?_⟩
  · simp [abortReal, IsLaw]
  · simp [abortSimulator, IsLaw]
  · intro E
    by_cases he : E (abortRecord h)
    · simpa [abortReal, abortSimulator, probability, he] using factor
    · simp [abortReal, abortSimulator, probability, he]

theorem empty_simulator_fails_S1 (poleCap : Nat) (x : Public) (w : Witness)
    (valid : AspisR1.LiteralProtocol.relation x w) (h : History) :
    ¬ S1Fixed poleCap (fun _ _ => []) abortReal (fun _ => True) (fun _ => 0) := by
  intro density
  have normalized := (density.2.2 h trivial x w valid).2.1.2
  simp at normalized

theorem excess_poles_fail {K : Type} (poleCap : Nat) (emitted poles : AspisRR.Repaired.PoleObserver K)
    (admissible : AspisRR.Repaired.PoleSetAdmissible emitted poles)
    (x : Public) (w : Witness) (h : History) (lambda : K)
    (valid : AspisR1.LiteralProtocol.relation x w)
    (excess : poleCap < (emitted w h lambda).card) : ¬ PoleSetBound poleCap poles := by
  intro good
  have bound := good x w h lambda valid
  rw [admissible] at bound
  exact (not_le_of_gt excess) bound

theorem empty_poles_satisfy {K : Type} (poleCap : Nat) :
    PoleSetBound poleCap (fun (_ : Witness) (_ : History) (_ : K) => ∅) := by
  intro x w h lambda valid
  simp

theorem fresh_chi_pole_mass {A : Type} [Fintype A] (poleCap : Nat)
    (μ : A → ℚ) (poles : Finset A) (atom : ℚ) (ha : 0 ≤ atom)
    (fresh : ∀ a, μ a ≤ atom) (cap : poles.card ≤ poleCap) :
    (∑ a ∈ poles, μ a) ≤ (poleCap : ℚ) * atom := by
  calc
    _ ≤ ∑ _a ∈ poles, atom := Finset.sum_le_sum (fun a _ => fresh a)
    _ = (poles.card : ℚ) * atom := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cap) ha

/-- The factor stays explicit, with eight attempted cuts per observed call. -/
def campaignPoleFactor (poleCap Q_P : Nat) : ℚ :=
  poleFactor (deltaBar poleCap) ^ (8 * Q_P)

#print axioms deltaBar_856
#print axioms poles_856
#print axioms S1_856
#print axioms deltaBar_nonneg
#print axioms deltaBar_lt_one_iff
#print axioms deltaBar_1088_range
#print axioms abort_satisfies_S1
#print axioms empty_simulator_fails_S1
#print axioms excess_poles_fail
#print axioms empty_poles_satisfy
#print axioms fresh_chi_pole_mass
end AspisRR.Round32
end
