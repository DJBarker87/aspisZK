import AspisRRObligationS3Fixed

/-! Round 18: the mandatory numerical pole allowance, not a privacy density
proof for the client. As in old S1, real and reachable require source
instances; old_density_unreachable records why that join cannot be omitted.
The guards below use ALL histories and epsilon zero, with one explicit toy
real law. They do not claim that toy Real is the client. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed

/-- Host RR LEAD-NOTES, coin-rejecting S ruling; SIM-CONFORMANCE.md:63-65.
256-bit raw digest atom denominator. -/
def rawChallengeCount : Nat := 2 ^ 256

/-- Same ruling: K is the degree-four M31 tower, not a uniform 256-bit field. -/
def fieldChallengeCount : Nat := (2 ^ 31 - 1) ^ 4

/-- ceil(N/q), integer arithmetic, before conversion to rational atom mass. -/
def reductionMultiplicity : Nat :=
  (rawChallengeCount + fieldChallengeCount - 1) / fieldChallengeCount

/-- One pole cut. Up to eight cuts remain up to eight factors per call. -/
def deltaBar : ℚ := 856 * (reductionMultiplicity : ℚ) / (rawChallengeCount : ℚ)

def S1Fixed (S : Simulator) (real : RealCall) (reachable : History → Prop)
    (εSim : Nat → ℚ) : Prop := S1 S real reachable deltaBar εSim

/-- Only 256-bit integer arithmetic is normalized here: no recurrence or
generated certificate is unfolded. -/
theorem deltaBar_range : 0 ≤ deltaBar ∧ deltaBar < 1 := by
  norm_num [deltaBar, reductionMultiplicity, rawChallengeCount, fieldChallengeCount]

def abortReal : RealCall := fun _ _ h => [(abortRecord h, 1)]

theorem abort_satisfies_S1Fixed :
    S1Fixed abortSimulator abortReal (fun _ => True) (fun _ => 0) := by
  refine ⟨deltaBar_range.1, deltaBar_range.2, ?_⟩
  intro h hh x w valid
  have factor : 1 ≤ poleFactor deltaBar := by
    have positive : 0 < 1 - deltaBar := by linarith [deltaBar_range.2]
    have inverse := mul_inv_cancel₀ (ne_of_gt positive)
    have nonnegative : 0 ≤ (1 - deltaBar)⁻¹ := le_of_lt (inv_pos.mpr positive)
    unfold poleFactor
    nlinarith [deltaBar_range.1]
  refine ⟨?_, ?_, ?_⟩
  · simp [abortReal, IsLaw]
  · simp [abortSimulator, IsLaw]
  · intro E
    by_cases he : E (abortRecord h)
    · simpa [abortReal, abortSimulator, probability, he] using factor
    · simp [abortReal, abortSimulator, probability, he]

/-- A zero-mass simulator fails the normalized density obligation even at
epsilon zero. x,w are a supplied valid-domain test case, not a hypothesis
asserting density. reachable is True, so no history can be excluded. -/
theorem empty_simulator_fails_S1Fixed (x : Public) (w : Witness)
    (valid : AspisR1.LiteralProtocol.relation x w) (h : History) :
    ¬ S1Fixed (fun _ _ => []) abortReal (fun _ => True) (fun _ => 0) := by
  intro density
  have normalized := (density.2.2 h trivial x w valid).2.1.2
  simp at normalized

#print axioms deltaBar_range
#print axioms abort_satisfies_S1Fixed
#print axioms empty_simulator_fails_S1Fixed
end AspisRR.Fixed
end
