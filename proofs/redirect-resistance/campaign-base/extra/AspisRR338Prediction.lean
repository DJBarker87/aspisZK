import AspisRR338Prestart
import AspisRR196_195Arms
import AspisRR321Seeds
import AspisRR328Count

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round338
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- One seed test per prefix address, and one salt test per owning position.
This is a test of a supplied prefix, not the campaign event definition. -/
def prefixPrediction {N : Nat} (qs : List Bytes) (s : State) (salts : Fin N → State) : Prop :=
  (∃ q ∈ qs, bytes s = Round196.seedSlice q) ∨
    ∃ position q, q ∈ qs ∧ bytes (salts position) = Round123.seedSuffix q

/-- Fixed-prefix kernel. Both seed and salt vector are product-uniform; no
posterior-entropy assertion is made. -/
theorem prefix_prediction_bound (N Q : Nat) (qs : List Bytes) (budget : qs.length ≤ Q) :
    mean (fun c : State × (Fin N → State) =>
      if prefixPrediction qs c.1 c.2 then (1:ℚ) else 0) ≤
      ((N+1:Nat):ℚ)*Q/(2:ℚ)^256 := by
  have point (s : State) (salts : Fin N → State) :
      (if prefixPrediction qs s salts then (1:ℚ) else 0) ≤
      (if ∃ q ∈ qs, bytes s = Round196.seedSlice q then (1:ℚ) else 0) +
      (if ∃ position q, q ∈ qs ∧ bytes (salts position) = Round123.seedSuffix q
        then (1:ℚ) else 0) := by
    unfold prefixPrediction
    split <;> split <;> split <;> norm_num at * <;> tauto
  calc
    _ ≤ mean (fun c : State × (Fin N → State) =>
        (if ∃ q ∈ qs, bytes c.1 = Round196.seedSlice q then (1:ℚ) else 0) +
        (if ∃ position q, q ∈ qs ∧ bytes (c.2 position) = Round123.seedSuffix q
          then (1:ℚ) else 0)) := FS.mean_mono (fun c => point c.1 c.2)
    _ = mean (fun s : State => if ∃ q ∈ qs, bytes s = Round196.seedSlice q then (1:ℚ) else 0) +
        mean (fun salts : Fin N → State =>
          if ∃ position q, q ∈ qs ∧ bytes (salts position) = Round123.seedSuffix q
            then (1:ℚ) else 0) := by
      rw [Round196.mean_add']
      apply congrArg₂ (fun a b : ℚ => a+b)
      · rw [mean_prod (fun (s : State) (_ : Fin N → State) =>
          if ∃ q ∈ qs, bytes s = Round196.seedSlice q then (1:ℚ) else 0)]
        simp only [mean_const]
      · rw [mean_prod (fun (_ : State) (salts : Fin N → State) =>
          if ∃ position q, q ∈ qs ∧ bytes (salts position) = Round123.seedSuffix q
            then (1:ℚ) else 0)]
        simp only [mean_const]
    _ ≤ (qs.length:ℚ)/(2:ℚ)^256 + (qs.length:ℚ)*N/(2:ℚ)^256 :=
      add_le_add (Round196.slice_guess qs) (Round123.campaign_seed_guess qs)
    _ ≤ ((N+1:Nat):ℚ)*Q/(2:ℚ)^256 := by
      have h : (qs.length:ℚ) ≤ Q := by exact_mod_cast budget
      have hN : (0:ℚ) ≤ N := by positivity
      push_cast
      calc
        _ = (qs.length:ℚ)*(N+1)/(2:ℚ)^256 := by ring
        _ ≤ (Q:ℚ)*(N+1)/(2:ℚ)^256 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
        _ = _ := by ring

/-- Adaptive lazy-oracle version for a prefix program independent of the one
owning seed/salt coordinate. Its source instantiation is a separate obligation. -/
theorem prefix_program_prediction_bound {O : Type} (N Q : Nat)
    (P : Program Bytes State O) (table : Table Bytes State)
    (budget : ∀ H, (eval H P).1.length ≤ Q) :
    mean (fun c : State × (Fin N → State) => lazyMean P table (fun r =>
      if prefixPrediction (r.1.map Prod.fst) c.1 c.2 then (1:ℚ) else 0)) ≤
      ((N+1:Nat):ℚ)*Q/(2:ℚ)^256 := by
  rw [Round123.mean_lazy_comm]
  apply Round102.lazyMean_bound
  intro H
  exact prefix_prediction_bound N Q _ (by rw [List.length_map]; exact budget _)

/-- Candidate arithmetic only: the actual campaign domination is not asserted
by this definition. N = 262144; Q includes every origin by round 328. -/
def candidatePrestartCharge (Q_H k n : Nat) : ℚ :=
  (n:ℚ) * 262145 * Round320.totalReadBound Q_H k n / (2:ℚ)^256 + Round321.seedCollision n

def candidatePrestartUnits (Q_H k n : Nat) : ℚ :=
  candidatePrestartCharge Q_H k n * (2:ℚ)^100

theorem candidate_units_formula (Q_H k n : Nat) :
    candidatePrestartUnits Q_H k n =
      ((n:ℚ)*262145*Round320.totalReadBound Q_H k n + (n.choose 2:ℚ))/(2:ℚ)^156 := by
  unfold candidatePrestartUnits candidatePrestartCharge Round321.seedCollision
  norm_num [show (2:ℚ)^256 = (2:ℚ)^156*(2:ℚ)^100 by norm_num]
  ring

theorem candidate_size_table :
    candidatePrestartUnits 0 1 0 = 0 ∧
    candidatePrestartUnits 0 1 1 = 206761363705/(2:ℚ)^156 ∧
    candidatePrestartUnits (2^40) (2^20) (2^20) = 529248906530110321459200/(2:ℚ)^156 := by
  simp only [candidate_units_formula]
  norm_num [Round320.totalReadBound,Nat.choose_two_right]

theorem candidate_size_gate :
    candidatePrestartUnits 0 1 0 < (0+1+0:Nat) ∧
    candidatePrestartUnits 0 1 1 < 1/(2:ℚ)^100 ∧
    candidatePrestartUnits 0 1 1 < (0+1+1:Nat) ∧
    candidatePrestartUnits (2^40) (2^20) (2^20) < 1/(2:ℚ)^70 ∧
    candidatePrestartUnits (2^40) (2^20) (2^20) < ((2^40+2^20+2^20:Nat):ℚ) := by
  rw [candidate_size_table.1,candidate_size_table.2.1,candidate_size_table.2.2]
  norm_num

#print axioms prefix_prediction_bound
#print axioms prefix_program_prediction_bound
#print axioms candidate_units_formula
#print axioms candidate_size_table
#print axioms candidate_size_gate
end AspisRR.Round338
end
