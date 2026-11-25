import AspisRR328Count

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round328
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round322
open AspisRR.Round323 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326

open AspisRR.Round327

/-- Fixed-length falling products make both binomials small symbolic calculations. -/
theorem choose_inventory : Nat.choose 264 22 = 68195348011044229845380276001600 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial,Nat.factorial]

theorem choose_domain : Nat.choose 262144 22 = 143459390671643080338858006328548634467103740668941284234642666778199466504034122047364474303283200 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial,Nat.factorial]

/-- Per-read coefficient in units of 2^-100 for the proposed 264-entry scanner charge. -/
def scannerPerReadUnits : ℚ :=
  ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) * (2:ℚ)^100

/-- Conservative all-origin count envelope; event integration remains separate. -/
def scannerCountCharge (Q_H k n : Nat) : ℚ :=
  (totalReadBound Q_H k n : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22)

def scannerCountUnits (Q_H k n : Nat) : ℚ :=
  (totalReadBound Q_H k n : ℚ) * scannerPerReadUnits

theorem scanner_charge_units (Q_H k n : Nat) :
    scannerCountCharge Q_H k n = scannerCountUnits Q_H k n / (2:ℚ)^100 := by
  unfold scannerCountCharge scannerCountUnits scannerPerReadUnits
  ring

theorem scanner_per_read_small : 0 < scannerPerReadUnits ∧
    scannerPerReadUnits < 1/(2:ℚ)^120 := by
  norm_num [scannerPerReadUnits,choose_inventory,choose_domain]

/-- Same work count t = Q_H + k + n; no adversary-content premise. -/
theorem scanner_count_work (Q_H k n : Nat) (positive : 1 ≤ Q_H+k+n) :
    scannerCountUnits Q_H k n < ((Q_H+k+n : Nat):ℚ) := by
  have count : totalReadBound Q_H k n ≤ 787618*(Q_H+k+n) := by
    unfold totalReadBound
    omega
  have countQ : (totalReadBound Q_H k n:ℚ) ≤ 787618*((Q_H+k+n:Nat):ℚ) := by
    exact_mod_cast count
  have pos : (0:ℚ) < ((Q_H+k+n:Nat):ℚ) := by exact_mod_cast (show 0 < Q_H+k+n by omega)
  have coeff := scanner_per_read_small
  have scaled := mul_le_mul_of_nonneg_right countQ (le_of_lt coeff.1)
  unfold scannerCountUnits
  have smaller : (787618:ℚ)*scannerPerReadUnits < 1 := by
    have : (787618:ℚ)/(2:ℚ)^120 < 1 := by norm_num
    nlinarith [coeff.2]
  nlinarith

theorem scanner_size_table :
    scannerCountUnits 0 1 0 = 2222*scannerPerReadUnits ∧
    scannerCountUnits 0 1 1 = 788729*scannerPerReadUnits ∧
    scannerCountUnits (2^40) (2^20) (2^20) = 1925388960855*scannerPerReadUnits := by
  norm_num [scannerCountUnits,totalReadBound]

theorem scanner_unit_upper_table :
    scannerCountUnits 0 1 0 < 2222/(2:ℚ)^120 ∧
    scannerCountUnits 0 1 1 < 788729/(2:ℚ)^120 ∧
    scannerCountUnits (2^40) (2^20) (2^20) < 1925388960855/(2:ℚ)^120 := by
  obtain ⟨a,b,c⟩ := scanner_size_table
  rw [a,b,c]
  have coeff := scanner_per_read_small.2
  constructor
  · nlinarith
  constructor <;> nlinarith

#print axioms choose_inventory
#print axioms choose_domain
#print axioms scanner_charge_units
#print axioms scanner_per_read_small
#print axioms scanner_count_work
#print axioms scanner_size_table
#print axioms scanner_unit_upper_table
end AspisRR.Round328
end
