import AspisRRSalt18Charge

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt18
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round197 AspisRR.Round201
open AspisRR.RoundSalt9 AspisRR.RoundSalt4 AspisRR.RoundSalt8
open AspisRR.Round205 AspisRR.Round206 AspisRR.RoundSalt12 AspisRR.RoundSalt14 AspisRR.RoundSalt6
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt16 AspisRR.RoundSalt17
attribute [local instance] Classical.propDecidable

theorem installed_finite_background {B : Type} [Fintype B] [Nonempty B]
    {n : Nat} (D : R3Data) (C : CampN n) (Hs : B → Bytes → State)
    (hτ : D.tag ≠ 16) (Qv : Fin n → Nat)
    (budget : ∀ (m : Fin n) (K : Bytes → State) (t : Fin (8 * n) → NZ),
      (viewS (sampleR D.P D.acc (tapeOf t)) (callCodeR3 D (tapeOf t)) K C m.val).1.length ≤ Qv m) :
    mean (fun t : Fin (8 * n) → NZ => mean (fun b : B =>
      mean (fun w : Fin n → Fin 24 → Om1 =>
        charge D C t (complete (Round102.install (derivAddress D t) (indexedValues w) emptyTable) (Hs b))))) ≤
      ((8 * n).choose 2 : ℚ) / ((2 : ℚ) ^ 256 - 1) +
        ∑ m : Fin n, (8 * (Qv m : ℚ)) / ((2 : ℚ) ^ 256 - 1) +
        ∑ m : Fin n, nhCall (Qv m + 6291457) := by
  simp_rw [installed_charge_eq]
  exact combined_finite_background D C Hs hτ Qv budget

#print axioms installed_finite_background
end AspisRR.RoundSalt18
end
