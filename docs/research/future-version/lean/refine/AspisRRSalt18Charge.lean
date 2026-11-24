import AspisRRSalt18Score

/-! Transport of the round 16 charge sheet along the installed-oracle identity. -/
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

def charge {n : Nat} (D : R3Data) (C : CampN n) (t : Fin (8 * n) → NZ)
    (K : Bytes → State) : ℚ :=
  if Function.Injective t then
    ∑ m : Fin n, (if NoTouch D (tapeOf t) m.val
      (viewS (sampleR D.P D.acc (tapeOf t)) (callCodeR3 D (tapeOf t)) K C m.val).1
      then NodeHitCall D (tapeOf t) C K m.val else 1)
  else 1

/-- This equality is pointwise in the background, including the seed-collision branch. -/
theorem installed_charge_eq {n : Nat} (D : R3Data) (C : CampN n)
    (t : Fin (8 * n) → NZ) (H : Bytes → State) (w : Fin n → Fin 24 → Om1) :
    charge D C t (complete (Round102.install (derivAddress D t) (indexedValues w) emptyTable) H) =
      TotR3 D C H t w := by
  by_cases ht : Function.Injective t
  · rw [installed_eq_ovAll D t ht H w]
    rfl
  · simp only [charge, TotR3, if_neg ht]

#print axioms installed_charge_eq
end AspisRR.RoundSalt18
end
