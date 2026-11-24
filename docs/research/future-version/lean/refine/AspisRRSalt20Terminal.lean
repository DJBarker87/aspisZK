import AspisRRSalt17Terminal
import AspisRR164Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt20
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11
attribute [local instance] Classical.propDecidable

/-- The genR3 terminal mass is dominated by the window event on its own END observation. -/
theorem terminal_mass_window {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (tape : RTape) :
    Round154.mass (genR3 D tape C dec) (Round164.TerminalArm dec) ≤
      Round154.mass (genR3 D tape C dec) (fun z =>
        ∃ id, Round153.HonestLabelWindow Round153.byteCandidates
          (fun _ _ => Round132.shownFor z.2.2.2 id) (Round164.terminalView dec z)) := by
  unfold Round154.mass
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [Round104.materialize_eval]
  dsimp only
  by_cases h : Round164.TerminalArm dec (run H (genR3 D tape C dec))
  · have hw := Round164.terminal_producer dec _ h
    simp [h, hw]
  · simp only [h, if_false]; split <;> norm_num

#print axioms terminal_mass_window
end AspisRR.RoundSalt20
end
