import AspisRRSalt95Terminal
import AspisRRSalt74Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt95
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt9 AspisRR.RoundSalt11
open AspisRR.RoundSalt46
attribute [local instance] Classical.propDecidable

/-- At any nodeC installed-campaign observation, the revised missing-label event
is either its stored arm or an actual verifier hidden-label query. -/
theorem campaign_missing_split {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (missing : RoundSalt94.missingLabel nodeC dec
      (run H (RoundSalt74.genI nodeC D tape C dec))) :
    let z := run H (RoundSalt74.genI nodeC D tape C dec)
    Round56.MissingLabelSHA dec z ∨
      ∃ id, Round133.HiddenLabelQuery (terminalReads dec z)
        (fun _ => Round133.honestFor z id) (fun _ => Round132.shownFor z.2.2.2 id) := by
  rcases missing with stored | terminal
  · exact Or.inl stored
  · exact Or.inr (semantic_preimage_included dec _ terminal)

#print axioms campaign_missing_split
end AspisRR.RoundSalt95
end
