import AspisRRSalt115Terminal
import AspisRR154Mass

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt116
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46
attribute [local instance] Classical.propDecidable

/-- An actual terminal verifier input contains an unshown owning label. -/
def TerminalQuery (dec : LiteralByteProtocol.Decoder) (z : Round56.Observation) : Prop :=
  ∃ id, Round133.HiddenLabelQuery (RoundSalt95.terminalReads dec z)
    (fun _ => Round133.honestFor z id)
    (fun _ => Round132.shownFor z.2.2.2 id)

/-- Union bound on the original lazy END experiment, retaining the unrouted
stored event as a separate charge. -/
theorem missing_mass_split (T : Trace SRun (Outcome × Bool))
    (dec : LiteralByteProtocol.Decoder) :
    Round154.mass T (RoundSalt94.missingLabel nodeC dec) ≤
      Round154.mass T (TerminalQuery dec) + Round154.mass T (RoundSalt115.Unrouted dec) := by
  unfold Round154.mass
  rw [← lazyMean_add]
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [Round104.materialize_eval]
  have incl := RoundSalt115.missing_split dec (run H T)
  by_cases a : RoundSalt94.missingLabel nodeC dec (run H T) <;>
    by_cases b : TerminalQuery dec (run H T) <;>
    by_cases c : RoundSalt115.Unrouted dec (run H T) <;>
    simp_all [TerminalQuery] <;> norm_num

#print axioms missing_mass_split
end AspisRR.RoundSalt116
end
