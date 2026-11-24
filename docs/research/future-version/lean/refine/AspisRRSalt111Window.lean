import AspisRRSalt110Terminal
import AspisRR153Labels

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt111
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt46 AspisRR.RoundSalt74
attribute [local irreducible] sampleR callCode

/-- A terminal witness on the one-call game is a candidate window of an
actual verifier read, with its historical answer and same-instance visibility. -/
theorem one_call_terminal_candidate (D : R3Data) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input)
    (arm : Round56.Semantic dec
      (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
        (RoundSalt107.campaign Pr) dec)) (fun p _ kind v id t =>
      RoundSalt94.preimageAt nodeC dec
        (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
          (RoundSalt107.campaign Pr) dec)) p kind v id t)) :
    let z := run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
      (RoundSalt107.campaign Pr) dec)
    ∃ (id : CommitmentId) (k : Nat) (input : Bytes) (label : State) (address : Bytes),
      (RoundSalt95.terminalReads dec z)[k]? = some (VisitTrace.Origin.verifier,input) ∧
      (address,label) ∈ z.1 ∧ label ∉ Round132.shownFor z.2.2.2 id ∧
      label ∈ Round153.byteCandidates input := by
  obtain ⟨id,k,input,label,address,read,logged,unseen,window⟩ :=
    RoundSalt110.one_call_terminal_log D dec K Pr arm
  exact ⟨id,k,input,label,address,read,logged,unseen,
    (Round153.byteCandidates_iff input label).2 window⟩

#print axioms one_call_terminal_candidate
end AspisRR.RoundSalt111
end
