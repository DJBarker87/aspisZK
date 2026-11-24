import AspisRRSalt103LabelLog
import AspisRRSalt107Joint

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt110
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt46 AspisRR.RoundSalt74
attribute [local irreducible] sampleR callCode

/-- A terminal-arm witness in the one-call experiment gives an actual
verifier query and the matching historical label in the same observation. -/
theorem one_call_terminal_log (D : R3Data) (dec : LiteralByteProtocol.Decoder)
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
      Round56.SuppliedLabel input label := by
  obtain ⟨id, event⟩ := RoundSalt95.semantic_preimage_included dec _ arm
  obtain ⟨k,input,label,address,read,logged,unseen,window⟩ :=
    RoundSalt103.terminal_hidden_label_log D _ (RoundSalt107.campaign Pr) dec K id event
  exact ⟨id,k,input,label,address,read,logged,unseen,window⟩

#print axioms one_call_terminal_log
end AspisRR.RoundSalt110
end
