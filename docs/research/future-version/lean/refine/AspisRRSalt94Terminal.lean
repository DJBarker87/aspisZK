import AspisRRSalt68Terminal
import AspisRR64MissingLabelSHA2

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt94
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open AspisRR.RoundSalt9 AspisRR.RoundSalt46
attribute [local instance] Classical.propDecidable

def terminalReplay (node : NodeAddress) (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) :=
  eval (Round56.oracle z) (AspisRR.experiment D (RoundSalt68.terminal node) (.done z.2.1.1))

def preimageAt (node : NodeAddress) (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (p : Parsed) (kind : Nat) (v : Invocation SRun) (id : CommitmentId) (t : Tree) : Prop :=
  z.2.1.2 = true ∧ (terminalReplay node D z).2.2 = true ∧
  ∃ pos event l, pos < 22 ∧ Round56.LeafRead z v event t l ∧
    l.instanceId = id ∧ l.root = committedRoot p kind ∧
    Round64.UnseenPreimage z.2.2.2 (terminalReplay node D z).1 (leaf p kind pos) l

def missingLabel (node : NodeAddress) (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) : Prop :=
  Round56.MissingLabelSHA D z ∨
    Round56.Semantic D z (fun p _ kind v id t => preimageAt node D z p kind v id t)

/-- Both arms agree with the previous event for the old node address. -/
theorem missingLabel_old (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) :
    missingLabel (nodeAddrT 0x12) D z ↔ Round64.MissingLabelSHA2 D z := by
  simp only [missingLabel, Round64.MissingLabelSHA2, preimageAt, Round64.PreimageAt,
    terminalReplay, Round64.terminal, RoundSalt68.terminal_old]

/-- The parameterised terminal replay has the acceptance of its actual experiment. -/
theorem terminal_accept (node : NodeAddress) (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder)
    (accepted : (eval H (VisitTrace.erase (VisitTrace.experiment D (RoundSalt68.terminal node) G))).2.2 = true) :
    let z := VisitTrace.run H (VisitTrace.experiment D (RoundSalt68.terminal node) G)
    z.2.1.2 = true ∧ (terminalReplay node D z).2.2 = true := by
  intro z
  let T := VisitTrace.experiment D (RoundSalt68.terminal node) G
  let J := Round56.oracle z
  have replay : eval J (VisitTrace.erase T) = eval H (VisitTrace.erase T) := by
    rw [← run_projection J T, ← run_projection H T]
    exact congrArg (fun w : Round56.Observation => Round56.view w) (Round37.replay_run T H)
  have out : (eval J (VisitTrace.erase G)).2 = z.2.1.1 := by
    have projection := congrArg (fun w : AspisRR.Run => w.2.1) (run_projection H T)
    have unchanged : (eval J (VisitTrace.erase T)).2.1 = (eval J (VisitTrace.erase G)).2 := by
      simp only [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval]
    rw [← unchanged,replay]
    exact projection.symm
  have ok : (eval J (VisitTrace.erase T)).2.2 = true := by rw [replay]; exact accepted
  have actual : z.2.1.2 = true := by
    exact (congrArg (fun w : AspisRR.Run => w.2.2) (run_projection H T)).trans accepted
  refine ⟨actual,?_⟩
  simpa only [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval,out,
    terminalReplay,J] using ok

#print axioms missingLabel_old
#print axioms terminal_accept
end AspisRR.RoundSalt94
end
