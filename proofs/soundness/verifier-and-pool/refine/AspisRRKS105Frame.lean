import AspisRRKS105Rows

/-! Every actual R33 row has a recorded first frame. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS105
open AspisRR.RoundKS14 AspisRR.RoundKS71R33
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4
open AspisOneTx AspisR33

theorem actual_frame_exists40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (j : Nat) (hj : j < 40) :
    ∃ a, firstCell (chainR33 (pr D) (input P H).stored H
      (input P H).statement (input P H).proof j) = some a ∧ Read (run40 node D P H).1 a := by
  have hne := AspisRec40.CleanRun.chains_read D j
    (transcriptR33 (pr D) (input P H).stored H (input P H).statement (input P H).proof j)
    (effectiveMessage D (input P H).stored H (input P H).statement (input P H).proof j)
    (by simpa only [AspisRows40.Protocol.protocol_r] using hj)
  change firstCell (chainR33 (pr D) (input P H).stored H
    (input P H).statement (input P H).proof j) ≠ none at hne
  cases hf : firstCell (chainR33 (pr D) (input P H).stored H
      (input P H).statement (input P H).proof j) with
  | none => exact False.elim (hne hf)
  | some a => exact ⟨a, rfl, actual_first_frame_read40 node D P H j hj a hf⟩

#print axioms actual_frame_exists40
end AspisRR.RoundKS105
end
