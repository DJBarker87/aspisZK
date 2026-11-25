import AspisRRKSH6Join
import AspisRRKSC3Node

/-! Final model campaign at the item-29 node grammar and protocol IV. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC5
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisPerStep.RowStarts AspisCharge40 AspisRowStarts40
open AspisRR.RoundKS2 AspisRR.RoundKS4 AspisRR.RoundKS14
open AspisRR.RoundKSC2 AspisRR.RoundKSC3 AspisRR.RoundKSW4

abbrev iv0 : State := SelectedTranscriptParams.params.iv

/-- The corrected classifier's single-pass statement, without a decoding premise. -/
theorem single_pass_final : SinglePassDecAt NodeDec iv0 :=
  AspisRR.RoundKS117.single_pass_NodeDec iv0 AspisRR.RoundKSH6.decodes_rows_all_iv0

#print axioms single_pass_final
end AspisRR.RoundKSC5
end
