import AspisRRKSP3Statement

/-! Conditional single-pass assembly on the actual nodeC log. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSP3
open AspisRR.RoundKSW3
open FS FS2 FS2.Duplex R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortCompactDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open AspisCharge40
attribute [local instance] Classical.propDecidable

theorem decodes_rows_join (iv : State)
    (early : DecodesRowsNodeCAt iv 0 33) (late : DecodesRowsNodeCAt iv 33 40) :
    DecodesRowsNodeCAt iv 0 40 := by
  intro D P H Q
  dsimp only
  intro ha budget hc hb n a hlo hhi hf
  by_cases hn : n < 33
  · exact early D P H Q ha budget hc hb n a hlo hn hf
  · exact late D P H Q ha budget hc hb n a (by omega) hhi hf

#print axioms decodes_rows_join
end AspisRR.RoundKSP3
end
