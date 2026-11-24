import AspisRRKS62Nodes

/-! The two recovery grammars differ on a recorded nodeC address. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS94
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisR1.BinMerkle32Path

theorem nodeC_recorded_table_mismatch (l r d : State) :
    let log := [(AspisRR.RoundKS9.nodeC 0xFF l r, d)]
    BinMerkleRecordedLog.nodes log = [] ∧
      ∃ cs, BinMerkleTable.lookup (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log) d = some cs := by
  dsimp only
  constructor
  · simp [BinMerkleRecordedLog.nodes, AspisRR.RoundKS60.old_parser_rejects_nodeC]
  · apply AspisRR.RoundKS62.nodeC_present (c := AspisR1.OracleDecisionMultiTree.children l r)
    simp [AspisRR.RoundKS23.node, AspisR1.OracleDecisionMultiTree.children]

#print axioms nodeC_recorded_table_mismatch
end AspisRR.RoundKS94
end
