import AspisRRKS71Targets

/-! Commitment row positions in the 40-row model. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS111
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

def commitRow (k : Fin 3) : Nat := OraclePortReachedRootsC6.frameRow k

theorem commitRow_le_query (k : Fin 3) : commitRow k ≤ 31 := by
  fin_cases k <;> decide

theorem commitment_target (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : parseReachedS (input P H).stored (reached40 D P H) = some p)
    (query : queries (take33 (reached40 D P H)) = some q) (k : Fin 3) :
    BinRawByteCollisionTargets.pred (OraclePortReachedRootsC6.selectors k)
      (RawCutWordsFromView.frameFromView D
        (view (AspisRR.RoundKS71R33.run40 separatedNode D P H)) (commitRow k)) =
      some (committedRoot p k.val) := by
  exact AspisRR.RoundKS71.node_targets40 separatedNode D P H ha p q parsed query k

#print axioms commitRow_le_query
#print axioms commitment_target
end AspisRR.RoundKS111
end
