import AspisRRKS79Replay

/-! Align the nodeC builder with the actual-cut words of round 78. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS79
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open RawCutWordsFromView

theorem nodeC_words_align (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (hp : parseReachedS (input P H).stored (reached40 D P H) = some p)
    (hq : queries (take33 (reached40 D P H)) = some q) :
    wordsFromRun AspisRR.RoundKS23.node D
      (view (eval H (HitMass.original D (decision separatedNode) P))) =
      AspisRR.RoundKS78.cutWords D P H p := by
  have targets := AspisRR.RoundKS71.node_targets40 separatedNode D P H ha p q hp hq
  have root0 : rootFrom 8 (AspisRR.RoundKS71.frames40 separatedNode D P H 0) = committedRoot p 0 := by
    have h := targets 0
    change BinRawByteCollisionTargets.pred 2 (AspisRR.RoundKS71.frames40 separatedNode D P H 0) = some (committedRoot p 0) at h
    simpa [rootFrom, RawByteCollisionTargets.pred_tail, BinRawByteCollisionTargets.pred_tail,
      RawByteCollisionTargets.trailing, BinRawByteCollisionTargets.trailing] using congrArg (fun x => x.getD default) h
  have root1 : rootFrom 8 (AspisRR.RoundKS71.frames40 separatedNode D P H 1) = committedRoot p 1 := by
    have h := targets 1
    change BinRawByteCollisionTargets.pred 2 (AspisRR.RoundKS71.frames40 separatedNode D P H 1) = some (committedRoot p 1) at h
    simpa [rootFrom, RawByteCollisionTargets.pred_tail, BinRawByteCollisionTargets.pred_tail,
      RawByteCollisionTargets.trailing, BinRawByteCollisionTargets.trailing] using congrArg (fun x => x.getD default) h
  have root2 : rootFrom 9 (AspisRR.RoundKS71.frames40 separatedNode D P H 2) = committedRoot p 2 := by
    have h := targets 2
    change BinRawByteCollisionTargets.pred 3 (AspisRR.RoundKS71.frames40 separatedNode D P H 2) = some (committedRoot p 2) at h
    simpa [rootFrom, RawByteCollisionTargets.pred_middle, BinRawByteCollisionTargets.pred_middle,
      RawByteCollisionTargets.fixed, BinRawByteCollisionTargets.fixed] using congrArg (fun x => x.getD default) h
  unfold wordsFromRun AspisRR.RoundKS78.cutWords AspisRR.RoundKS77.cutWord cutMap
  change _ = _
  simp only [AspisRR.RoundKS71.frames40, AspisRR.RoundKS71R33.run40,
    OraclePortReachedRootsC6.frameRow] at root0 root1 root2
  change rootFrom 8 (frameFromView D (view (eval H (HitMass.original D (decision separatedNode) P))) 0) = committedRoot p 0 at root0
  change rootFrom 8 (frameFromView D (view (eval H (HitMass.original D (decision separatedNode) P))) 2) = committedRoot p 1 at root1
  change rootFrom 9 (frameFromView D (view (eval H (HitMass.original D (decision separatedNode) P))) 30) = committedRoot p 2 at root2
  dsimp only
  rw [root0, root1, root2]
  rfl

#print axioms nodeC_words_align
end AspisRR.RoundKS79
end
