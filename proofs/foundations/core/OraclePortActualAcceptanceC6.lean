import OraclePortReachedRootsC6

/-! Actual-run selected acceptance. All containing-log and frame identities
are derived. The result is on canonical restored rows carrying the compiler's
exact recorded-log words; it does not yet identify those rows with the legacy
arbitrary-constructor proof carrier in the global headline. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisR1.OraclePortActualAcceptanceC6
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.AdaptiveFirstReadLaw
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open OraclePortReachedRunC6 OraclePortReachedRootsC6
attribute [local irreducible] BinRawByteCutStability.recoverAt

theorem tail_root (frame : Bytes) (root : State)
    (read : BinRawByteCollisionTargets.pred 2 frame = some root) :
    RawCutWordsFromView.rootFrom 8 frame = root := by
  have same : RawByteCollisionTargets.trailing frame = some root := by
    simpa only [BinRawByteCollisionTargets.pred_tail,BinRawByteCollisionTargets.trailing,
      RawByteCollisionTargets.trailing] using read
  simp only [RawCutWordsFromView.rootFrom,RawByteCollisionTargets.pred_tail,same,Option.getD_some]

theorem middle_root (frame : Bytes) (root : State)
    (read : BinRawByteCollisionTargets.pred 3 frame = some root) :
    RawCutWordsFromView.rootFrom 9 frame = root := by
  have same : RawByteCollisionTargets.fixed 38 frame = some root := by
    simpa only [BinRawByteCollisionTargets.pred_middle,BinRawByteCollisionTargets.fixed,
      RawByteCollisionTargets.fixed] using read
  simp only [RawCutWordsFromView.rootFrom,RawByteCollisionTargets.pred_middle,same,Option.getD_some]



#print axioms tail_root
#print axioms middle_root
end AspisR1.OraclePortActualAcceptanceC6
end
