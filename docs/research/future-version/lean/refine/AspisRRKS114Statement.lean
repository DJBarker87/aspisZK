import AspisRRKS71Targets
import AspisRRKS111Chain

/-! Commitment-to-query first-read order for accepted nodeC runs. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS114
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

def CommitBeforeQuery : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (iv : State) (Q : Nat),
    (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true →
    firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q →
    ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1 →
    ∀ k : Fin 3,
      Before (eval H (HitMass.original D (decision separatedNode) P)).1
        (RawCutWordsFromView.frameFromView D
          (view (AspisRR.RoundKS71R33.run40 separatedNode D P H))
          (OraclePortReachedRootsC6.frameRow k))
        (RawCutWordsFromView.frameFromView D
          (view (AspisRR.RoundKS71R33.run40 separatedNode D P H)) 31)

#print axioms CommitBeforeQuery
end AspisRR.RoundKS114
end
