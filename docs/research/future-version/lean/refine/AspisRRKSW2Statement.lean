import AspisRRKSW1Alignment
import AspisRRKS105Frame
import AspisRRKS88Events

/-! The enriched row-start frames and their answers in the actual nodeC log. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSW2
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

def EnrichedFramesActual : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat),
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    run.2.2 = true → firstReads emptyTable run.1 ≤ Q →
    ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable run.1 →
    ¬ BinCombinedMerkleCollision.Coll iv Q run →
    ∀ row, row < 40 → ∃ frame,
      firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof row) = some frame ∧
      firstCell (chainR33 (pr D) i.stored H i.statement i.proof row) = some frame ∧
      (frame, H frame) ∈ run.1

end AspisRR.RoundKSW2
end
