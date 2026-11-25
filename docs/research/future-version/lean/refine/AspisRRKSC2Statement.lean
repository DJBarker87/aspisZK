import AspisRRKS88Events
import AspisRRKS16Hit
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC2
open FS FS2 FS2.Duplex R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortCompactDraft
open AspisCharge40 AspisRowStarts40
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

def SinglePassNodeC : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat),
    firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q →
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    AspisRR.RoundKS83.failureObservable (input (canon P) H).statement w run.2.2 ≤
      indicator (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable run.1) +
      indicator (BinCombinedMerkleCollision.Coll iv Q run) +
      indicator (hitsChain3 AspisRows40.FinalStarts.decFinal (classifier40 AspisOneTx.decodePairS) emptyTable run.1) +
      1/(2:ℚ)^126

#print axioms SinglePassNodeC
end AspisRR.RoundKSC2
end
