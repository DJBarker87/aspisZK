import AspisRRKSW2Statement
import AspisR33CleanRun

/-! Pointwise decoding and single-pass interfaces for the actual nodeC run. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSW3
open FS FS2 FS2.Duplex R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14 AspisCharge40

def DecodesRowsNodeCAt (iv : State) (lo hi : Nat) : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (Q : Nat),
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    run.2.2 = true → firstReads emptyTable run.1 ≤ Q →
    ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable run.1 →
    ¬ BinCombinedMerkleCollision.Coll iv Q run →
    ∀ n a, lo ≤ n → n < hi →
      firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n) = some a →
      ∃ own pend g,
        AspisRows40.FinalStarts.decFinal a (tableBefore emptyTable run.1 a) = some (own, pend, g) ∧
        bfollow g (traceFrom run.1 a) own pend (tableBefore emptyTable run.1 a) =
          some (transcriptR33 (pr D) i.stored H i.statement (enrich w i).proof n,
            effectiveMessage D i.stored H i.statement (enrich w i).proof n,
            (eval H (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n).toProgram).2)

def SinglePassNodeCAt (iv : State) : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (Q : Nat),
    firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q →
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    AspisRR.RoundKS83.failureObservable (input (canon P) H).statement w run.2.2 ≤
      indicator (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable run.1) +
      indicator (BinCombinedMerkleCollision.Coll iv Q run) +
      indicator (hitsChain3 AspisRows40.FinalStarts.decFinal (classifier40 AspisOneTx.decodePairS) emptyTable run.1) +
      1/(2:ℚ)^126

#print axioms DecodesRowsNodeCAt
#print axioms SinglePassNodeCAt
end AspisRR.RoundKSW3
end
