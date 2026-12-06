import AspisRRKSW2Statement
import AspisRRKS95Decoder
import AspisR33CleanRun

/-! Pointwise decoding and single-pass interfaces for the actual nodeC run. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSW4
open FS FS2 FS2.Duplex R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14 AspisCharge40

def decR1 (node : BinMerkle32Path.Children → Bytes) :=
  RawAdaptiveLiteralDecoder.decode RawFullPublicSelection.select (AspisRR.RoundKS95.choose node)

def NodeDecOf (node : BinMerkle32Path.Children → Bytes) : AspisRows40.Starts.BDec := fun a T =>
  match decR1 node a T with
  | some r => some r
  | none => match AspisRows40.Starts.finalRow a with
            | some n => AspisRR.RoundKS95.fin node n a T
            | none => none

def NodeDec := NodeDecOf AspisRR.RoundKS23.node

def DecodesRowsDecAt (dec : AspisRows40.Starts.BDec) (iv : State) (lo hi : Nat) : Prop :=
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
        dec a (tableBefore emptyTable run.1 a) = some (own, pend, g) ∧
        bfollow g (traceFrom run.1 a) own pend (tableBefore emptyTable run.1 a) =
          some (transcriptR33 (pr D) i.stored H i.statement (enrich w i).proof n,
            effectiveMessage D i.stored H i.statement (enrich w i).proof n,
            (eval H (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n).toProgram).2)

def SinglePassDecAt (dec : AspisRows40.Starts.BDec) (iv : State) : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (Q : Nat),
    firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q →
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    AspisRR.RoundKS83.failureObservable (input (canon P) H).statement w run.2.2 ≤
      indicator (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable run.1) +
      indicator (BinCombinedMerkleCollision.Coll iv Q run) +
      indicator (hitsChain3 dec (classifier40 AspisOneTx.decodePairS) emptyTable run.1) +
      1/(2:ℚ)^126

theorem NodeDecOf_old : NodeDecOf BinMerkle32Path.nodeInput =
    AspisRows40.FinalStarts.decFinal := by
  have hc : AspisRR.RoundKS95.choose BinMerkle32Path.nodeInput =
      LiteralTableWordChoiceBin.choose := by
    funext a T P m
    exact AspisRR.RoundKS95.choose_old a T P m
  have hf : AspisRR.RoundKS95.fin BinMerkle32Path.nodeInput =
      AspisRows40.FinalByte.fin := funext AspisRR.RoundKS95.fin_old
  funext a T
  simp only [NodeDecOf, decR1, hc, hf, AspisRows40.FinalStarts.decFinal,
    AspisRows40.Starts.decAspis, RecordedBinaryExperimentBin.dec]
  rfl

#print axioms NodeDecOf_old
#print axioms DecodesRowsDecAt
#print axioms SinglePassDecAt
end AspisRR.RoundKSW4
end
