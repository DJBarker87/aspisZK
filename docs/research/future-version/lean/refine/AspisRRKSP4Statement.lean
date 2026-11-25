import AspisRRKSP4Follow

/-! Structural R1-branch contract on the two query-adjacent row frames. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSP4
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14 AspisRR.RoundKSW4

def QueryR1Branch (dec : AspisRows40.Starts.BDec) : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State),
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    ∀ n a, 31 ≤ n → n < 33 →
      firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n) = some a →
      dec a (tableBefore emptyTable run.1 a) =
        decR1 AspisRR.RoundKS23.node a (tableBefore emptyTable run.1 a)

theorem decodes_rows_query_protocol_iv (dec : AspisRows40.Starts.BDec)
    (branch : QueryR1Branch dec) :
    DecodesRowsDecAt dec SelectedTranscriptParams.params.iv 31 33 := by
  intro D P H Q
  dsimp only
  intro ha budget bad coll n a lo hi first
  obtain ⟨own,pend,g,hd,hf⟩ := decodes_query_protocol_iv D P H Q ha budget bad coll n a lo hi first
  refine ⟨own,pend,g,?_,hf⟩
  rw [branch D P H n a lo hi first]
  exact hd

#print axioms QueryR1Branch
#print axioms decodes_rows_query_protocol_iv
end AspisRR.RoundKSP4
end
