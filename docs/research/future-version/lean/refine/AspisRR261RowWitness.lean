import AspisRR219Start
import AspisRR223First

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.Round261
open FS FS2 R0C.V3 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33 AspisR33.FailureBound
attribute [local instance] Classical.propDecidable
attribute [local irreducible] R0C.V3.hitsChain3 GenericNoHit.hitFrom AspisAcceptance.bad
  AspisRows40.Protocol.protocol transcriptR33 effectiveProof LiteralByteProtocol.protocol
  AspisR33.ChargePrefix.charged OraclePortStoredAdmissionC4.canon

set_option linter.constructorNameAsVariable false in
/-- The classifier hit's decoded start is read by the verifier rows. -/
theorem classifier_hit_row_witness (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State)
    (ha : (eval H (AspisR33.FailureBound.expE D P)).2.2 = true)
    (hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111)
      (eval H (AspisR33.FailureBound.expE D P)))
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (AspisR33.FailureBound.expE D P)).2.1.1 []
      (AspisR33.FailureBound.rounds40 D P H (eval H (AspisR33.FailureBound.expE D P)))) :
    ∃ a, AspisRR.Round219.ForgedStartData D P H a ∧
      ∃ (j : Nat) (u : State), (eval H (AspisR33.rowsR33 (AspisR33.pr D) (eval H (canon P)).2.stored
        (eval H (AspisR33.ChargePrefix.charged D P)).2.1.2 40 0
        ⟨(eval H (AspisR33.ChargePrefix.charged D P)).2.1.1, []⟩)).1[j]? = some (a,u) := by
  obtain ⟨a, data⟩ := AspisRR.Round219.forged_start_charged D P Q hq H ha hc hit
  have saved := data
  obtain ⟨⟨n, hn, first⟩, _⟩ := data
  refine ⟨a, saved, ?_⟩
  exact AspisRR.Round223.firstCell_in_rows D (eval H (canon P)).2.stored H
    (eval H (AspisR33.ChargePrefix.charged D P)).2.1.1
    (eval H (AspisR33.ChargePrefix.charged D P)).2.1.2 n hn a first

#print axioms classifier_hit_row_witness
end AspisRR.Round261
end
