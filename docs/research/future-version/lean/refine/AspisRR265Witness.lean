import AspisRR265Rows
import AspisRR261RowWitness

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round265
open FS FS2 R0C.V3 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33 AspisR33.FailureBound
attribute [local instance] Classical.propDecidable
attribute [local irreducible] R0C.V3.hitsChain3 GenericNoHit.hitFrom AspisAcceptance.bad
  AspisRows40.Protocol.protocol transcriptR33 effectiveProof LiteralByteProtocol.protocol
  AspisR33.ChargePrefix.charged OraclePortStoredAdmissionC4.canon

/-- A single-pass classifier hit yields a row read on the replayed input. -/
theorem classifier_raw_row (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State)
    (before : List (Bytes × State)) (inp : Input) (hp : eval H P = (before, inp))
    (ha : (eval H (expE D P)).2.2 = true)
    (hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (expE D P)))
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (expE D P)).2.1.1 [] (rounds40 D P H (eval H (expE D P)))) :
    ∃ a, AspisRR.Round219.ForgedStartData D P H a ∧
      ∃ (j : Nat), (eval H (rowsR33 (pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,H a) := by
  obtain ⟨a, data, j, u, row⟩ := AspisRR.Round261.classifier_hit_row_witness D P Q hq H ha hc hit
  have eq : u = H a := FS.eval_consistent H _ (a,u) (List.mem_of_getElem? row)
  rw [replay_rows D P H before inp hp] at row
  exact ⟨a, data, j, by simpa [eq] using row⟩

#print axioms classifier_raw_row
end AspisRR.Round265
end
