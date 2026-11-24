import AspisRR265Witness
import AspisRR265Prefix
import AspisRR223Node

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round265
open FS FS2 R0C.V3 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33 AspisR33.FailureBound
attribute [local instance] Classical.propDecidable
attribute [local irreducible] R0C.V3.hitsChain3 GenericNoHit.hitFrom AspisAcceptance.bad
  AspisRows40.Protocol.protocol transcriptR33 effectiveProof LiteralByteProtocol.protocol
  AspisR33.ChargePrefix.charged OraclePortStoredAdmissionC4.canon

/-- The classifier witness's decoder table is supported by the selected pass. -/
theorem classifier_selected_table (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State)
    (before V : List (Bytes × State)) (inp : Input) (hp : eval H P = (before, inp))
    (hv : (eval H (HitMass.verifier D dV_aspisR33 inp)).1 = V)
    (ha : (eval H (expE D P)).2.2 = true)
    (hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (expE D P)))
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (expE D P)).2.1.1 [] (rounds40 D P H (eval H (expE D P)))) :
    ∃ a, AspisRR.Round219.ForgedStartData D P H a ∧
      (∃ (j : Nat), (eval H (rowsR33 (pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,H a)) ∧
      ∃ T : Table Bytes State, (∀ b z, T b = some z → (b,z) ∈ before ++ V) ∧
        AspisRows40.FinalStarts.decFinal a T ≠ none := by
  obtain ⟨a, data, row⟩ := classifier_raw_row D P Q hq H before inp hp ha hc hit
  obtain ⟨tail, hpref⟩ := charged_selected_prefix D P H before V inp hp hv
  refine ⟨a, data, row, tableBefore emptyTable (eval H (ChargePrefix.charged D P)).1 a, ?_, ?_⟩
  · intro b z hz
    rcases AspisRR.Round223.tableBefore_cells a emptyTable _ b z hz with h | h
    · simp [emptyTable] at h
    · rw [hpref]
      exact List.mem_append_left _ h
  · obtain ⟨_, _, own, pend, g, P', m, c, hd, _⟩ := data
    rw [hd]
    simp

#print axioms classifier_selected_table
end AspisRR.Round265
end
