import AspisRRKS92Original

/-! Actual node-parameterized words agree with recovery from the charged base. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS92
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.BinMerkle32Path OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33

theorem words_from_base (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (P : Prover) (H : Bytes → State) :
    AspisRR.RoundKS79.wordsFromRun node D (view (eval H (HitMass.original D d (canon P)))) =
      AspisRR.RoundKS79.wordsFromRun node D (eval H (ChargePrefix.base D P)) := by
  rw [original_words node D d (canon P) H]
  have h := original_words node D ChargePrefix.pureDecision (canon P) H
  rw [← h]
  congr 1
  unfold ChargePrefix.base
  simp only [eval_bind, eval, List.append_nil, view]

#print axioms words_from_base
end AspisRR.RoundKS92
end
