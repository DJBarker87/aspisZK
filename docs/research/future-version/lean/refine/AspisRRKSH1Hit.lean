import AspisRRKS16Hit
import AspisNumeric

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSH1
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisPerStep.RowStarts AspisRowStarts40 AspisCharge40
open AspisRR.RoundKS2 AspisRR.RoundKS3 AspisRR.RoundKS4 AspisRR.RoundKS5 AspisRR.RoundKS7
attribute [local instance] Classical.propDecidable

/-- Interim hash-work form: the nodeC classifier-hit mass, not campaign success. -/
theorem nodeC_hit_work (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D
      (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode) A H k [] [] ≤ Q) :
    lazyMean (camp D (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode) A k [] []) emptyTable
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (Q : ℚ) / 2^100 + (k : ℚ) * verifierCharge40 := by
  have h := AspisRR.RoundKS16.nodeC_hit_mass D A k Q hadv
  have hc := AspisNumeric.capMax_le_tight
  have hb : capMax ≤ (1 : ℚ) / 2^100 := by
    norm_num at hc ⊢
    linarith
  have hq := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg Q : (0 : ℚ) ≤ Q)
  nlinarith

#print axioms nodeC_hit_work
end AspisRR.RoundKSH1
end
