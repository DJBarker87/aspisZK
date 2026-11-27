import AspisR33ChargePrefix

/-! R33 causal weighted starts. Model only: deployed packed `verify_hooked`,
two-fold schedule; `verify_with_certificate` and one-fold variant excluded.
Every actual prover query is retained and bounded by the unchanged hq. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.ChargedWeight40
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40

theorem charged_weight40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable
      (eval H (ChargePrefix.charged D P)).1 ≤
      (Q : ℚ) * capMax + verifierCharge40 := by
  rw [ChargePrefix.charged_eval, ChargePrefix.base_trace, decoderFirstWeight_append]
  have hp := decoderFirstWeight_le_count_mul AspisRows40.FinalStarts.decFinal charge40 capMax
    charge40_le_capMax emptyTable (eval H (canon P)).1
  have hc := DecoderQueryAccounting.starts_le_queries AspisRows40.FinalStarts.decFinal
    emptyTable (eval H (canon P)).1
  have hlen : (eval H (canon P)).1.length ≤ Q := by rw [canon_eval]; exact hq H
  have hcount : (decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable
      (eval H (canon P)).1 : ℚ) ≤ Q := by exact_mod_cast hc.trans hlen
  exact add_le_add (hp.trans (mul_le_mul_of_nonneg_right hcount capMax_nonneg))
    (RowStarts40.verifier_weight40 D _ _ H _ _ _)

#print axioms charged_weight40
end AspisR33.ChargedWeight40
end
