import AspisRRKSDomainCollision
import AspisFailureBoundModel

/-! Charge arithmetic and the empty-S sanity case for the proposed per-domain
bound. These do not establish that the existing prefix-hit event is covered
by the gated ledger: that requires a new S-origin hit-localization proof. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSDomain
attribute [local instance] Classical.propDecidable
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 RawRecordedOracleExtractionMassBin
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40

/-- Proposed RHS only. Q_S = Q_P*c belongs solely to the total-log collision
term. The verifier, extractor abort and query-scan constants are unchanged. -/
def domainRHS (Q_H Q_S : Nat) : ℚ :=
  BinCombinedMerkleCollision.kappa (Q_H + Q_S + 1111) +
    ((Q_H : ℚ) * capMax + verifierCharge40) + 1/(2:ℚ)^126 + 1/(2:ℚ)^454

/-- Charges of an explicit pair of trace ledgers. The S ledger is enabled
only on C. This definition is NOT the ordinary decoderFirstWeight of their
combined execution; their equivalence is neither assumed nor claimed. -/
def splitCharge (C : Prop) (T U : Table Bytes State)
    (adv sim : List (Bytes × State)) : ℚ := by
  classical
  exact decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T adv +
    if C then decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 U sim else 0

private theorem trace_weight_le_length (T : Table Bytes State)
    (tr : List (Bytes × State)) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T tr ≤
      (tr.length : ℚ) * capMax := by
  exact (decoderFirstWeight_le_count_mul _ charge40 capMax charge40_le_capMax T tr).trans
    (mul_le_mul_of_nonneg_right (by
      exact_mod_cast (DecoderQueryAccounting.starts_le_queries
        AspisRows40.FinalStarts.decFinal T tr)) capMax_nonneg)

/-- Unconditional deterministic split for the explicit ledger. All A reads
cost capMax; S reads cost capMax only on C. No causal final-domain choice. -/
theorem split_charge_le (C : Prop) (T U : Table Bytes State)
    (adv sim : List (Bytes × State)) :
    splitCharge C T U adv sim ≤
      (adv.length : ℚ) * capMax +
        (if C then (sim.length : ℚ) * capMax else 0) := by
  classical
  unfold splitCharge
  apply add_le_add (trace_weight_le_length T adv)
  split_ifs
  · exact trace_weight_le_length U sim
  · exact le_refl _

/-- S-empty proposed RHS is exactly the original bound40P RHS. Hence any
inequality with domainRHS Q 0 implies the original inequality by rewriting. -/
theorem domainRHS_empty (Q : Nat) :
    domainRHS Q 0 = BinCombinedMerkleCollision.kappa (Q+1111) +
      ((Q : ℚ) * capMax + verifierCharge40) + 1/(2:ℚ)^126 + 1/(2:ℚ)^454 := by
  simp only [domainRHS, Nat.add_zero]

/-- Actual model theorem in the all-adversarial case, with the original
failure event and the original sole query-count hypothesis. The mixed A/S
case remains open. -/
theorem failure_bound_empty_S (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisFailureBound.exp D P) emptyTable failureMass +
      QueryScanModelFailure.failureProbability (2^18) ≤ domainRHS Q 0 := by
  rw [domainRHS_empty]
  exact AspisFailureBoundModel.failure_bound40P_model D P Q hq

#check @split_charge_le
#print axioms split_charge_le
#check @domainRHS_empty
#print axioms domainRHS_empty
#check @failure_bound_empty_S
#print axioms failure_bound_empty_S
end AspisRR.KSDomain
end
