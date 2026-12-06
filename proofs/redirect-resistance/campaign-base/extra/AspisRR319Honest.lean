import AspisRR319Route

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round319
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.RoundKSC3 AspisRR.Round318
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts AspisCharge40
open DecodedFirstReadUnionBound AspisRR.Round216
open AspisRR.Round312 AspisRR.Round314 AspisRR.Round315 AspisRR.Round316
open AspisRR.RoundKSW4
attribute [local instance] Classical.propDecidable

/-- Unconditional bound for the previous-format honest tree and one chain. -/
def rawCallCharge : ℚ := AspisRR.Round217.perCall + 262143 * capMax

theorem rawCallCharge_nonneg : 0 ≤ rawCallCharge := by
  unfold rawCallCharge
  exact add_nonneg AspisRR.Round217.perCall_nonneg (mul_nonneg (by norm_num) capMax_nonneg)

theorem joint_route_raw (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State)
    (x : Public) (T : Table Bytes State) :
    routeWeightDec NodeDec T
      ((Round163Core.jointLog σ b 18 K x).map (fun q => (false,q))) ≤ rawCallCharge := by
  rw [honest_route_eq_old]
  have ht := AspisRR.Round215.starts_le_liveB T (Round163Core.indexedLog σ b K 18 0)
  have hl := AspisRR.Round215.indexed_live σ b K 18 0
  have hn : decoderFirstReads AspisRows40.FinalStarts.decFinal T
      (Round163Core.indexedLog σ b K 18 0) ≤ 262143 := by
    rw [show 2^18-1 = 262143 by norm_num] at hl
    omega
  have hw := AspisRR.Round217.weight_le_count T (Round163Core.indexedLog σ b K 18 0)
  have htree : decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T
      (Round163Core.indexedLog σ b K 18 0) ≤ (262143:ℚ) * capMax :=
    hw.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) capMax_nonneg)
  unfold Round163Core.jointLog rawCallCharge
  rw [decoderFirstWeight_append, decoderFirstWeight_append]
  have htail : ∀ (T' : Table Bytes State), decoderFirstWeight AspisRows40.FinalStarts.decFinal
      charge40 T'
      [(AspisRR.Fixed.challengeInput (Round77.buildState K x
          (Round163Core.indexedValue σ b K 18 0) Round87.payload 71),
        K (AspisRR.Fixed.challengeInput (Round77.buildState K x
          (Round163Core.indexedValue σ b K 18 0) Round87.payload 71))),
       (Round163Core.indexedAddress σ b 0, K (Round163Core.indexedAddress σ b 0)),
       (Round163Core.indexedAddress σ b 1, K (Round163Core.indexedAddress σ b 1))] = 0 := by
    apply RoundKS5.weight_zero_of_none
    intro q hq T'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Round216.challenge_dead _ T'
    · exact Round215.decFinal_none_leaf _ (Round215.indexedAddress_leafShape σ b 0) T'
    · exact Round215.decFinal_none_leaf _ (Round215.indexedAddress_leafShape σ b 1) T'
  rw [htail, add_zero]
  have hc := AspisRR.Round217.chain_weight_perCall K x
    (Round163Core.indexedValue σ b K 18 0)
    (applyTrace T (Round163Core.indexedLog σ b K 18 0))
  linarith

/-- The published wrapper executes one joint program; it adds no hash reads. -/
theorem call_route_raw (tape : Nat → State) (seed : Fin 1) (x : Public)
    (h : History) (H : Bytes → State) (T : Table Bytes State) :
    routeWeightDec NodeDec T
      ((eval H (Round196.callCodeN tape seed x h)).1.map (fun q => (false,q))) ≤
        rawCallCharge := by
  simp only [Round196.callCodeN, Round163Core.publishedCode, Round163Core.published_eval,
    Round163Core.codeAt, Round163Core.jointCode]
  split_ifs with hx
  · rw [Round163Core.joint_eval]
    exact joint_route_raw _ _ _ _ _
  · simpa only [eval, List.map_nil, routeWeightDec] using rawCallCharge_nonneg

#print axioms rawCallCharge_nonneg
#print axioms joint_route_raw
#print axioms call_route_raw
end AspisRR.Round319
end
