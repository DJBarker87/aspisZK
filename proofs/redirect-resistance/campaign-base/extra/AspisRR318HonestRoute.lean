import AspisRR318Route

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round318
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

open AspisRR.Round316




open AspisRR.Round317 (campOriginsAt campOriginsAt_separated)


open AspisRR.RoundKSC3 AspisRR.RoundKSW4 AspisRR.Round223 AspisRR.Round217
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts AspisCharge40
open AspisV8R19.AdaptiveFirstReadLaw DecodedFirstReadUnionBound
attribute [local instance] Classical.propDecidable


/-- Sampler addresses carry no route weight at any starting table. -/
theorem sampler_route_zero (tape : Nat → State) (H : Bytes → State) (j : Nat)
    (T : Table Bytes State) :
    routeWeightDec NodeDec T
      ((eval H (Round196.sampleN tape j 0)).1.map (fun q => (false,q))) = 0 := by
  rw [honest_route_eq_old]
  apply RoundKS5.weight_zero_of_none
  intro q hq T'
  have hs := Round215.sampler_live tape H j
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hs
  have hn : ¬ Round215.liveB q.1 := by simpa using hs q hq
  exact Round215.hdead_live q.1 hn T'

/-- Split one simulator call: inert tree, bounded chain, dead challenge and leaf suffix. -/
theorem joint_route_inert (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State)
    (x : Public) (full : List (Bytes × State)) (hI : NodeInert full)
    (T : Table Bytes State) (hT : ∀ a v, T a = some v → (a,v) ∈ full)
    (hsub : ∀ q ∈ Round163Core.jointLog σ b 18 K x, q ∈ full) :
    routeWeightDec NodeDec T
      ((Round163Core.jointLog σ b 18 K x).map (fun q => (false,q))) ≤
        (16365/100000:ℚ)/(2:ℚ)^100 := by
  have htree := indexed_route_zero σ b K full hI 18 0 T hT
    (fun q hq => hsub q (by simp [Round163Core.jointLog, hq]))
  rw [honest_route_eq_old] at htree ⊢
  unfold Round163Core.jointLog
  rw [decoderFirstWeight_append, decoderFirstWeight_append, htree]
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
  rw [htail, zero_add, add_zero]
  exact (chain_weight_perCall K x _ _).trans
    (by simpa only [div_mul_eq_div_div] using perCall_le_tight)

#print axioms sampler_route_zero
#print axioms joint_route_inert
end AspisRR.Round318
end
