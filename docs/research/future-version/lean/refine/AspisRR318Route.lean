import AspisRR318Separated
import AspisRR317RouteObstruction
import AspisRR217Num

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

/-- A wholly honest trace has exactly its chronological decoded first-read weight. -/
theorem routeWeightDec_honest_eq (dec : AspisRows40.Starts.BDec)
    (T : Table Bytes State) (tr : List (Bytes × State)) :
    routeWeightDec dec T (tr.map (fun q => (false,q))) =
      decoderFirstWeight dec charge40 T tr := by
  induction tr generalizing T with
  | nil => rfl
  | cons q tr ih =>
      rcases q with ⟨a,v⟩
      simp only [List.map_cons, routeWeightDec, decoderFirstWeight, ih, true_and]

/-- The final decoder has the same charge domain as the old decoder. -/
theorem honest_route_eq_old (T : Table Bytes State) (tr : List (Bytes × State)) :
    routeWeightDec NodeDec T (tr.map (fun q => (false,q))) =
      decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T tr := by
  rw [routeWeightDec_honest_eq]
  change decoderFirstWeight (NodeDecOf AspisRR.RoundKS23.node) charge40 T tr = _
  rw [NodeDecOf_eq]
  exact weight_domain _ (decoder_domain _) _ _ _

/-- Zero weight when every read is dead at every table covered by the full log. -/
theorem covered_weight_zero (full : List (Bytes × State)) :
    ∀ tr : List (Bytes × State),
    (∀ q ∈ tr, q ∈ full) →
    (∀ q ∈ tr, ∀ T : Table Bytes State,
      (∀ a v, T a = some v → (a,v) ∈ full) → AspisRows40.FinalStarts.decFinal q.1 T = none) →
    ∀ T : Table Bytes State, (∀ a v, T a = some v → (a,v) ∈ full) →
      decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T tr = 0 := by
  intro tr
  induction tr with
  | nil => intro _ _ T _; rfl
  | cons q tr ih =>
      intro hsub hd T hT
      rcases q with ⟨a,v⟩
      have hnone := hd (a,v) (List.mem_cons_self ..) T hT
      have ht : ∀ b w, put T a v b = some w → (b,w) ∈ full := by
        intro b w hw
        by_cases hb : b = a
        · subst b
          simp only [put, if_true, Option.some.injEq] at hw
          subst w
          exact hsub _ (List.mem_cons_self ..)
        · simp only [put, hb, if_false] at hw
          exact hT b w hw
      have hr := ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
        (fun q hq => hd q (List.mem_cons_of_mem _ hq)) (put T a v) ht
      simp only [decoderFirstWeight, hnone, ne_eq, not_true_eq_false, and_false, if_false, hr, zero_add]

/-- Honest tree reads, including leaves, have zero route weight under NodeInert. -/
theorem indexed_route_zero (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State)
    (full : List (Bytes × State)) (hI : NodeInert full) (n i : Nat)
    (T : Table Bytes State) (hT : ∀ a v, T a = some v → (a,v) ∈ full)
    (hsub : ∀ q ∈ Round163Core.indexedLog σ b K n i, q ∈ full) :
    routeWeightDec NodeDec T
      ((Round163Core.indexedLog σ b K n i).map (fun q => (false,q))) = 0 := by
  rw [honest_route_eq_old]
  apply covered_weight_zero full _ hsub _ T hT
  intro q hq T' ht
  rcases indexedLog_class σ b K n i q hq with hleaf | hnode
  · exact Round215.decFinal_none_leaf _ hleaf T'
  · exact hI q.1 (hnode.mono hsub) T' ht

/-- The final decoder's honest-chain envelope; no freshness or reuse cancellation is asserted. -/
theorem chain_route_perCall (K : Bytes → State) (x : Public) (c1 : State)
    (T : Table Bytes State) :
    routeWeightDec NodeDec T
      ((Round77.buildLog K x c1 Round87.payload 71).map (fun q => (false,q))) ≤ perCall := by
  rw [honest_route_eq_old]
  exact chain_weight_perCall K x c1 T

/-- An exact expression for the chain envelope in units of 2^-100. -/
def honestChainUnits : ℚ :=
  (1795201 * SemanticBudget.atom + 4 * OpeningSamplerBound.openingCap +
    2 * UnifiedQueryDensity.queryCap) * (2:ℚ)^100

theorem perCall_units : perCall = honestChainUnits / (2:ℚ)^100 := by
  rw [perCall_closed]
  unfold honestChainUnits
  field_simp

theorem chain_route_units (K : Bytes → State) (x : Public) (c1 : State)
    (T : Table Bytes State) :
    routeWeightDec NodeDec T
      ((Round77.buildLog K x c1 Round87.payload 71).map (fun q => (false,q))) ≤
        (16365/100000:ℚ)/(2:ℚ)^100 := by
  exact (chain_route_perCall K x c1 T).trans (by simpa only [div_mul_eq_div_div] using perCall_le_tight)

/-- This compares the envelope, not a lower bound on the actual campaign route mass. -/
theorem chain_envelope_exceeds_submission : (152/1000:ℚ)/(2:ℚ)^100 < perCall := by
  exact lt_of_lt_of_le (by norm_num) perCall_ge

#print axioms routeWeightDec_honest_eq
#print axioms honest_route_eq_old
#print axioms covered_weight_zero
#print axioms indexed_route_zero
#print axioms chain_route_perCall
#print axioms perCall_units
#print axioms chain_route_units
#print axioms chain_envelope_exceeds_submission
end AspisRR.Round318
end
