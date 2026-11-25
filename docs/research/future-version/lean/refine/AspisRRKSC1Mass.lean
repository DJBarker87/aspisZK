import AspisRRKSC1Split

/-! Lift chronological split accounting to the first-hit mass. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC1
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40 AspisRR.RoundKS7
attribute [local instance] Classical.propDecidable

/-- A recorded tagging must project to the complete actual trace for every oracle. -/
def TraceTags (q : Program Bytes State (List Tagged × Bool)) : Prop :=
  ∀ H : Bytes → State, (eval H q).1 = ((eval H q).2.1).map Prod.snd

/-- Hit mass splits into expected ask count and the exact routed trace weight. -/
theorem hit_mass_split (q : Program Bytes State (List Tagged × Bool)) (tags : TraceTags q) :
    lazyMean q emptyTable (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
      (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      lazyMean q emptyTable (fun v => (askCount v.2.1 : ℚ) * capMax) +
      lazyMean q emptyTable (fun v => routeWeight emptyTable v.2.1) := by
  have key := weighted_first_read_bound_expect AspisRows40.FinalStarts.decFinal
    (classifier40 AspisOneTx.decodePairS) charge40 q emptyTable
    (decFinal_le_charge40 AspisOneTx.decodePairS)
  refine key.trans ?_
  rw [← lazyMean_add]
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  rw [tags H]
  exact split_weight emptyTable (eval H q).2.1

#print axioms hit_mass_split
end AspisRR.RoundKSC1
end
