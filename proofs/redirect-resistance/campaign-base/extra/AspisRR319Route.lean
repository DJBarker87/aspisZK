import AspisRR318Split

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
attribute [local instance] Classical.propDecidable

/-- Exact chronological addition, with the updated table at the join. -/
theorem route_append (dec : AspisRows40.Starts.BDec) (T : Table Bytes State)
    (xs ys : List Tagged) :
    routeWeightDec dec T (xs ++ ys) = routeWeightDec dec T xs +
      routeWeightDec dec (applyTrace T (xs.map Prod.snd)) ys := by
  induction xs generalizing T with
  | nil => simp [routeWeightDec, applyTrace]
  | cons x xs ih =>
      rcases x with ⟨tag,a,v⟩
      simp only [List.cons_append, routeWeightDec, List.map_cons, applyTrace, ih]
      ring

/-- Adversary and verifier marks update the table but contribute no honest route weight. -/
theorem route_true_zero (dec : AspisRows40.Starts.BDec) (T : Table Bytes State)
    (xs : List (Bytes × State)) :
    routeWeightDec dec T (xs.map (fun q => (true,q))) = 0 := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨a,v⟩
      simp only [List.map_cons, routeWeightDec, Bool.true_eq_false, false_and, ite_false,
        ih, add_zero]

/-- A verifier boundary is inert for route accounting, without a decoder premise. -/
theorem route_boundary (dec : AspisRows40.Starts.BDec) (T : Table Bytes State)
    (xs ys : List Tagged) (v : List (Bytes × State)) :
    routeWeightDec dec T (xs ++ v.map (fun q => (true,q)) ++ ys) =
      routeWeightDec dec T xs +
        routeWeightDec dec (applyTrace T (xs.map Prod.snd ++ v)) ys := by
  rw [route_append, route_append, route_true_zero, add_zero]
  simp only [List.map_append, List.map_map,
    show (Prod.snd ∘ (fun q : Bytes × State => (true,q))) = id from rfl, List.map_id]

#print axioms route_append
#print axioms route_true_zero
#print axioms route_boundary
end AspisRR.Round319
end
