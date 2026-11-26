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
open AspisRR.Round317 (campOriginsAt campOriginsAt_separated)
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts AspisCharge40
open DecodedFirstReadUnionBound AspisRR.Round216
open AspisRR.Round312 AspisRR.Round314 AspisRR.Round315 AspisRR.Round316
attribute [local instance] Classical.propDecidable

/-- Updating a table never removes the presence of an address. -/
theorem put_present (T : Table Bytes State) (a b : Bytes) (v : State)
    (h : T b ≠ none) : put T a v b ≠ none := by
  by_cases hb : b = a
  · simp [put, hb]
  · simpa only [put, hb, ite_false] using h

theorem applyTrace_present (T : Table Bytes State) (tr : List (Bytes × State))
    (a : Bytes) (h : T a ≠ none) : applyTrace T tr a ≠ none := by
  induction tr generalizing T with
  | nil => exact h
  | cons q tr ih => exact ih _ (put_present T q.1 a q.2 h)

theorem applyTrace_read_present (T : Table Bytes State) (tr : List (Bytes × State))
    (q : Bytes × State) (hq : q ∈ tr) : applyTrace T tr q.1 ≠ none := by
  induction tr generalizing T with
  | nil => cases hq
  | cons x tr ih =>
      rcases List.mem_cons.mp hq with rfl | hr
      · exact applyTrace_present (put T q.1 q.2) tr q.1 (by simp [put])
      · exact ih _ hr

/-- Every already-cached tagged read has zero route weight. -/
theorem route_cached_zero (dec : AspisRows40.Starts.BDec) (xs : List Tagged)
    (T : Table Bytes State) (h : ∀ q ∈ xs, T q.2.1 ≠ none) :
    routeWeightDec dec T xs = 0 := by
  induction xs generalizing T with
  | nil => rfl
  | cons q xs ih =>
      rcases q with ⟨tag,a,v⟩
      have ha := h (tag,a,v) (List.mem_cons_self ..)
      have hn : ¬ (tag = false ∧ (T a = none ∧ dec a T ≠ none)) := fun hc => ha hc.2.1
      have ht := ih (put T a v) (fun q hq =>
        put_present T a q.2.1 v (h q (List.mem_cons_of_mem _ hq)))
      simp only [routeWeightDec, hn, ite_false, ht, zero_add]

/-- Repeated honest reads in a later segment are table hits and pay zero. -/
theorem route_repeated_zero (dec : AspisRows40.Starts.BDec) (xs : List Tagged)
    (T : Table Bytes State) :
    routeWeightDec dec (applyTrace T (xs.map Prod.snd)) xs = 0 := by
  apply route_cached_zero
  intro q hq
  exact applyTrace_read_present T (xs.map Prod.snd) q.2
    (List.mem_map.mpr ⟨q,hq,rfl⟩)

#print axioms put_present
#print axioms applyTrace_present
#print axioms applyTrace_read_present
#print axioms route_cached_zero
#print axioms route_repeated_zero
end AspisRR.Round319
end
