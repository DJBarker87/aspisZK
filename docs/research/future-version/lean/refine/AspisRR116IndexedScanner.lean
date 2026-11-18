import AspisRR116PrefixScanner

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round116
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

private theorem map_mass {O R : Type} (p : Program Bytes State O)
    (t : Table Bytes State) (f : O → R) (g : R → ℚ) :
    lazyMean (bind p (fun o => .done (f o))) t (fun r => g r.2) =
      lazyMean p t (fun r => g (f r.2)) := by
  induction p generalizing t with
  | done o => rfl
  | ask a next ih =>
    simp only [AspisV8R19.OracleProgramOps.bind,lazyMean]
    cases hit : t a with
    | none => simp only [hit]; exact mean_congr (fun v => ih v _)
    | some v => simp only [hit]; exact ih v _

private theorem put_hit (t : Table Bytes State) (a : Bytes) (v : State)
    (hit : t a = some v) : put t a v = t := by
  funext b
  by_cases eq : b = a <;> simp_all [put]

private theorem append_table (log : List (Bytes × State)) (a : Bytes) (v : State) :
    Round113.prefixTable (log ++ [(a,v)]) = put (Round113.prefixTable log) a v := by
  simp only [Round113.prefixTable,List.foldl_append,List.foldl_cons,List.foldl_nil]

private theorem new_cached (log : List (Bytes × State)) (t : Table Bytes State)
    (cached : ∀ av ∈ log, t av.1 = some av.2) (a : Bytes) (v : State)
    (compatible : t a = none ∨ t a = some v) :
    ∀ av ∈ log ++ [(a,v)], put t a v av.1 = some av.2 := by
  intro av mem
  rcases List.mem_append.mp mem with old | new
  · by_cases eq : av.1 = a
    · have value : av.2 = v := by
        have prior := cached av old
        rw [eq] at prior
        rcases compatible with absent | hit
        · rw [absent] at prior; contradiction
        · exact Option.some.inj (prior.symm.trans hit)
      simp only [put,eq,ite_true,value]
    · simp only [put,if_neg eq,cached av old]
  · have eq := List.mem_singleton.mp new
    subst av
    simp only [put,ite_true]

/-- The deterministic-index kernel bound keeps each actual prefix's mass
and exact inventory cardinality. The induction is the same stopped-query
recursion as Round104.trace_indexed_law; no conditional law is a premise. -/
theorem indexed_scanner_bound {O : Type} (iv : State) (Q : Nat)
    (T : Trace SRun O) (j : Nat)
    (log : List (Bytes × State)) (past : Round96.Past)
    (t : Table Bytes State) (table : t = Round113.prefixTable log)
    (cached : ∀ av ∈ log, t av.1 = some av.2) :
    lazyMean (scanAt iv Q j T log past) t (fun r => if r.2 then (1 : ℚ) else 0) ≤
      lazyMean (weightAt j T log past) t (fun r => r.2) := by
  induction T generalizing j log past t with
  | done o =>
    simp only [scanAt,weightAt,Round105.prefixProgram,AspisV8R19.OracleProgramOps.bind,lazyMean,Bool.false_eq_true,ite_false,le_refl]
  | visit x h call next ih =>
    exact ih j log (past ++ [(x,h,call)]) t table cached
  | ask origin a next ih =>
    cases j with
    | zero =>
      let f : Round105.Prefix := ⟨origin,a,log,past⟩
      cases chosen : Round110.selector f with
      | none =>
        simp only [scanAt,show Round110.selector ⟨origin,a,log,past⟩ = none from chosen,
          weightAt,Round105.prefixProgram,AspisV8R19.OracleProgramOps.bind,lazyMean,weight,chosen,
          Bool.false_eq_true,ite_false,le_refl]
      | some s =>
        have eligible := Round110.selector_spec f s chosen
        have bound := selected_prefix_kernel iv Q f s eligible t cached
          (Round104.materialize (Trace.ask origin a next))
        have scoreEq : lazyMean (Round104.materialize (Trace.ask origin a next)) t
            (fun r => if EarliestEligible f s ∧ Round115.OriginGate origin ∧
              Round102.ChainScannerEvent iv Q log t (Round113.selectedAbsorb f s)
                (Round102.RawScannerInside (prefixOpened f s)) (r.2.1,()) then (1 : ℚ) else 0) =
            lazyMean (Round104.materialize (Trace.ask origin a next)) t
            (fun r => if EarliestEligible f s ∧ Round115.OriginGate origin ∧
              Round102.ChainScannerEvent iv Q log t (Round113.selectedAbsorb f s)
                (Round102.RawScannerInside (prefixOpened f s)) r then (1 : ℚ) else 0) := by
          apply Round102.lazyMean_eval_congr
          intro H
          rw [Round104.materialize_eval]
          rfl
        simp only [scanAt,show Round110.selector ⟨origin,a,log,past⟩ = some s from chosen,
          ]
        let test : Round104.Observation O → Bool := fun z => decide
          (EarliestEligible f s ∧ Round115.OriginGate origin ∧
            Round102.ChainScannerEvent iv Q log (Round113.prefixTable log)
              (Round113.selectedAbsorb f s) (Round102.RawScannerInside (prefixOpened f s)) (z.1,()))
        rw [map_mass (Round104.materialize (Trace.ask origin a next)) t test
          (fun b : Bool => if b then (1 : ℚ) else 0)]
        simp only [test,decide_eq_true_eq]
        rw [← table,scoreEq]
        apply le_trans bound
        simp only [weightAt,Round105.prefixProgram,AspisV8R19.OracleProgramOps.bind,lazyMean,weight,chosen]
        by_cases gate : EarliestEligible f s ∧ Round115.OriginGate origin <;>
          simp only [gate,ite_true,ite_false,one_mul,zero_mul,zero_div,le_refl]
    | succ j =>
      change lazyMean (.ask a (fun v => scanAt iv Q j (next v) (log ++ [(a,v)]) past)) t _ ≤
        lazyMean (.ask a (fun v => weightAt j (next v) (log ++ [(a,v)]) past)) t _
      simp only [lazyMean]
      cases hit : t a with
      | none =>
        simp only [hit]
        apply FS.mean_mono
        intro v
        apply ih v j (log ++ [(a,v)]) past (put t a v)
        · rw [append_table,← table]
        · exact new_cached log t cached a v (Or.inl hit)
      | some v =>
        simp only [hit]
        apply ih v j (log ++ [(a,v)]) past t
        · rw [append_table,← table,put_hit t a v hit]
        · rw [← put_hit t a v hit]
          exact new_cached log t cached a v (Or.inr hit)

/-- Empty-cache specialization, at every chronological query index. -/
theorem empty_indexed_scanner_bound {O : Type} (iv : State) (Q : Nat)
    (T : Trace SRun O) (j : Nat) :
    lazyMean (scanAt iv Q j T [] []) emptyTable (fun r => if r.2 then (1 : ℚ) else 0) ≤
      lazyMean (weightAt j T [] []) emptyTable (fun r => r.2) :=
  indexed_scanner_bound iv Q T j [] [] emptyTable rfl (fun _ h => by cases h)

#print axioms indexed_scanner_bound
#print axioms empty_indexed_scanner_bound
end AspisRR.Round116
end
