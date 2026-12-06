import AspisRR340Selector

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round340
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round320 AspisRR.Round325
attribute [local instance] Classical.propDecidable


/-- Observe one actual suffix only after selection from the strict prefix. -/
def scanAt {O : Type} (node : NodeAddress) (iv : State) (Q : Nat) :
    Nat → Trace SRun O → List (Bytes × State) → Round96.Past → Program Bytes State Bool
  | _, .done _, _, _ => .done false
  | 0, T@(.ask origin a _), log, past =>
      let f : Round105.Prefix := ⟨origin,a,log,past⟩
      match selector node f with
      | none => .done false
      | some s => bind (Round104.materialize T) (fun z => .done (decide
          (Round116.CachedScanner.ChainScannerEvent iv Q log (Round113.prefixTable log)
            s.absorb (Round102.RawScannerInside (inventory f s)) (z.1,()))))
  | j+1, .ask _ a next, log, past =>
      .ask a (fun v => scanAt node iv Q j (next v) (log ++ [(a,v)]) past)
  | j, .visit x h call next, log, past =>
      scanAt node iv Q j next log (past ++ [(x,h,call)])

def prefixWeight (f : Option Round105.Prefix) : ℚ := if f.isSome then
  (Nat.choose 264 22 : ℚ) / Nat.choose 262144 22 else 0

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


/-- No hypothesis bounding the number of owners: a single prefix-chosen inventory is used. -/
theorem indexed_scanner_bound {O : Type} (node : NodeAddress) (iv : State) (Q : Nat)
    (T : Trace SRun O) (j : Nat)
    (log : List (Bytes × State)) (past : Round96.Past)
    (t : Table Bytes State) (table : t = Round113.prefixTable log)
    (cached : ∀ av ∈ log, t av.1 = some av.2) :
    lazyMean (scanAt node iv Q j T log past) t (fun r => if r.2 then (1:ℚ) else 0) ≤
      lazyMean (Round105.prefixProgram j T log past) t (fun r => prefixWeight r.2) := by
  induction T generalizing j log past t with
  | done o =>
    simp only [scanAt,Round105.prefixProgram,lazyMean,prefixWeight,Option.isSome_none,
      Bool.false_eq_true,ite_false,le_refl]
  | visit x h call next ih =>
    exact ih j log (past ++ [(x,h,call)]) t table cached
  | ask origin a next ih =>
    cases j with
    | zero =>
      let f : Round105.Prefix := ⟨origin,a,log,past⟩
      cases chosen : selector node f with
      | none =>
        simp only [scanAt,show selector node ⟨origin,a,log,past⟩ = none from chosen,
          Round105.prefixProgram,lazyMean,prefixWeight,Option.isSome_some,
          Bool.false_eq_true,ite_false,ite_true]
        positivity
      | some s =>
        have bound := selected_prefix_kernel node iv Q f s (selector_spec node f s chosen)
          t cached (Round104.materialize (Trace.ask origin a next))
        simp only [scanAt,show selector node ⟨origin,a,log,past⟩ = some s from chosen]
        let test : Round104.Observation O → Bool := fun z => decide
          (Round116.CachedScanner.ChainScannerEvent iv Q log (Round113.prefixTable log)
            s.absorb (Round102.RawScannerInside (inventory f s)) (z.1,()))
        rw [map_mass (Round104.materialize (Trace.ask origin a next)) t test
          (fun b : Bool => if b then (1:ℚ) else 0)]
        simp only [test,decide_eq_true_eq]
        rw [← table]
        have scoreEq : lazyMean (Round104.materialize (Trace.ask origin a next)) t
            (fun r => if Round116.CachedScanner.ChainScannerEvent iv Q log t s.absorb
              (Round102.RawScannerInside (inventory f s)) (r.2.1,()) then (1:ℚ) else 0) =
            lazyMean (Round104.materialize (Trace.ask origin a next)) t
            (fun r => if Round116.CachedScanner.ChainScannerEvent iv Q log t s.absorb
              (Round102.RawScannerInside (inventory f s)) r then (1:ℚ) else 0) := by
          apply Round102.lazyMean_eval_congr
          intro H
          rw [Round104.materialize_eval]
          rfl
        rw [scoreEq]
        exact bound
    | succ j =>
      change lazyMean (.ask a (fun v => scanAt node iv Q j (next v) (log ++ [(a,v)]) past)) t _ ≤
        lazyMean (.ask a (fun v => Round105.prefixProgram j (next v) (log ++ [(a,v)]) past)) t _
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

theorem empty_indexed_scanner_bound {O : Type} (node : NodeAddress) (iv : State) (Q : Nat)
    (T : Trace SRun O) (j : Nat) :
    lazyMean (scanAt node iv Q j T [] []) emptyTable (fun r => if r.2 then (1:ℚ) else 0) ≤
      lazyMean (Round105.prefixProgram j T [] []) emptyTable (fun r => prefixWeight r.2) :=
  indexed_scanner_bound node iv Q T j [] [] emptyTable rfl (fun _ h => by cases h)

#print axioms indexed_scanner_bound
#print axioms empty_indexed_scanner_bound
end AspisRR.Round340
end
