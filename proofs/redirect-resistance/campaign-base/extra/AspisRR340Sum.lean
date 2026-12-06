import AspisRR340Event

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


private theorem mean_sum {O I : Type} (p : Program Bytes State O)
    (t : Table Bytes State) (indices : Finset I) (score : I → View Bytes State O → ℚ) :
    lazyMean p t (fun r => ∑ j ∈ indices, score j r) =
      ∑ j ∈ indices, lazyMean p t (score j) := by
  induction p generalizing t score with
  | done o => rfl
  | ask a next ih =>
    simp only [lazyMean]
    cases hit : t a with
    | some v => exact ih v t (fun j r => score j ((a,v)::r.1,r.2))
    | none =>
      simp only [ih]
      unfold mean
      rw [Finset.sum_comm]
      rw [Finset.sum_div]


/-- Exact prefix presence mass, without identifying different trace outcome types. -/
theorem prefix_mass {O : Type} (T : Trace SRun O) (j : Nat) :
    lazyMean (Round105.prefixProgram j T [] []) emptyTable (fun r => prefixWeight r.2) =
      lazyMean (Round104.materialize T) emptyTable
        (fun r => if ((Round72.cuts (oracle r.2) T [] [])[j]?).isSome then
          (Nat.choose 264 22 : ℚ) / Nat.choose 262144 22 else 0) := by
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  rw [Round104.materialize_eval,Round117.cuts_agree H _ T (replay_agrees H T)]
  rw [show (eval H (Round105.prefixProgram j T [] [])).2 =
    ((Round72.cuts H T [] [])[j]?).map Round105.prefixOfCut from
      Round105.prefixProgram_eval H T j [] []]
  cases (Round72.cuts H T [] [])[j]? <;> rfl

private theorem indexed_count (xs : List Round72.QueryCut) (n : Nat) (c : ℚ)
    (bound : xs.length ≤ n) :
    (∑ j ∈ Finset.range n, if (xs[j]?).isSome then c else 0) = (xs.length:ℚ)*c := by
  induction n generalizing xs with
  | zero =>
    have eq : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons f xs =>
      rw [Finset.sum_range_succ']
      simp only [List.getElem?_cons_zero,Option.isSome_some,ite_true,List.getElem?_cons_succ]
      rw [ih xs (by simpa using Nat.le_of_succ_le_succ bound)]
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      ring

/-- Node-parametric analogue of chronological_sum. No union over prior owners.
All query origins and cache hits are counted; the expectation is exact. -/
theorem chronological_sum {O : Type} (node : NodeAddress) (iv : State) (Q : Nat)
    (T : Trace SRun O) :
    lazyMean (Round104.materialize T) emptyTable
      (fun r => if ∃ j, E_j node iv Q (oracle r.2) T j then (1:ℚ) else 0) ≤
      lazyMean (Round104.materialize T) emptyTable
        (fun r => ((Round72.cuts (oracle r.2) T [] []).length:ℚ) *
          ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22)) := by
  let indices := Finset.range (Round117.horizon T)
  calc
    _ ≤ lazyMean (Round104.materialize T) emptyTable
        (fun r => ∑ j ∈ indices, if E_j node iv Q (oracle r.2) T j then (1:ℚ) else 0) := by
      apply OracleProgramLawExt.lazyMean_le_of_eval
      intro H
      by_cases event : ∃ j, E_j node iv Q (oracle (eval H (Round104.materialize T)).2) T j
      · have someEvent := event
        obtain ⟨j,hit⟩ := event
        have hitCopy := hit
        obtain ⟨f,s,atCut,_⟩ := hitCopy
        have ji := (List.getElem?_eq_some_iff.mp atCut).1
        have mem : j ∈ indices := Finset.mem_range.mpr
          (lt_of_lt_of_le ji (Round117.length_le_horizon _ T))
        have one := Finset.single_le_sum
          (fun i (_ : i ∈ indices) => show (0:ℚ) ≤
            (if E_j node iv Q (oracle (eval H (Round104.materialize T)).2) T i
              then 1 else 0) by split <;> norm_num) mem
        simpa only [ite_eq_left someEvent,ite_eq_left hit] using one
      · simp only [if_neg event]
        exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
    _ = ∑ j ∈ indices, lazyMean (Round104.materialize T) emptyTable
        (fun r => if E_j node iv Q (oracle r.2) T j then (1:ℚ) else 0) := mean_sum _ _ _ _
    _ ≤ ∑ j ∈ indices, lazyMean (Round105.prefixProgram j T [] []) emptyTable
        (fun r => prefixWeight r.2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [observed_event_mass]
      exact empty_indexed_scanner_bound node iv Q T j
    _ = _ := by
      simp_rw [prefix_mass]
      rw [← mean_sum]
      apply OracleProgramLawExt.lazyMean_eq_of_eval
      intro H
      exact indexed_count _ (Round117.horizon T) _ (Round117.length_le_horizon _ T)

/-- Scalar count corollary; this is a scanner-event bound, not yet a residual inclusion. -/
theorem chronological_bound {O : Type} (node : NodeAddress) (iv : State) (Q N : Nat)
    (T : Trace SRun O) (count : ∀ H, (Round72.cuts H T [] []).length ≤ N) :
    lazyMean (Round104.materialize T) emptyTable
      (fun r => if ∃ j, E_j node iv Q (oracle r.2) T j then (1:ℚ) else 0) ≤
        (N:ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) := by
  refine le_trans (chronological_sum node iv Q T) ?_
  apply Round102.lazyMean_bound
  intro H
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast count (oracle (eval (complete emptyTable H) (Round104.materialize T)).2)

#print axioms prefix_mass
#print axioms chronological_sum
#print axioms chronological_bound
end AspisRR.Round340
end
