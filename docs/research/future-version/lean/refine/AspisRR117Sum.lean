import AspisRR117Count

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round117
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
local instance : DecidableEq State := Classical.decEq State

private theorem le_univ_sup {A : Type} [Fintype A] (f : A → Nat) (a : A) :
    f a ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ a)

/-- Deterministic finite horizon, from the finite branching of the existing
trace. It is not a bound on adversary work or on first reads. -/
def horizon {O : Type} : Trace SRun O → Nat
  | .done _ => 0
  | .visit _ _ _ next => horizon next
  | .ask _ _ next => (Finset.univ.sup (fun v => horizon (next v))) + 1

attribute [local irreducible] horizon

theorem length_le_horizon {O : Type} (H : Bytes → State) (T : Trace SRun O) :
    (Round72.cuts H T [] []).length ≤ horizon T := by
  have bound : ∀ log calls, (Round72.cuts H T log calls).length ≤ horizon T := by
    induction T with
    | done o => intro log calls; simp only [Round72.cuts,List.length_nil,horizon,le_refl]
    | visit x h c next ih =>
      intro log calls
      simpa only [Round72.cuts,horizon] using ih log (calls ++ [⟨x,h,c,(run H next).1⟩])
    | ask origin a next ih =>
      intro log calls
      have mx : horizon (next (H a)) ≤ Finset.univ.sup (fun v => horizon (next v)) :=
        le_univ_sup (fun v => horizon (next v)) (H a)
      simp only [Round72.cuts,List.length_cons,horizon]
      exact Nat.add_le_add_right ((ih (H a) _ _).trans mx) 1
  exact bound [] []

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

/-- Replay preserves the entire chronological cut ledger, including origins,
strict prefixes and invocation data. -/
theorem cuts_agree {O : Type} (H J : Bytes → State) (T : Trace SRun O)
    (agree : ∀ av ∈ (run H T).1, J av.1 = av.2)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    Round72.cuts J T log calls = Round72.cuts H T log calls := by
  induction T generalizing log calls with
  | done o => rfl
  | ask origin a next ih =>
    have head : J a = H a := agree _ List.mem_cons_self
    simp only [Round72.cuts,head]
    rw [ih (H a) (fun av mem => agree av (List.mem_cons_of_mem _ mem))]
  | visit x h c next ih =>
    have same := Round37.run_agrees next H J agree
    simp only [Round72.cuts,same]
    exact ih agree log _

private theorem replay_agrees (H : Bytes → State) (T : Trace SRun (Outcome × Bool)) :
    ∀ av ∈ (run H T).1, Round56.oracle (run H T) av.1 = av.2 := by
  intro av mem
  have consistent : ∀ q ∈ (run H T).1, q.2 = H q.1 := by
    rw [congrArg Prod.fst (run_projection H T)]
    exact FS.eval_consistent H _
  exact (OracleProgramReplay.oracleOf_eq H _ consistent av.1
    (List.mem_map.mpr ⟨av,mem,rfl⟩)).trans (consistent av mem).symm

/-- Exact mass transport for the SAME stopped gate used in round116. -/
theorem gate_mass (T : Trace SRun (Outcome × Bool)) (j : Nat) :
    lazyMean (Round105.prefixProgram j T [] []) emptyTable
      (fun r => if ∃ f, r.2 = some f ∧ Round116.Gate f then (1 : ℚ) else 0) =
    lazyMean (Round104.materialize T) emptyTable
      (fun r => if ∃ f, (Round72.cuts (Round56.oracle r.2) T [] [])[j]? = some f ∧
        Round116.Gate (Round105.prefixOfCut f) then (1 : ℚ) else 0) := by
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  rw [Round104.materialize_eval,cuts_agree H _ T (replay_agrees H T)]
  rw [show (eval H (Round105.prefixProgram j T [] [])).2 =
      ((Round72.cuts H T [] [])[j]?).map Round105.prefixOfCut from
        Round105.prefixProgram_eval H T j [] []]
  cases hc : (Round72.cuts H T [] [])[j]? <;> simp

private theorem indexed_count (xs : List Round72.QueryCut) (n : Nat)
    (bound : xs.length ≤ n) :
    (∑ j ∈ Finset.range n, if ∃ f, xs[j]? = some f ∧
      Round116.Gate (Round105.prefixOfCut f) then (1 : ℚ) else 0) = gateCount xs := by
  induction n generalizing xs with
  | zero =>
    have eq : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    simp [gateCount]
  | succ n ih =>
    cases xs with
    | nil => simp [gateCount]
    | cons f xs =>
      rw [Finset.sum_range_succ']
      simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq]
      have ex : (∃ g, f = g ∧ Round116.Gate (Round105.prefixOfCut g)) ↔
          Round116.Gate (Round105.prefixOfCut f) := by simp
      rw [ex,ih xs (by simpa using Nat.le_of_succ_le_succ bound)]
      by_cases gate : Round116.Gate (Round105.prefixOfCut f) <;>
        simp [gateCount,List.filter,gate,Nat.cast_add,Nat.cast_one,add_comm]

/-- The actual finite union is bounded by the exact expected number of
stopped selecting cuts times the fixed-envelope kernel. There is no count
hypothesis in this theorem. The unresolved operational verifier contribution
is therefore visible, rather than hidden in a premise claiming ≤ 1. -/
theorem chronological_sum (iv : State) (Q K : Nat)
    (T : Trace SRun (Outcome × Bool))
    (openingBudget : ∀ H, ∀ v ∈ (run H T).2.2.2, Round71.OpeningBudget v.call.privateRun)
    (ownerBound : ∀ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection), (Round72.cuts H T [] [])[j]? = some f →
      Round110.selector (Round105.prefixOfCut f) = some s →
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) :
    lazyMean (Round104.materialize T) emptyTable
      (fun r => if ∃ j, Round116.E_j iv Q (Round56.oracle r.2) T j then (1 : ℚ) else 0) ≤
    lazyMean (Round104.materialize T) emptyTable
      (fun r => (gateCount (Round72.cuts (Round56.oracle r.2) T [] []) : ℚ)) *
        Round44.coverage K := by
  let indices := Finset.range (horizon T)
  calc
    _ ≤ lazyMean (Round104.materialize T) emptyTable
        (fun r => ∑ j ∈ indices,
          if Round116.E_j iv Q (Round56.oracle r.2) T j then (1 : ℚ) else 0) := by
      apply OracleProgramLawExt.lazyMean_le_of_eval
      intro H
      by_cases event : ∃ j, Round116.E_j iv Q
          (Round56.oracle (eval H (Round104.materialize T)).2) T j
      · have someEvent := event
        obtain ⟨j,hit⟩ := event
        have atCut := hit
        obtain ⟨f,s,atCut,rest⟩ := atCut
        have ji := (List.getElem?_eq_some_iff.mp atCut).1
        have mem : j ∈ indices := Finset.mem_range.mpr
          (lt_of_lt_of_le ji (length_le_horizon _ T))
        have one := Finset.single_le_sum
          (fun i (_ : i ∈ indices) => show (0 : ℚ) ≤
            (if Round116.E_j iv Q (Round56.oracle (eval H (Round104.materialize T)).2) T i
            then 1 else 0) by split <;> norm_num) mem
        simpa only [ite_eq_left someEvent,ite_eq_left hit] using one
      · simp only [if_neg event]
        exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
    _ = ∑ j ∈ indices, lazyMean (Round104.materialize T) emptyTable
        (fun r => if Round116.E_j iv Q (Round56.oracle r.2) T j then (1 : ℚ) else 0) :=
      mean_sum _ _ _ _
    _ ≤ ∑ j ∈ indices,
        lazyMean (Round105.prefixProgram j T [] []) emptyTable
          (fun r => if ∃ f, r.2 = some f ∧ Round116.Gate f then (1 : ℚ) else 0) *
            Round44.coverage K := Finset.sum_le_sum (fun j _ =>
      Round116.per_index_product iv Q K T j openingBudget (ownerBound · j))
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      simp_rw [gate_mass]
      rw [← mean_sum]
      apply OracleProgramLawExt.lazyMean_eq_of_eval
      intro H
      exact indexed_count _ (horizon T) (length_le_horizon _ T)

set_option pp.proofs false in
#print chronological_sum
#print axioms length_le_horizon
#print axioms cuts_agree
#print axioms gate_mass
#print axioms chronological_sum
end AspisRR.Round117
end
