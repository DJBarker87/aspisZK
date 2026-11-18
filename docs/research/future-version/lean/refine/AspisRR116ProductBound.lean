import AspisRR116IndexedEvent
import OracleProgramLawExt

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round116
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Oracle agreement is needed only on the original trace's actual reads.
The event observer introduces no extra oracle queries. -/
theorem scanAt_agrees {O : Type} (H J : Bytes → State) (iv : State) (Q : Nat)
    (T : Trace SRun O) (agree : ∀ av ∈ (run H T).1, J av.1 = av.2)
    (j : Nat) (log : List (Bytes × State)) (past : Round96.Past) :
    (eval J (scanAt iv Q j T log past)).2 = (eval H (scanAt iv Q j T log past)).2 := by
  induction T generalizing j log past with
  | done o => rfl
  | visit x h call next ih => exact ih agree j log (past ++ [(x,h,call)])
  | ask origin a next ih =>
    have head : J a = H a := agree (a,H a) (List.mem_cons_self)
    cases j with
    | succ j =>
      simpa only [scanAt,eval,head] using ih (H a)
        (fun av mem => agree av (List.mem_cons_of_mem _ mem)) j (log ++ [(a,H a)]) past
    | zero =>
      have same := Round37.run_agrees (.ask origin a next) H J agree
      simp only [scanAt]
      cases chosen : Round110.selector ⟨origin,a,log,past⟩ with
      | none => rfl
      | some s => simp only [eval_bind,Round104.materialize_eval,eval,same]

/-- Mass of the exact chronological event on the complete original
observation, not just correctness of a new Boolean observer. -/
theorem observed_event_mass (iv : State) (Q : Nat)
    (T : Trace SRun (Outcome × Bool)) (j : Nat) :
    lazyMean (Round104.materialize T) emptyTable
      (fun r => if E_j iv Q (Round56.oracle r.2) T j then (1 : ℚ) else 0) =
      lazyMean (scanAt iv Q j T [] []) emptyTable (fun r => if r.2 then (1 : ℚ) else 0) := by
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  rw [Round104.materialize_eval]
  have agree : ∀ av ∈ (run H T).1, Round56.oracle (run H T) av.1 = av.2 := by
    intro av mem
    have consistent : ∀ q ∈ (run H T).1, q.2 = H q.1 := by
      rw [congrArg Prod.fst (run_projection H T)]
      exact FS.eval_consistent H _
    exact (OracleProgramReplay.oracleOf_eq H _ consistent av.1
      (List.mem_map.mpr ⟨av,mem,rfl⟩)).trans (consistent av mem).symm
  rw [← scanAt_iff (Round56.oracle (run H T)) iv Q T j,
    scanAt_agrees H (Round56.oracle (run H T)) iv Q T agree j [] []]
  by_cases hit : (eval H (scanAt iv Q j T [] [])).2 = true <;>
    simp only [hit,ite_true,ite_false]

/-- Round104's exact chronological disintegration for this same E_j score. -/
theorem event_disintegration (iv : State) (Q : Nat)
    (T : Trace SRun (Outcome × Bool)) (j : Nat) :
    lazyMean (Round104.materialize T) emptyTable
      (fun r => if E_j iv Q (Round56.oracle r.2) T j then (1 : ℚ) else 0) =
    lazyMean (Round104.stopAt j (Round104.materialize T) emptyTable) emptyTable
      (fun r => match r.2 with
      | .inl z => if E_j iv Q (Round56.oracle z) T j then (1 : ℚ) else 0
      | .inr (u,p) => lazyMean p u
          (fun s => if E_j iv Q (Round56.oracle s.2) T j then (1 : ℚ) else 0)) :=
  Round104.trace_indexed_law j T emptyTable
    (fun z => if E_j iv Q (Round56.oracle z) T j then (1 : ℚ) else 0)

private theorem lazyMean_mul {O : Type} (p : Program Bytes State O)
    (t : Table Bytes State) (score : View Bytes State O → ℚ) (c : ℚ) :
    lazyMean p t (fun r => score r * c) = lazyMean p t score * c := by
  induction p generalizing t score with
  | done o => rfl
  | ask a next ih =>
    simp only [lazyMean]
    cases hit : t a with
    | some v => exact ih v t (fun r => score ((a,v)::r.1,r.2))
    | none =>
      simp only [ih]
      unfold mean
      rw [← Finset.sum_mul]
      ring

/-- Conditional per-index product bound. OpeningBudget is the existing
source envelope; ownerBound is the explicit uniform selected-owner k ≤ K
precondition of the fixed-envelope bound. Neither is an independence law,
an event bound, or an at-most-one/count hypothesis. -/
theorem per_index_product (iv : State) (Q K : Nat)
    (T : Trace SRun (Outcome × Bool)) (j : Nat)
    (openingBudget : ∀ H, ∀ v ∈ (run H T).2.2.2, Round71.OpeningBudget v.call.privateRun)
    (ownerBound : ∀ H f s, (Round72.cuts H T [] [])[j]? = some f →
      Round110.selector (Round105.prefixOfCut f) = some s →
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) :
    lazyMean (Round104.materialize T) emptyTable
      (fun r => if E_j iv Q (Round56.oracle r.2) T j then (1 : ℚ) else 0) ≤
      lazyMean (Round105.prefixProgram j T [] []) emptyTable
        (fun r => if ∃ f, r.2 = some f ∧ Gate f then (1 : ℚ) else 0) * Round44.coverage K := by
  rw [observed_event_mass]
  apply le_trans (empty_indexed_scanner_bound iv Q T j)
  rw [← lazyMean_mul]
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  simp only [weightAt,eval_bind,eval]
  rw [show (eval H (Round105.prefixProgram j T [] [])).2 =
      ((Round72.cuts H T [] [])[j]?).map Round105.prefixOfCut from
        Round105.prefixProgram_eval H T j [] []]
  cases atCut : (Round72.cuts H T [] [])[j]? with
  | none => simp only [Option.map_none,reduceCtorEq,false_and,exists_false,ite_false,zero_mul,le_refl]
  | some f =>
    simp only [Option.map_some,Option.some.injEq]
    have eg : (∃ g, Round105.prefixOfCut f = g ∧ Gate g) ↔ Gate (Round105.prefixOfCut f) := by
      constructor
      · rintro ⟨g,eq,h⟩; exact eq.symm ▸ h
      · intro h; exact ⟨_,rfl,h⟩
    rw [eg]
    cases selected : Round110.selector (Round105.prefixOfCut f) with
    | none =>
      have noGate : ¬ Gate (Round105.prefixOfCut f) := by
        rintro ⟨s,chosen,_⟩; rw [selected] at chosen; contradiction
      simp only [weight,selected,if_neg noGate,zero_mul,le_refl]
    | some s =>
      have gateEq : Gate (Round105.prefixOfCut f) ↔
          EarliestEligible (Round105.prefixOfCut f) s ∧ Round115.OriginGate (Round105.prefixOfCut f).origin := by
        constructor
        · rintro ⟨t,chosen,earliest,origin⟩
          have eq : t = s := Option.some.inj (chosen.symm.trans selected)
          subst t
          exact ⟨earliest,origin⟩
        · rintro ⟨earliest,origin⟩; exact ⟨s,selected,earliest,origin⟩
      simp only [weight,selected,gateEq]
      by_cases gate : EarliestEligible (Round105.prefixOfCut f) s ∧ Round115.OriginGate (Round105.prefixOfCut f).origin
      · simp only [gate,true_and,ite_true,one_mul]
        have cap := Round73.opened_cap H T j f atCut (openingBudget H) (s.owner.2.1,s.kind.val)
        have bound := ownerBound H f s atCut selected
        rw [prefixOpened_cut]
        unfold Round44.coverage
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.choose_le_choose 22 (le_trans cap (Nat.mul_le_mul_left 264 bound))
      · simp only [gate,ite_false,zero_mul,le_refl]

#print axioms scanAt_agrees
#print axioms observed_event_mass
#print axioms event_disintegration
#print axioms per_index_product
end AspisRR.Round116
end
