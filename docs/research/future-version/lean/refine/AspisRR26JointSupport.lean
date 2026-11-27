import AspisRR26VisitAssembly

/-! Derive support of an actual finite-code execution from the SAME joint
law. No support or visit-list conformance callback is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisRR.Repaired AspisRR.Operational
variable {Tape O : Type}
attribute [local instance] Classical.propDecidable

theorem indicator_bounds (p : Prop) : 0 ≤ indicator p ∧ indicator p ≤ 1 := by
  by_cases hp : p <;> simp [indicator, hp]

theorem mean_positive_at {A : Type} [Fintype A] [Nonempty A]
    (f : A → ℚ) (nonneg : ∀ a, 0 ≤ f a) (a : A) (positive : 0 < f a) :
    0 < mean f := by
  unfold mean
  apply div_pos
  · exact Finset.sum_pos' (fun x _ => nonneg x) ⟨a,Finset.mem_univ a,positive⟩
  · exact_mod_cast Fintype.card_pos

/-- A reachable finite query-tree leaf has positive lazy mass. This is purely
support, not a uniformity claim about arbitrary externally chosen records. -/
theorem eval_output_positive (H : Bytes → State) (P : Program Bytes State O)
    (t : Table Bytes State) (agree : TableAgrees H t) :
    0 < lazyMean P t (fun r => indicator (r.2 = (eval H P).2)) := by
  induction P generalizing t with
  | done o => simp only [eval, lazyMean, indicator, ite_true]; exact zero_lt_one
  | ask a next ih =>
      cases ht : t a with
      | some v =>
          have eq := agree a v ht
          subst v
          simpa only [lazyMean, ht, eval] using ih (H a) t agree
      | none =>
          simp only [lazyMean, ht, eval]
          refine mean_positive_at _ (fun v => ?_) (H a) ?_
          ·
            exact (AspisRR.LazyContext.bounds (next v) (put t a v)
              (fun r => indicator (r.2 = (eval H (next (H a))).2))
              (fun r => indicator_bounds _)).1
          · exact ih (H a) _ (agrees_put H t agree a)

/-- Every actual joint record has a positive weight in S, as a consequence of
ConditionalTableLawFixed, even when the code adaptively queries the oracle. -/
theorem joint_eval_supported (H : Bytes → State) (n : Nat)
    (S : AspisRR.Repaired.Simulator Tape)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (law : ConditionalTableLawFixed S n code)
    (t : Fin n) (x : Public) (h : History) (agree : TableAgrees H h.table) :
    ∃ weight, ((eval H (code t x h)).2,weight) ∈ S x h ∧ 0 < weight := by
  let target := (eval H (code t x h)).2
  let score := fun r : JointCall Tape => indicator (r = target)
  have nonempty : Nonempty (Fin n) := ⟨t⟩
  letI : Nonempty (Fin n) := nonempty
  have positive : 0 < mean (fun s : Fin n => lazyMean (code s x h) h.table
      (fun r => score r.2)) := by
    refine mean_positive_at _ (fun s => ?_) t ?_
    ·
      exact (AspisRR.LazyContext.bounds (code s x h) h.table
        (fun r => score r.2) (fun r => indicator_bounds _)).1
    · exact eval_output_positive H (code t x h) h.table agree
  have eq := law.2.2 x h score
  by_contra absent
  have zero : ((S x h).map (fun ow => ow.2 * score ow.1)).sum = 0 := by
    apply List.sum_eq_zero
    intro value member
    obtain ⟨ow,hm,heq⟩ := List.mem_map.mp member
    rw [← heq]
    by_cases same : ow.1 = target
    · have hn : ¬ 0 < ow.2 := by
        intro hp
        apply absent
        refine ⟨ow.2,?_,hp⟩
        change (target,ow.2) ∈ S x h
        rw [show (target,ow.2) = ow from Prod.ext same.symm rfl]
        exact hm
      have hw : 0 ≤ ow.2 := (law.2.1 x h).1 ow hm
      have hw0 : ow.2 = 0 := le_antisymm (le_of_not_gt hn) hw
      rw [hw0, zero_mul]
    · simp only [score, indicator, if_neg same, mul_zero]
  rw [zero] at eq
  linarith

#check @indicator_bounds
#print axioms indicator_bounds
#check @mean_positive_at
#print axioms mean_positive_at
#check @eval_output_positive
#print axioms eval_output_positive
#check @joint_eval_supported
#print axioms joint_eval_supported
end AspisRR.VisitTrace
end
