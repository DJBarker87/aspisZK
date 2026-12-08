import R2LAttemptCCovered

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- The pure cache decision. This is isolated before the native bind transport:
computed=false ignores the cache; computed=true requires its actual value. -/
theorem guard_cache_decision (rank full privateRank n : Usize) (computed : Bool)
    (bound : rank.val ≤ n.val) (cache : computed=true → full.val=privateRank.val) :
    ∃ full1 computed1 accepted1,
      (if rank<n then
        if computed then ok (full,computed,decide (rank=full))
        else ok (privateRank,true,decide (rank=privateRank))
      else ok (full,computed,true) : Result (Usize × Bool × Bool))=ok (full1,computed1,accepted1) ∧
      (computed1=true → full1.val=privateRank.val) ∧
      (accepted1=true ↔ rank.val=n.val ∨ rank.val=privateRank.val) := by
  have eqval (a b : Usize) : a=b ↔ a.val=b.val :=
    ⟨fun h => congrArg (fun x : Usize => x.val) h,fun h => UScalar.eq_of_val_eq h⟩
  by_cases deficient : rank<n
  · have less : rank.val<n.val := deficient
    cases computed with
    | false =>
      refine ⟨privateRank,true,decide (rank=privateRank),?_,by intro _;rfl,?_⟩
      · simp only [deficient,ite_true,Bool.false_eq_true,ite_false]
      · simp only [decide_eq_true_eq,eqval]
        omega
    | true =>
      refine ⟨full,true,decide (rank=full),?_,cache,?_⟩
      · simp only [deficient,Bool.true_eq,ite_true]
      · simp only [decide_eq_true_eq,eqval,cache rfl]
        omega
  · have equal : rank.val=n.val := by change ¬rank.val<n.val at deficient;omega
    refine ⟨full,computed,true,?_,cache,?_⟩
    · simp only [deficient,ite_false]
    · simp [equal]

#print axioms guard_cache_decision
end PTOP.R2L.C
end
