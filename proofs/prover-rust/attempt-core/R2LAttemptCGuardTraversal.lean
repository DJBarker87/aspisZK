import R2LAttemptCGuardPrivateAction

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- The ordered rows remaining in the finite native traversal, including
rows skipped only because the source basis has already saturated. -/
def guardTraversalSpan (n limit : Usize) (vectors : Usize → Fin n.val → M31Exact) :
    Nat → Usize → Submodule M31Exact (Fin n.val → M31Exact)
  | 0,_ => ⊥
  | fuel+1,row => if row < limit then
      Submodule.span M31Exact {vectors row} ⊔
        guardTraversalSpan n limit vectors fuel (Usize.wrapping_add row 1#usize)
    else ⊥

/-- Generic finite-loop transport. The action premise is instantiated below
by the emitted balancing/insertion calls; saturation is discharged by the
proved echelon dimension bound, rather than assumed harmless. -/
theorem guard_stopped_span (n limit : Usize)
    (vectors : Usize → Fin n.val → M31Exact)
    (action : prover.GuardBasis → Usize → Result prover.GuardBasis)
    (step : ∀ basis row, row < limit → GuardBasisCanonical basis →
      GuardBasisEchelon n basis → GuardBasisCounted basis →
      ∃ basis1, action basis row=ok basis1 ∧ GuardBasisCanonical basis1 ∧
        GuardBasisEchelon n basis1 ∧ GuardBasisCounted basis1 ∧
        guardBasisSpan n basis1=guardBasisSpan n basis ⊔ Submodule.span M31Exact {vectors row})
    (fuel : Nat) (basis : prover.GuardBasis) (row : Usize)
    (cb : GuardBasisCanonical basis) (eb : GuardBasisEchelon n basis)
    (counted : GuardBasisCounted basis) :
    ∃ basis1, stoppedModel limit (fun b : prover.GuardBasis => decide (b.rank<n))
      action fuel basis row=ok basis1 ∧ GuardBasisCanonical basis1 ∧
      GuardBasisEchelon n basis1 ∧ GuardBasisCounted basis1 ∧
      guardBasisSpan n basis1=guardBasisSpan n basis ⊔ guardTraversalSpan n limit vectors fuel row := by
  induction fuel generalizing basis row with
  | zero => exact ⟨basis,rfl,cb,eb,counted,by simp only [guardTraversalSpan,sup_bot_eq]⟩
  | succ fuel ih =>
    by_cases inside : row < limit
    · by_cases growing : basis.rank < n
      · rw [stoppedModel,if_pos ⟨inside,by simp only [growing,decide_true]⟩]
        obtain ⟨basis1,h,cb1,eb1,count1,span1⟩ := step basis row inside cb eb counted
        rw [h,bind_ok]
        obtain ⟨basis2,h2,cb2,eb2,count2,span2⟩ :=
          ih basis1 (Usize.wrapping_add row 1#usize) cb1 eb1 count1
        refine ⟨basis2,h2,cb2,eb2,count2,?_⟩
        simpa only [guardTraversalSpan,inside,ite_true,span1,sup_assoc] using span2
      · have full : n.val ≤ basis.rank.val := by change ¬basis.rank.val < n.val at growing;omega
        have saturated := guard_basis_saturated_span n basis eb counted full
        refine ⟨basis,?_,cb,eb,counted,?_⟩
        · simp only [stoppedModel,growing,decide_false,Bool.false_eq_true,and_false,ite_false]
        · simp only [saturated,top_sup_eq]
    · refine ⟨basis,?_,cb,eb,counted,?_⟩
      · simp only [stoppedModel,inside,false_and,ite_false]
      · simp only [guardTraversalSpan,inside,ite_false,sup_bot_eq]

/-- All 1023 native private rows are accounted for, even if source execution
stops early after reaching the live dimension. Canonical raw words remain
explicit until the issued weight constructor supplies them. -/
theorem guard_private_loop_span (platform : I1.PlatformWord64)
    (raw : GuardRaw) (n row : Usize) (basis : prover.GuardBasis)
    (limit : n.val ≤ 112)
    (canonical : ∀ r,r < 1024 → ∀ j,j < 112 → CanonM31 (raw[r]!)[j]!)
    (cb : GuardBasisCanonical basis) (eb : GuardBasisEchelon n basis)
    (counted : GuardBasisCounted basis) :
    ∃ basis1, prover.guard_private_rank_loop raw n basis row=ok basis1 ∧
      GuardBasisCanonical basis1 ∧ GuardBasisEchelon n basis1 ∧ GuardBasisCounted basis1 ∧
      guardBasisSpan n basis1=guardBasisSpan n basis ⊔
        guardTraversalSpan n 1023#usize (guardPrivateVector raw n) (1023-row.val) row := by
  rw [guard_private_loop_spec]
  refine guard_stopped_span n 1023#usize (guardPrivateVector raw n)
    (privateRankAction raw n) ?_ (1023-row.val) basis row cb eb counted
  intro b r hr cb1 eb1 count1
  have bound : r.val < 1024 := by change r.val < 1023 at hr;omega
  exact guard_private_action_span platform raw n r b bound limit canonical cb1 eb1 count1

#print axioms guard_stopped_span
#print axioms guard_private_loop_span
end PTOP.R2L.C
end
