import GuardSufficiencyOwnEquations
import GuardSufficiencySharedEquations
import GuardSufficiencyEquationResidual

/-! A structured860-row witness. The physical carrier is typed-own2248,
shared167*8 and certificate96. No native decoder, physical equation entry
identity or source refinement is asserted. Attaching the exact entries makes
the old rank860 test unnecessary; the geometry alone supplies its pivots. -/
noncomputable section
namespace PTOP.GuardSufficiencyPhysicalEquations
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.GuardSufficiencyOwnEquations
open PTOP.GuardSufficiencySharedEquations PTOP.GuardSufficiencyEquationResidual Module
variable {f K E : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E]

abbrev Record (f K E : Type*) := (Own f K × Shared E) × (Fin 96 → f)
abbrev Checks (f K E : Type*) := (K × Padding K) × (Rows E × (Fin 96 → f))

/-- Own contributions to prepared/fold equations and the certificate graph
are arbitrary linear maps. They cannot affect the diagonal pivot blocks. -/
def checks (mask : (Fin 3 → Fin 10 → K) →ₗ[f] K)
    (nonterminal : Shared E →ₗ[f] Rows E)
    (ownContribution : Own f K →ₗ[f] Rows E)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f)) :
    Record f K E →ₗ[f] Checks f K E where
  toFun x := (terminalPadding mask x.1.1,
    nonterminal x.1.2+ownContribution x.1.1,
    x.2-graph x.1.2.2.2.2.1)
  map_add' x y := by
    apply Prod.ext
    · exact map_add (terminalPadding mask) _ _
    · apply Prod.ext
      · change nonterminal (x.1.2+y.1.2)+ownContribution (x.1.1+y.1.1) =
          (nonterminal x.1.2+ownContribution x.1.1)+(nonterminal y.1.2+ownContribution y.1.1)
        rw [map_add,map_add]
        abel
      · change x.2+y.2-graph (x.1.2.2.2.2.1+y.1.2.2.2.2.1) =
          (x.2-graph x.1.2.2.2.2.1)+(y.2-graph y.1.2.2.2.2.1)
        rw [map_add]
        abel
  map_smul' a x := by
    apply Prod.ext
    · exact map_smul (terminalPadding mask) a _
    · apply Prod.ext
      · change nonterminal (a • x.1.2)+ownContribution (a • x.1.1) =
          a • (nonterminal x.1.2+ownContribution x.1.1)
        rw [map_smul,map_smul,smul_add]
      · change a • x.2-graph (a • x.1.2.2.2.2.1) =
          a • (x.2-graph x.1.2.2.2.2.1)
        rw [map_smul,smul_sub]

theorem triangular_onto (mask : (Fin 3 → Fin 10 → K) →ₗ[f] K)
    (nonterminal : Shared E →ₗ[f] Rows E)
    (ownContribution : Own f K →ₗ[f] Rows E)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (sharedOnto : Function.Surjective nonterminal) :
    Function.Surjective (checks mask nonterminal ownContribution graph) := by
  rintro ⟨tp,q,c⟩
  obtain ⟨o,ho⟩ := terminalPadding_onto mask tp
  obtain ⟨s,hs⟩ := sharedOnto (q-ownContribution o)
  refine ⟨((o,s),c+graph s.2.2.2.1),?_⟩
  change (terminalPadding mask o,nonterminal s+ownContribution o,
    c+graph s.2.2.2.1-graph s.2.2.2.1)=(tp,q,c)
  rw [ho,hs,sub_add_cancel,add_sub_cancel_right]

theorem record_dimension [FiniteDimensional f K] [FiniteDimensional f E]
    (AddedTowerK : finrank f K=4) (AddedTowerE : finrank f E=8) :
    finrank f (Record f K E)=3680 := by
  simp [Record,Shared,Opening,own_dimension AddedTowerK,finrank_pi_fintype,AddedTowerE]

/-- The entire numeric residual disappears for these exact equations under
circle geometry. Only input/entry attachments, not a rank test, remain. -/
theorem checks_rank860 [FiniteDimensional f K] [FiniteDimensional f E]
    (AddedTowerK : finrank f K=4) (AddedTowerE : finrank f E=8)
    (mask : (Fin 3 → Fin 10 → K) →ₗ[f] K)
    (a0 a1 : E) (queries : Fin 22 → ℕ) (lx ly : Fin 22 → E)
    (finalDot : Vec E 64 →ₗ[E] E) (lineDots : Vec E 64 →ₗ[E] (Fin 22 → E))
    (ownContribution : Own f K →ₗ[f] Rows E)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (AddedCircle : ∀ i, lx i*lx i+ly i*ly i=1)
    (AddedLineX : ∀ i, lx i ≠ 0) (AddedLineY : ∀ i, ly i ≠ 0)
    (AddedLineZ : ∀ i, cheb (lx i) ≠ 0) (AddedTwo : (2:E) ≠ 0) :
    finrank f (checks mask ((equations a0 a1 queries lx ly finalDot lineDots).restrictScalars f)
      ownContribution graph).range = 860 := by
  have hs := equations_onto a0 a1 queries lx ly finalDot lineDots AddedCircle
    AddedLineX AddedLineY AddedLineZ AddedTwo
  rw [LinearMap.range_eq_top.mpr (triangular_onto mask _ ownContribution graph hs),finrank_top]
  simp [Checks,Padding,Rows,Selected,finrank_pi_fintype,AddedTowerK,AddedTowerE]

#print axioms triangular_onto
#print axioms record_dimension
#print axioms checks_rank860
end PTOP.GuardSufficiencyPhysicalEquations
