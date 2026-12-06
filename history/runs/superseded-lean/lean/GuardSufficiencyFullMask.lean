import GuardSufficiencyEquationAttachment

/-! The terminal/H1 pivot does not require a ten-M-only mask. Every one of
the thirteen retained claim weights can contribute, including H1, G and D.
The separate D-extra cell compensates that value. No mask support or weight
invertibility premise is introduced. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace PTOP.GuardSufficiencyFullMask
open PTOP.GuardSufficiencyOwnEquations PTOP.GuardSufficiencySharedEquations
open PTOP.GuardSufficiencyPhysicalEquations
open PTOP.GuardSufficiencyEquationAttachment PTOP.GuardSufficiencyEquationResidual
open PTOP.ProtocolRecords PTOP.FoldCoset Module
variable {f K E : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E]

def claim0 : Own f K →ₗ[f] (Fin 13 → K) where
  toFun x := x.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Seed claim0 is independent of the D-extra choice. -/
theorem seed_claim0 (t : K) (p : Padding K) :
    claim0 (ownSeed (f:=f) t p) = claim0 (ownSeed (f:=f) 0 p) := by
  funext j
  change (if j=10 then p.1 0 else if (0:Fin 6)=3 ∧ j=12 then -t else 0) = _
  simp only [show (0:Fin 6) ≠ 3 by decide,false_and,ite_false]
  rfl

def terminalFull (mask : (Fin 13 → K) →ₗ[f] K) :
    Own f K →ₗ[f] K × Padding K where
  toFun x := (-mask (claim0 x)-x.1 3 12,
    (fun i => x.1 i 10),fun i s => (x.2 i s).2 0)
  map_add' x y := by
    apply Prod.ext
    · simp only [map_add,Pi.add_apply,Prod.fst_add,neg_add_rev]
      abel
    · rfl
  map_smul' a x := by
    apply Prod.ext
    · change -mask (claim0 (a • x))-a • x.1 3 12 =
        a • (-mask (claim0 x)-x.1 3 12)
      rw [map_smul,map_smul]
      exact neg_sub_smul a _ _
    · rfl

theorem terminalFull_seed (mask : (Fin 13 → K) →ₗ[f] K)
    (t : K) (p : Padding K) :
    terminalFull mask (ownSeed (t+mask (claim0 (ownSeed (f:=f) 0 p))) p) = (t,p) := by
  apply Prod.ext
  · change -mask (claim0 (ownSeed (t+mask (claim0 (ownSeed (f:=f) 0 p))) p))-
        (if (12:Fin 13)=10 then p.1 3 else
          if (3:Fin 6)=3 ∧ (12:Fin 13)=12 then -(t+mask (claim0 (ownSeed (f:=f) 0 p))) else 0)=t
    rw [seed_claim0]
    simp
  · apply Prod.ext
    · funext i
      simp [terminalFull,ownSeed]
    · funext i s
      simp [terminalFull,ownSeed]

theorem terminalFull_onto (mask : (Fin 13 → K) →ₗ[f] K) :
    Function.Surjective (terminalFull mask) := by
  rintro ⟨t,p⟩
  exact ⟨ownSeed (t+mask (claim0 (ownSeed (f:=f) 0 p))) p,terminalFull_seed mask t p⟩

def fullChecks (mask : (Fin 13 → K) →ₗ[f] K)
    (nonterminal : Shared E →ₗ[f] Rows E)
    (ownContribution : Own f K →ₗ[f] Rows E)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f)) :
    Record f K E →ₗ[f] Checks f K E where
  toFun x := (terminalFull mask x.1.1,
    nonterminal x.1.2+ownContribution x.1.1,
    x.2-graph x.1.2.2.2.2.1)
  map_add' x y := by
    apply Prod.ext
    · exact map_add (terminalFull mask) _ _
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
    · exact map_smul (terminalFull mask) a _
    · apply Prod.ext
      · change nonterminal (a • x.1.2)+ownContribution (a • x.1.1) =
          a • (nonterminal x.1.2+ownContribution x.1.1)
        rw [map_smul,map_smul,smul_add]
      · change a • x.2-graph (a • x.1.2.2.2.2.1) =
          a • (x.2-graph x.1.2.2.2.2.1)
        rw [map_smul,smul_sub]

theorem fullChecks_onto (mask : (Fin 13 → K) →ₗ[f] K)
    (nonterminal : Shared E →ₗ[f] Rows E)
    (ownContribution : Own f K →ₗ[f] Rows E)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (sharedOnto : Function.Surjective nonterminal) :
    Function.Surjective (fullChecks mask nonterminal ownContribution graph) := by
  rintro ⟨tp,q,c⟩
  obtain ⟨o,ho⟩ := terminalFull_onto mask tp
  obtain ⟨s,hs⟩ := sharedOnto (q-ownContribution o)
  refine ⟨((o,s),c+graph s.2.2.2.1),?_⟩
  change (terminalFull mask o,nonterminal s+ownContribution o,
    c+graph s.2.2.2.1-graph s.2.2.2.1)=(tp,q,c)
  rw [ho,hs,sub_add_cancel,add_sub_cancel_right]

/-- All860 selected equations remain independent for the full retained mask.
The public geometry gives the shared rows and D-extra supplies the terminal.
This is a specified-equation result, with native attachment still open. -/
theorem fullMask_equation_residual [FiniteDimensional f K] [FiniteDimensional f E]
    {R S : Type*} [AddCommGroup R] [Module f R] [AddCommGroup S] [Module f S]
    (AddedTowerK : finrank f K=4) (AddedTowerE : finrank f E=8)
    (mask : (Fin 13 → K) →ₗ[f] K)
    (a0 a1 : E) (queries : Fin 22 → ℕ) (lx ly : Fin 22 → E)
    (finalDot : Vec E 64 →ₗ[E] E) (lineDots : Vec E 64 →ₗ[E] (Fin 22 → E))
    (ownContribution : Own f K →ₗ[f] Rows E)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (Vd : (Fin 3680 → f) →ₗ[f] R) (O : (Fin 3680 → f) →ₗ[f] S)
    (coordinates : (Fin 3680 → f) ≃ₗ[f] Record f K E)
    (select : R × S →ₗ[f] Checks f K E)
    (AddedEquationEntries : select.comp (Vd.prod O) =
      (fullChecks mask ((equations a0 a1 queries lx ly finalDot lineDots).restrictScalars f)
        ownContribution graph).comp coordinates.toLinearMap)
    (AddedCircle : ∀ i, lx i*lx i+ly i*ly i=1)
    (AddedLineX : ∀ i, lx i ≠ 0) (AddedLineY : ∀ i, ly i ≠ 0)
    (AddedLineZ : ∀ i, cheb (lx i) ≠ 0) (AddedTwo : (2:E) ≠ 0) :
    EquationResidual860 Vd O := by
  have hs := equations_onto a0 a1 queries lx ly finalDot lineDots AddedCircle
    AddedLineX AddedLineY AddedLineZ AddedTwo
  have hm := selected_rows_rank_lower (Vd.prod O)
    (fullChecks mask ((equations a0 a1 queries lx ly finalDot lineDots).restrictScalars f)
      ownContribution graph) coordinates select AddedEquationEntries
      (fullChecks_onto mask _ ownContribution graph hs)
  have hd : finrank f (Checks f K E)=860 := by
    simp [Checks,Padding,Rows,Selected,finrank_pi_fintype,AddedTowerK,AddedTowerE]
  rw [hd] at hm
  exact hm

#print axioms seed_claim0
#print axioms terminalFull_seed
#print axioms terminalFull_onto
#print axioms fullChecks_onto
#print axioms fullMask_equation_residual
end PTOP.GuardSufficiencyFullMask
