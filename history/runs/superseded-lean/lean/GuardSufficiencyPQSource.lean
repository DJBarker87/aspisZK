import GuardSufficiencyPQBlock

/-! The minimal selected-PQ block test extended symbolically to arbitrary
coefficient length. No full1024 reduction, native field or source dictionary. -/
noncomputable section
set_option maxHeartbeats 800000
namespace PTOP.GuardSufficiencyPQSource
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord
open PTOP.GuardSufficiencyPQBlock PTOP.GuardSufficiencyFoldSource PTOP.GuardSufficiencyPrefix
open scoped BigOperators
variable {E : Type*} [Field E]

/-- Length-independent fold identification, following the accepted block test. -/
theorem two_fold_equation {n : ℕ} (a0 a1 : E)
    (x : Four (Four (Fin n → E))) : TwoFoldEquation a0 a1 x := by
  unfold TwoFoldEquation foldCoordinatesN
  funext d
  simp [fold,coefficients_wire,foldShear,weighted,channel,
    Fin.sum_univ_succ,smul_eq_mul]
  <;> ring

/-- The same selected-PQ equation on all n blocks, with exactly the retained
geometry premises of the small test. No source/raw binding is assumed solved. -/
theorem selected_PQ_equation {n nq : ℕ} (a0 a1 : E) (q weights : Vec E (4*(4*n)))
    (parts : Fin 7 → E) (cx cy lx ly : Fin nq → E)
    (node : ℕ → E) (queries : Fin nq → ℕ)
    (AddedGeometry : ∀ i s, node (4*(queries i/4)+s.val) =
      (![lx i,-lx i,-ly i,ly i] : Vec E 4) s)
    (AddedLineCircle : ∀ i, lx i*lx i+ly i*ly i=1)
    (AddedCircleX : ∀ i, cx i ≠ 0) (AddedCircleY : ∀ i, cy i ≠ 0)
    (AddedLineX : ∀ i, lx i ≠ 0) (AddedLineY : ∀ i, ly i ≠ 0)
    (AddedLineZ : ∀ i, cheb (lx i) ≠ 0)
    (AddedTwo : (2:E) ≠ 0) (AddedFour : (4:E) ≠ 0) :
    SelectedPQEquation (n:=n) a0 a1 q weights parts cx cy lx ly node queries := by
  have hf (i : Fin nq) : foldedOpenings node queries (fold (n:=4*n) a0 q) i =
      lineFibre (n:=n) (fold (n:=4*n) a0 q) (lx i) (ly i) := by
    funext s
    rw [foldedOpenings,AddedGeometry]
    fin_cases s <;> rfl
  unfold SelectedPQEquation selectedPQ coefficientPQ honestSlots
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext ch i
        dsimp only [Prod.fst,Prod.snd]
        rw [circle_channels (n:=4*n) q _ _ (AddedCircleX i) (AddedCircleY i) AddedFour]
        rfl
      · funext ch i
        dsimp only [Prod.fst,Prod.snd,q1]
        rw [hf,line_fibre_values (n:=n) _ _ _ (AddedLineCircle i),
          psi_inverse _ _ _ _ (AddedLineX i) (AddedLineY i) (AddedLineZ i) AddedTwo AddedFour]
  · rfl


#print axioms two_fold_equation
#print axioms selected_PQ_equation
end PTOP.GuardSufficiencyPQSource
