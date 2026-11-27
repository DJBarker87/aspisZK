import GuardSufficiencySharedEquations

/-! Exact attachment of the shared equations to the specified foldV.
The dropped repeated-address rows remain part of foldV, and no rank or
source-refinement premise is introduced. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardSufficiencyFoldEntries
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord
open PTOP.GuardSufficiencySharedEquations
variable {E : Type*} [Field E]

def selected : FoldEquations E 22 →ₗ[E] Selected E where
  toFun x := (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sharedSlots : Shared E →ₗ[E] FoldSlots E 64 22 where
  toFun x := (![x.1,0,0,0,0,0,0],x.2.1,x.2.2.1,x.2.2.2.1,0,x.2.2.2.2)
  map_add' x y := by
    apply Prod.ext
    · funext i; fin_cases i <;> simp
    · ext <;> simp
  map_smul' a x := by
    apply Prod.ext
    · funext i; fin_cases i <;> simp
    · ext <;> simp

def lineDots (lx : Fin 22 → E) : Vec E 64 →ₗ[E] (Fin 22 → E) where
  toFun p i := lineEval p (cheb (cheb (lx i)))
  map_add' p q := by funext i; simp [lineEval,add_mul,Finset.sum_add_distrib]
  map_smul' a p := by funext i; simp [lineEval,Finset.mul_sum,mul_assoc]

theorem prepared_inactive (k e : E) : preparedClaim k (![e,0,0,0,0,0,0] : Vec E 7)=e := by
  simp [preparedClaim,Fin.sum_univ_succ]

theorem original_zero (a : E) (cx cy lx : Fin 22 → E) (p : Vec E 64) :
    (openingRhs a cx cy lx 0 p).1=0 := by
  funext i
  simp [openingRhs,phi,Fin.sum_univ_succ]

/-- The48-row shared block is a literal projection of foldV plus inactive.
The final weights and twice-Chebyshev line evaluations are source formulas,
not arbitrary maps or rank hypotheses. -/
theorem shared_fold_entries (weights : Vec E 1024) (a0 a1 kappa : E)
    (queries : Fin 22 → ℕ) (cx cy lx ly : Fin 22 → E) (x : Shared E) :
    (selected (foldV weights a0 a1 kappa queries cx cy lx ly (sharedSlots x)),x.1) =
    equations a0 a1 queries lx ly (finalV (dual a1 (dual a0 weights))) (lineDots lx) x := by
  apply Prod.ext
  · apply Prod.ext
    · change boundaryV x.2.1-(4:E)⁻¹*preparedClaim kappa ![x.1,0,0,0,0,0,0]=
        boundaryV x.2.1-(4:E)⁻¹*x.1
      rw [prepared_inactive]
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · apply Prod.ext
          · change (openingV queries a1 lx ly x.2.2.2.2).1-
              (openingRhs a0 cx cy lx 0 x.2.2.2.1).1 =
                (openingV queries a1 lx ly x.2.2.2.2).1
            rw [original_zero,sub_zero]
          · rfl
  · rfl

/-- Any own-slot contribution adds linearly to the same concrete shared rows.
No identification of the actual own-slot embedding is hidden here. -/
theorem full_fold_split {A : Type*} [AddCommGroup A] [Module E A]
    (ownSlots : A →ₗ[E] FoldSlots E 64 22)
    (weights : Vec E 1024) (a0 a1 kappa : E)
    (queries : Fin 22 → ℕ) (cx cy lx ly : Fin 22 → E)
    (o : A) (x : Shared E) :
    (selected (foldV weights a0 a1 kappa queries cx cy lx ly (ownSlots o+sharedSlots x)),x.1) =
    equations a0 a1 queries lx ly (finalV (dual a1 (dual a0 weights))) (lineDots lx) x +
      (selected (foldV weights a0 a1 kappa queries cx cy lx ly (ownSlots o)),0) := by
  rw [map_add,map_add]
  rw [← shared_fold_entries weights a0 a1 kappa queries cx cy lx ly x]
  apply Prod.ext
  · change _+_=_+_
    exact add_comm _ _
  · simp

#print axioms prepared_inactive
#print axioms original_zero
#print axioms shared_fold_entries
#print axioms full_fold_split
end PTOP.GuardSufficiencyFoldEntries
