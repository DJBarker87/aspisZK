import GuardSufficiencyFullSlots
import GuardSufficiencyFullMask
import GuardSufficiencySpecifiedEquations
import GuardSufficiencyTerminalSection

/-! Literal specified equations on the decoded physical section. Every retained
mask weight and the actual Full/slotsMap own contribution are used. Native
field limbs, source producer, and source-rank/coverage attachments stay open. -/
noncomputable section
set_option synthInstance.maxSize 4096
open scoped BigOperators
namespace PTOP.GuardSufficiencyLiteralEquations
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.GuardSufficiencyOwnEquations
open PTOP.GuardSufficiencySharedEquations PTOP.GuardSufficiencyFullSlots
open PTOP.GuardSufficiencyPhysicalEquations PTOP.GuardSufficiencyTypedDecoder
open PTOP.GuardSufficiencyPaddingDecoder PTOP.GuardSufficiencyFoldEntries
open PTOP.GuardSufficiencySpecifiedEquations PTOP.GuardSufficiencyFullMask
open PTOP.GuardSufficiencyEquationResidual PTOP.GuardSufficiencyTerminalSection
variable {f K E : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]

def keptLinear : (Fin 13 → K) →ₗ[f] (Fin 29 → K) where
  toFun := kept
  map_add' := kept_add
  map_smul' a v := by
    funext l
    by_cases h : 16 ≤ l.val <;> simp [kept,h]

/-- All29 source weights are used, with zero trace cells rather than a
restriction to ten-M weights. In particular H1/G/D weights are not dropped. -/
def retainedMask (w : Fin 29 → List K → K) (alpha : Fin 10 → K) :
    (Fin 13 → K) →ₗ[f] K where
  toFun v := ∑ l, w l (List.ofFn alpha) * keptLinear (f:=f) v l
  map_add' v u := by
    simp [map_add,mul_add,Finset.sum_add_distrib]
  map_smul' a v := by
    change (∑ l, w l (List.ofFn alpha) * keptLinear (f:=f) (a • v) l) =
      a • (∑ l, w l (List.ofFn alpha) * keptLinear (f:=f) v l)
    rw [map_smul]
    simp only [Pi.smul_apply,Algebra.smul_def,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring

def fullSection : Record f K E →ₗ[f] Full K E 10 64 22 :=
  ((ownFull.comp (LinearMap.fst f _ _))+
    (sharedFull.comp (LinearMap.snd f _ _))).comp (LinearMap.fst f _ _)

theorem section_head_zero (x : Record f K E) :
    ((fullSection x).1.1,(fullSection x).1.2.1) = (0,0) := by
  ext <;> simp [fullSection,ownFull,sharedFull]

/-- The terminal row is the actual earlyV terminal on this section. -/
theorem section_terminal (w : Fin 29 → List K → K) (alpha : Fin 10 → K)
    (x : Record f K E) :
    (earlyV alpha w (fullSection x).1).2 =
      (terminalFull (retainedMask (f:=f) w alpha) x.1.1).1 := by
  have hr : (fullSection x).1.1 = 0 := congrArg Prod.fst (section_head_zero x)
  have hp : (fullSection x).1.2.1 = 0 := congrArg Prod.snd (section_head_zero x)
  change lastEval 10 alpha (fullSection x).1.1 (fullSection x).1.2.1 -
    maskClaims w (List.ofFn alpha) (fullSection x).1.2.2 -
      (fullSection x).1.2.2.2 28 = _
  rw [hr,hp,last_eval_zero alpha w]
  simp [fullSection,ownFull,sharedFull,maskClaims,retainedMask,keptLinear,
    terminalFull,claim0,kept]

theorem section_slots (gamma : E) (x : Record f K E) :
    slotsMap (algebraMap K E) gamma (fullSection x) =
      ownSlots gamma x.1.1+sharedSlots x.1.2 :=
  full_slots gamma x.1.1 x.1.2

def literalVd (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (w : Fin 29 → List K → K) (alpha : Fin 10 → K) (gamma : E)
    (weights : Vec E 1024) (a0 a1 kappa : E)
    (queries : Fin 22 → ℕ) (cx cy lx ly : Fin 22 → E)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f)) :
    PTOP.EndLink.Physical f →ₗ[f] VRows f K E :=
  forgetPadding.comp ((fullChecks (retainedMask w alpha)
    ((equations a0 a1 queries lx ly (finalV (dual a1 (dual a0 weights)))
      (lineDots lx)).restrictScalars f)
    (ownRows (ownSlots gamma) weights a0 a1 kappa queries cx cy lx ly) graph).comp
      (typedCoordinates k e).toLinearMap)

section Entries
variable (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (w : Fin 29 → List K → K) (alpha : Fin 10 → K) (gamma : E)
    (weights : Vec E 1024) (a0 a1 kappa : E)
    (queries : Fin 22 → ℕ) (cx cy lx ly : Fin 22 → E)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))

theorem literal_terminal (y : PTOP.EndLink.Physical f) :
    (literalVd k e w alpha gamma weights a0 a1 kappa queries cx cy lx ly graph y).1 =
      (earlyV alpha w (fullSection (typedCoordinates k e y)).1).2 :=
  (section_terminal w alpha (typedCoordinates k e y)).symm

theorem literal_fold (y : PTOP.EndLink.Physical f) :
    (literalVd k e w alpha gamma weights a0 a1 kappa queries cx cy lx ly graph y).2.1 =
      (selected (foldV weights a0 a1 kappa queries cx cy lx ly
        (slotsMap (algebraMap K E) gamma (fullSection (typedCoordinates k e y)))),
          (typedCoordinates k e y).1.2.1) := by
  rw [section_slots]
  change equations a0 a1 queries lx ly (finalV (dual a1 (dual a0 weights))) (lineDots lx)
      (typedCoordinates k e y).1.2 +
    (selected (foldV weights a0 a1 kappa queries cx cy lx ly
      (ownSlots gamma (typedCoordinates k e y).1.1)),0) = _
  exact (full_fold_split (LinearMap.id : FoldSlots E 64 22 →ₗ[E] FoldSlots E 64 22)
    weights a0 a1 kappa queries cx cy lx ly
    (ownSlots gamma (typedCoordinates k e y).1.1) (typedCoordinates k e y).1.2).symm

theorem literal_selected_rows :
    (assembleH k).comp ((literalVd k e w alpha gamma weights a0 a1 kappa queries cx cy lx ly graph).prod
      PTOP.EndLink.physicalH1) =
    (fullChecks (retainedMask w alpha)
      ((equations a0 a1 queries lx ly (finalV (dual a1 (dual a0 weights)))
        (lineDots lx)).restrictScalars f)
      (ownRows (ownSlots gamma) weights a0 a1 kappa queries cx cy lx ly) graph).comp
        (typedCoordinates k e).toLinearMap := by
  apply LinearMap.ext
  intro y
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · exact padding_decode_h1 k e 0 y
  · rfl

/-- No arbitrary own-slot or mask map, or selected-row identity, is assumed.
Native field/producer attachments and source compensation are still absent. -/
theorem literal_equation_residual [FiniteDimensional f K] [FiniteDimensional f E]
    (AddedCircle : ∀ i, lx i*lx i+ly i*ly i=1)
    (AddedLineX : ∀ i, lx i ≠ 0) (AddedLineY : ∀ i, ly i ≠ 0)
    (AddedLineZ : ∀ i, cheb (lx i) ≠ 0) (AddedTwo : (2:E) ≠ 0) :
    EquationResidual860
      (literalVd k e w alpha gamma weights a0 a1 kappa queries cx cy lx ly graph)
      PTOP.EndLink.physicalH1 := by
  have hk : Module.finrank f K=4 := by simpa using k.finrank_eq
  have he : Module.finrank f E=8 := by simpa using e.finrank_eq
  exact fullMask_equation_residual hk he (retainedMask w alpha) a0 a1 queries lx ly
    (finalV (dual a1 (dual a0 weights))) (lineDots lx)
    (ownRows (ownSlots gamma) weights a0 a1 kappa queries cx cy lx ly) graph
    (literalVd k e w alpha gamma weights a0 a1 kappa queries cx cy lx ly graph)
    PTOP.EndLink.physicalH1 (typedCoordinates k e) (assembleH k)
    (literal_selected_rows k e w alpha gamma weights a0 a1 kappa queries cx cy lx ly graph)
    AddedCircle AddedLineX AddedLineY AddedLineZ AddedTwo
end Entries

#print axioms section_terminal
#print axioms section_slots
#print axioms literal_terminal
#print axioms literal_fold
#print axioms literal_selected_rows
#print axioms literal_equation_residual
end PTOP.GuardSufficiencyLiteralEquations
