import GuardSufficiencyPaddingDecoder
import GuardSufficiencyFoldEntries
import GuardSufficiencyEquationAttachment

/-! A specified physical equation map with exact H1 selectors and foldV rows.
Its definition is not an identification of EndLink.LinkData.Vd or native
code. The native equation-entry equality remains an explicit added premise. -/
noncomputable section
namespace PTOP.GuardSufficiencySpecifiedEquations
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EndLink
open PTOP.GuardSufficiencyOwnEquations PTOP.GuardSufficiencySharedEquations
open PTOP.GuardSufficiencyPhysicalEquations PTOP.GuardSufficiencyTypedDecoder
open PTOP.GuardSufficiencyPaddingDecoder PTOP.GuardSufficiencyFoldEntries
open PTOP.GuardSufficiencyEquationAttachment PTOP.GuardSufficiencyEquationResidual
variable {f K E : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E]

abbrev VRows (f K E : Type*) := K × (Rows E × (Fin 96 → f))

def forgetPadding : Checks f K E →ₗ[f] VRows f K E where
  toFun x := (x.1.1,x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def assembleH (k : K ≃ₗ[f] (Fin 4 → f)) :
    (VRows f K E × (Fin 376 → f)) →ₗ[f] Checks f K E where
  toFun x := ((x.1.1,paddingDecode k x.2),x.1.2)
  map_add' x y := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact map_add (paddingDecode k) _ _
    · rfl
  map_smul' a x := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact map_smul (paddingDecode k) a _
    · rfl

def ownRows (ownSlots : Own f K →ₗ[f] FoldSlots E 64 22)
    (weights : Vec E 1024) (a0 a1 kappa : E)
    (queries : Fin 22 → ℕ) (cx cy lx ly : Fin 22 → E) : Own f K →ₗ[f] Rows E :=
  (((selected (E:=E)).restrictScalars f).comp
    (((foldV weights a0 a1 kappa queries cx cy lx ly).restrictScalars f).comp ownSlots)).prod 0

def specifiedVd (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (mask : (Fin 3 → Fin 10 → K) →ₗ[f] K)
    (ownSlots : Own f K →ₗ[f] FoldSlots E 64 22)
    (weights : Vec E 1024) (a0 a1 kappa : E)
    (queries : Fin 22 → ℕ) (cx cy lx ly : Fin 22 → E)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f)) : Physical f →ₗ[f] VRows f K E :=
  forgetPadding.comp ((checks mask
    ((equations a0 a1 queries lx ly (finalV (dual a1 (dual a0 weights))) (lineDots lx)).restrictScalars f)
    (ownRows ownSlots weights a0 a1 kappa queries cx cy lx ly) graph).comp
      (typedCoordinates k e).toLinearMap)

section Entries
variable (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (mask : (Fin 3 → Fin 10 → K) →ₗ[f] K)
    (ownSlots : Own f K →ₗ[f] FoldSlots E 64 22)
    (weights : Vec E 1024) (a0 a1 kappa : E)
    (queries : Fin 22 → ℕ) (cx cy lx ly : Fin 22 → E)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))

/-- The selected physical equation rows retain the exact specified fold map. -/
theorem specified_fold_entries (y : Physical f) :
    (specifiedVd k e mask ownSlots weights a0 a1 kappa queries cx cy lx ly graph y).2.1 =
      (selected (foldV weights a0 a1 kappa queries cx cy lx ly
        (ownSlots (typedCoordinates k e y).1.1+sharedSlots (typedCoordinates k e y).1.2)),
          (typedCoordinates k e y).1.2.1) := by
  change equations a0 a1 queries lx ly (finalV (dual a1 (dual a0 weights))) (lineDots lx)
    (typedCoordinates k e y).1.2 +
      (selected (foldV weights a0 a1 kappa queries cx cy lx ly
        (ownSlots (typedCoordinates k e y).1.1)),0) = _
  exact (full_fold_split (LinearMap.id : FoldSlots E 64 22 →ₗ[E] FoldSlots E 64 22) weights a0 a1 kappa
    queries cx cy lx ly (ownSlots (typedCoordinates k e y).1.1) (typedCoordinates k e y).1.2).symm

theorem specified_terminal_entries (y : Physical f) :
    (specifiedVd k e mask ownSlots weights a0 a1 kappa queries cx cy lx ly graph y).1 =
      -mask (maskInputs (typedCoordinates k e y).1.1)-
        (typedCoordinates k e y).1.1.1 3 12 := rfl

theorem specified_certificate_entries (y : Physical f) :
    (specifiedVd k e mask ownSlots weights a0 a1 kappa queries cx cy lx ly graph y).2.2 =
      (typedCoordinates k e y).2-graph (typedCoordinates k e y).1.2.2.2.2.1 := rfl

theorem specified_selected_rows :
    (assembleH k).comp ((specifiedVd k e mask ownSlots weights a0 a1 kappa
      queries cx cy lx ly graph).prod physicalH1) =
    (checks mask
      ((equations a0 a1 queries lx ly (finalV (dual a1 (dual a0 weights))) (lineDots lx)).restrictScalars f)
      (ownRows ownSlots weights a0 a1 kappa queries cx cy lx ly) graph).comp
        (typedCoordinates k e).toLinearMap := by
  apply LinearMap.ext
  intro y
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · exact padding_decode_h1 k e mask y
  · rfl

/-- For this explicit physical equation map, geometry supplies the860 witness.
No coordinate equivalence or selected-equation identity is added as a premise.
The k/e limb dictionaries and arbitrary explicit ownSlots/mask remain inputs. -/
theorem specified_equation_residual [FiniteDimensional f K] [FiniteDimensional f E]
    (AddedCircle : ∀ i, lx i*lx i+ly i*ly i=1)
    (AddedLineX : ∀ i, lx i ≠ 0) (AddedLineY : ∀ i, ly i ≠ 0)
    (AddedLineZ : ∀ i, cheb (lx i) ≠ 0) (AddedTwo : (2:E) ≠ 0) :
    EquationResidual860
      (specifiedVd k e mask ownSlots weights a0 a1 kappa queries cx cy lx ly graph) physicalH1 := by
  have hk : Module.finrank f K=4 := by simpa using k.finrank_eq
  have he : Module.finrank f E=8 := by simpa using e.finrank_eq
  exact structured_equation_residual hk he mask a0 a1 queries lx ly
    (finalV (dual a1 (dual a0 weights))) (lineDots lx)
    (ownRows ownSlots weights a0 a1 kappa queries cx cy lx ly) graph
    (specifiedVd k e mask ownSlots weights a0 a1 kappa queries cx cy lx ly graph) physicalH1
    (typedCoordinates k e) (assembleH k)
    (specified_selected_rows k e mask ownSlots weights a0 a1 kappa queries cx cy lx ly graph)
    AddedCircle AddedLineX AddedLineY AddedLineZ AddedTwo
end Entries

#print axioms specified_fold_entries
#print axioms specified_terminal_entries
#print axioms specified_certificate_entries
#print axioms specified_selected_rows
#print axioms specified_equation_residual
end PTOP.GuardSufficiencySpecifiedEquations
