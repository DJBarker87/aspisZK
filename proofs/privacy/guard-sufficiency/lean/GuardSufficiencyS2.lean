import GuardSufficiencyInactive
import GuardSufficiencyTailCoordinates
import GuardSufficiencyChartLift
import GuardSufficiencyFamilyVisit

/-! Source-shaped aggregate rank assembly. All three numeric/onto witness
premises of the old aggregate core are discharged here. Exact entry, kernel
and round-identity attachments are retained, not claimed for the native call
or EndLinkPivot.DesignData.PQ. -/
noncomputable section
namespace PTOP.GuardSufficiencyS2
open PTOP.EndLink PTOP.GuardSufficiencyPrefix PTOP.GuardSufficiencyChartLift
open PTOP.GuardSufficiencyInactive PTOP.GuardSufficiencyTailCoordinates
open PTOP.GuardSufficiencyRoundUpper PTOP.GuardSufficiencyFamilyVisit Module
variable {f K E : Type*} [Field f] [Field K] [Field E]

/-- a=0 is dependent; the other coefficients are the three challenge powers. -/
def sourcePrefix (a0 a1 : E)
    (eval0 : Four (B E) →ₗ[E] (Fin 22 → E))
    (eval1 : B E →ₗ[E] (Fin 22 → E)) : Source E →ₗ[E] Output E :=
  prefixMap (fun ch => a0^(ch.val+1)) (fun ch => a1^(ch.val+1)) eval0 eval1

def inactive0 : (Output E × (Fin 21 → E)) →ₗ[E] E where
  toFun x := x.2 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A passing abstract G4e implies balanced aggregate rank213 on the explicitly
constructed two-fold coefficient source, under the listed exact attachments.
There is no added rank196/rank214/onto/inactive-witness premise. This theorem
is NOT EndLinkPivot.S2 until its PQ/source/coordinate equations are supplied. -/
theorem guard4_source_aggregate213 (g : GuardMatrices f K E) (σ : f →+* E)
    (a0 a1 : E)
    (eval0 : Four (B E) →ₗ[E] (Fin 22 → E))
    (eval1 : B E →ₗ[E] (Fin 22 → E))
    (directions0 : Fin 22 → Four (B E)) (directions1 : Fin 22 → B E)
    (T : Source E →ₗ[E] (Fin 21 → E))
    (tailDirections0 : Fin 3 → Fin 234 → Source E)
    (tailDirections1 : Fin 3 → Fin 42 → Source E)
    (initial : Round E →ₗ[E] E) (finalDot : Output E →ₗ[E] E)
    (AddedFamily0Suffix : ∀ ch d, PTOP.GuardSufficiencyTail.suffix (g.tails0 ch d) = 0)
    (AddedEval0Entries : ∀ d, eval0 (directions0 d) = fun j => σ (g.interpolation 0 d j))
    (AddedEval1Entries : ∀ d, eval1 (directions1 d) = fun j => σ (g.interpolation 1 d j))
    (AddedTail0PrefixZero : ∀ ch d, sourcePrefix a0 a1 eval0 eval1 (tailDirections0 ch d) = 0)
    (AddedTail1PrefixZero : ∀ ch d, sourcePrefix a0 a1 eval0 eval1 (tailDirections1 ch d) = 0)
    (AddedTail0Entries : ∀ ch d, T (tailDirections0 ch d) = g.tails0 ch d)
    (AddedTail1Entries : ∀ ch d, T (tailDirections1 ch d) = g.tails1 ch d)
    (AddedRoundIdentities : (roundResidual initial finalDot a0 a1).comp
      ((sourcePrefix a0 a1 eval0 eval1).prod (tailCoordinates.toLinearMap.comp T)) = 0)
    (passed : G4e g) :
    finrank E ((inactive0.comp ((sourcePrefix a0 a1 eval0 eval1).prod T)).ker.map
      ((sourcePrefix a0 a1 eval0 eval1).prod T)) = 213 := by
  obtain ⟨chart0,chart1⟩ := guard4_checks_both_families g AddedFamily0Suffix passed
  have hr : finrank E (sourcePrefix a0 a1 eval0 eval1).range = 196 :=
    prefix_rank196_from_charts σ _ _ eval0 eval1 directions0 directions1 _ _
      AddedEval0Entries AddedEval1Entries chart0 chart1
  have hu := physical_upper214 (sourcePrefix a0 a1 eval0 eval1) T initial finalDot
    a0 a1 AddedRoundIdentities
  apply guard4_aggregate_rank213_from_pivot g (sourcePrefix a0 a1 eval0 eval1) T
    inactive0 (by intro _ _; rfl) (by omega) hu _ _ passed
  · intro ch d
    exact ⟨tailDirections0 ch d,AddedTail0PrefixZero ch d,AddedTail0Entries ch d⟩
  · intro ch d
    exact ⟨tailDirections1 ch d,AddedTail1PrefixZero ch d,AddedTail1Entries ch d⟩

#print axioms guard4_source_aggregate213
end PTOP.GuardSufficiencyS2
