import GuardSufficiencyChart
import TypedGuardBridgePivot

/-! Scheduled early-search attachment at the model level. The checked column
entries and early projection must still be identified with guard3 and the
physical source. No native coverage_minor refinement is asserted. -/
noncomputable section
namespace PTOP.GuardSufficiencyEarly
open PTOP.EndLink PTOP.GuardSufficiencyChart
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.SpecAttemptPivot
variable {f F E A Ch : Type*} [Field f] [Field F] [Field E]
  [AddCommGroup A] [Module f A] {n m nq : ℕ}

/-- The semantic projection is exactly the first1084 of1272 coordinates. -/
def semanticProjection : (Fin 1272 → f) →ₗ[f] (Fin 1084 → f) where
  toFun x i := x ⟨i.val,by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pure coordinate extension; no source polynomial or rank property. -/
theorem semanticProjection_onto : Function.Surjective (semanticProjection (f:=f)) := by
  intro y
  refine ⟨fun i => if h : i.val < 1084 then y ⟨i.val,h⟩ else 0,?_⟩
  funext i
  simp only [semanticProjection,LinearMap.coe_mk,AddHom.coe_mk]
  rw [dif_pos i.isLt]

/-- The actual early specification map is onto when its1084 coordinates are
projected from a passing scheduled1272 source chart. Exact column and early
projection equations replace the old unproved right-inverse implication. -/
theorem early_onto_of_scheduled_search
    (pivot : Fin n → Bool) (aSource : A →+ Columns F n)
    (c : SpecAttempt.Public F E Ch n m nq)
    (earlyCoordinates : Chart F n ≃+ (Fin 1084 → f))
    (evaluation : A →ₗ[f] (Fin 1272 → f))
    (directions : Fin 1272 → A) (columns : Fin 1272 → Fin 1272 → f)
    (AddedEarlyEntries : ∀ j, evaluation (directions j) = columns j)
    (AddedEarlyProjection : earlyCoordinates.toAddMonoidHom.comp (sE pivot aSource c) =
      (semanticProjection (f:=f)).toAddMonoidHom.comp evaluation.toAddMonoidHom)
    (passed : scheduledChart columns) : Function.Surjective (sE pivot aSource c) := by
  have he := evaluation_onto evaluation directions columns AddedEarlyEntries passed
  intro y
  obtain ⟨v,hv⟩ := semanticProjection_onto (earlyCoordinates y)
  obtain ⟨a,ha⟩ := he v
  refine ⟨a,earlyCoordinates.injective ?_⟩
  have h := DFunLike.congr_fun AddedEarlyProjection a
  change earlyCoordinates (sE pivot aSource c a) = semanticProjection (evaluation a) at h
  rw [ha,hv] at h
  exact h

#print axioms semanticProjection_onto
#print axioms early_onto_of_scheduled_search
end PTOP.GuardSufficiencyEarly
