import GuardSufficiencyBalancedSource
import GuardSufficiencyPrimeLinear

/-! The exact selected aggregate and own-zero equations of g112, with
constructed maps on the canonical source over the prime base field.
Native field/interpolation/family/round bindings are NOT asserted. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
namespace PTOP.GuardSufficiencyConcreteAggregate
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.GuardSufficiencySourceSlots
open PTOP.GuardSufficiencyGDSource PTOP.GuardSufficiencyGDBalance
open PTOP.GuardSufficiencyGDOwnZero PTOP.GuardSufficiencyPhysicalDetection
open PTOP.GuardSufficiencySectionDecoder PTOP.GuardSufficiencySourceCompensation
open PTOP.GuardSufficiencyBalancedSource PTOP.GuardSufficiencyCoefficientSource
open PTOP.GuardSufficiencyPrefix PTOP.GuardSufficiencySelectedAggregate
open PTOP.GuardSufficiencyPrimeLinear PTOP.GuardSufficiencySourceNativePQ
variable {f K E Ch : Type} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]

def gdLinear (base : Subfield K) [Module f base]
    (order : _root_.Equiv (Fin 1024) (Fin 10 → Bool))
    (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E) :
    (Fin 1024 → E) →ₗ[f] PTOP.ConcreteSources.A base 10 where
  toFun := gdA base order pair gamma
  map_add' x y := by
    apply Prod.ext (by simp [gdA])
    apply Prod.ext
    · funext row; exact (splitALinear pair gamma).map_add _ _
    · funext row; exact (splitBLinear pair gamma).map_add _ _
  map_smul' a x := by
    apply Prod.ext (by simp [gdA])
    apply Prod.ext
    · funext row; exact ((splitALinear pair gamma).restrictScalars f).map_smul a _
    · funext row; exact ((splitBLinear pair gamma).restrictScalars f).map_smul a _

def aggregateSources (pivot : Fin 10 → Bool) (base : Subfield K) [Module f base]
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (pair : E ≃ₗ[K] (Fin 2 → K)) :
    Balanced c.alpha0 c.alpha1 (Eval0 pivot c) (Eval1 c) (Tail pivot c) →ₗ[f]
      PTOP.ConcreteSources.A base 10 :=
  (gdLinear base c.order pair c.gamma).comp
    ((packing.restrictScalars f).comp
      ((Balanced c.alpha0 c.alpha1 (Eval0 pivot c) (Eval1 c) (Tail pivot c)).subtype.restrictScalars f))

variable {p : ℕ} [Fact p.Prime]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) K E]

/-- Actual g112 AddedSelectedAggregateEntries, discharged for concrete S,
select, aggregateSources, eval0/eval1 and T. Only geometry, embedding and the
G4c determinant remain as named hypotheses; there is no source/PQ equation. -/
theorem selected_aggregate_entries (pivot : Fin 10 → Bool)
    (base : Subfield K) [Module (ZMod p) base]
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (pair : E ≃ₗ[K] (Fin 2 → K))
    (AddedGeometry : geo pivot c) (AddedEmbedding : c.embedding=algebraMap K E)
    (AddedDet : PTOP.GuardSufficiencyCompensation.determinant
      (pair (c.gamma^27)) (pair (c.gamma^28)) ≠ 0) :
    (((PTOP.GuardSufficiencyPQLinear.select
        (fun i => c.embedding (c.cx i)) (fun i => c.embedding (c.cy i)) c.lx c.ly).restrictScalars (ZMod p)).comp
      (sourceAggregate c.gamma (sourceLinear pivot (PTOP.ConcreteSources.aSource base 10) c))).comp
      (aggregateSources (f:=ZMod p) pivot base c pair) =
    (balancedMap c.alpha0 c.alpha1 (Eval0 pivot c) (Eval1 c) (Tail pivot c)).restrictScalars (ZMod p) := by
  apply LinearMap.ext
  intro x
  change PTOP.GuardSufficiencyPQLinear.select _ _ _ _
    (slotsMap (algebraMap K E) c.gamma
      (sL pivot (PTOP.ConcreteSources.aSource base 10) c
        (gdA base c.order pair c.gamma (packing x.val)))) = _
  rw [← AddedEmbedding,PTOP.GuardSufficiencyPQLinear.select_apply,
    source_selected pivot (PTOP.ConcreteSources.aSource base 10) c AddedGeometry,
    gd_source_coefficients pivot base c pair AddedEmbedding AddedDet,
    balanced_packing_fixed pivot c x]
  exact DFunLike.congr_fun
    (whole_equation c.alpha0 c.alpha1 (weights pivot c) (sourceRaw pivot c)
      (fun i => c.embedding (c.cx i)) c.lx) x.val

/-- Actual g112 AddedOwnAggregateZero, for those same constructed maps. -/
theorem own_aggregate_zero (baseRead : K →ₗ[ZMod p] ZMod p) (pivot : Fin 10 → Bool)
    (base : Subfield K) [Module (ZMod p) base]
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (pair : E ≃ₗ[K] (Fin 2 → K)) :
    (sourceOwn baseRead (sourceLinear pivot (PTOP.ConcreteSources.aSource base 10) c)).comp
      (aggregateSources (f:=ZMod p) pivot base c pair)=0 := by
  apply LinearMap.ext
  intro x
  exact gd_source_mOwn_zero baseRead pivot base c pair (packing x.val)

#print axioms gdLinear
#print axioms selected_aggregate_entries
#print axioms own_aggregate_zero
end PTOP.GuardSufficiencyConcreteAggregate
