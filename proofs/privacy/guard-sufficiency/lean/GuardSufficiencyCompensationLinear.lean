import GuardSufficiencyConcreteAggregate
import GuardSufficiencyCompensatedSource

/-! Constructed linear compensation and local-lift algebra at the prime
base field. The preliminary own section remains explicitly unproved; no
native own-chart or semantic-entry attachment is inferred from it. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
namespace PTOP.GuardSufficiencyCompensationLinear
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.GuardSufficiencySourceSlots PTOP.GuardSufficiencySourceCompensation
open PTOP.GuardSufficiencyPhysicalDetection PTOP.GuardSufficiencyCompensatedSource
open PTOP.GuardSufficiencyPrimeLinear PTOP.GuardSufficiencyConcreteAggregate
variable {p : ℕ} [Fact p.Prime]
variable {K E Ch : Type} [Field K] [Field E]
  [Algebra (ZMod p) K] [Algebra (ZMod p) E] [Algebra K E]
  [IsScalarTower (ZMod p) K E]

def compensation (pivot : Fin 10 → Bool) (base : Subfield K) [Module (ZMod p) base]
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (pair : E ≃ₗ[K] (Fin 2 → K)) :
    PTOP.ConcreteSources.A base 10 →ₗ[ZMod p] PTOP.ConcreteSources.A base 10 :=
  LinearMap.id - (gdLinear base c.order pair c.gamma).comp
    (additiveLinear (unbalancedQ (PTOP.ConcreteSources.aSource base 10) c))

theorem compensation_apply (pivot : Fin 10 → Bool) (base : Subfield K) [Module (ZMod p) base]
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (pair : E ≃ₗ[K] (Fin 2 → K))
    (a : PTOP.ConcreteSources.A base 10) :
    compensation (p:=p) pivot base c pair a=compensatedA pivot base c pair a := rfl

/-- Own data is unchanged by the actual linear compensation. -/
theorem own_compensation (baseRead : K →ₗ[ZMod p] ZMod p) (pivot : Fin 10 → Bool)
    (base : Subfield K) [Module (ZMod p) base]
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (pair : E ≃ₗ[K] (Fin 2 → K)) :
    (sourceOwn baseRead (sourceLinear pivot (PTOP.ConcreteSources.aSource base 10) c)).comp
      (compensation pivot base c pair) =
    sourceOwn baseRead (sourceLinear pivot (PTOP.ConcreteSources.aSource base 10) c) := by
  apply LinearMap.ext
  intro a
  exact compensated_own_unchanged baseRead pivot base c pair a

/-- All aggregate rows vanish on the whole compensated source map. -/
theorem aggregate_compensation (pivot : Fin 10 → Bool) (base : Subfield K) [Module (ZMod p) base]
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (pair : E ≃ₗ[K] (Fin 2 → K))
    (AddedEmbedding : c.embedding=algebraMap K E)
    (AddedDet : PTOP.GuardSufficiencyCompensation.determinant
      (pair (c.gamma^27)) (pair (c.gamma^28)) ≠ 0) :
    (sourceAggregate c.gamma (sourceLinear pivot (PTOP.ConcreteSources.aSource base 10) c)).comp
      (compensation (p:=p) pivot base c pair)=0 := by
  apply LinearMap.ext
  intro a
  change PTOP.LateRowsPivot.slotsMap (algebraMap K E) c.gamma
    (sL pivot (PTOP.ConcreteSources.aSource base 10) c (compensatedA pivot base c pair a))=0
  rw [← AddedEmbedding]
  exact compensated_slots_zero pivot base c pair AddedEmbedding AddedDet a

def localLift (pivot : Fin 10 → Bool) (base : Subfield K) [Module (ZMod p) base]
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (pair : E ≃ₗ[K] (Fin 2 → K))
    (preliminary : MOwn (ZMod p) K →ₗ[ZMod p] PTOP.ConcreteSources.A base 10) :=
  (compensation (p:=p) pivot base c pair).comp preliminary

/-- The preliminary section is ADDED and remains the native common-own-chart
obligation. Compensation does not assume another own or aggregate identity. -/
theorem local_own (baseRead : K →ₗ[ZMod p] ZMod p) (pivot : Fin 10 → Bool)
    (base : Subfield K) [Module (ZMod p) base]
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (pair : E ≃ₗ[K] (Fin 2 → K))
    (preliminary : MOwn (ZMod p) K →ₗ[ZMod p] PTOP.ConcreteSources.A base 10)
    (AddedPreliminaryOwn :
      (sourceOwn baseRead (sourceLinear pivot (PTOP.ConcreteSources.aSource base 10) c)).comp preliminary=LinearMap.id) :
    (sourceOwn baseRead (sourceLinear pivot (PTOP.ConcreteSources.aSource base 10) c)).comp
      (localLift pivot base c pair preliminary)=LinearMap.id := by
  rw [localLift,← LinearMap.comp_assoc,own_compensation,AddedPreliminaryOwn]

theorem local_aggregate (pivot : Fin 10 → Bool)
    (base : Subfield K) [Module (ZMod p) base]
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (pair : E ≃ₗ[K] (Fin 2 → K))
    (preliminary : MOwn (ZMod p) K →ₗ[ZMod p] PTOP.ConcreteSources.A base 10)
    (AddedEmbedding : c.embedding=algebraMap K E)
    (AddedDet : PTOP.GuardSufficiencyCompensation.determinant
      (pair (c.gamma^27)) (pair (c.gamma^28)) ≠ 0) :
    (sourceAggregate c.gamma (sourceLinear pivot (PTOP.ConcreteSources.aSource base 10) c)).comp
      (localLift (p:=p) pivot base c pair preliminary)=0 := by
  rw [localLift,← LinearMap.comp_assoc,aggregate_compensation pivot base c pair AddedEmbedding AddedDet,
    LinearMap.zero_comp]

#print axioms compensation_apply
#print axioms own_compensation
#print axioms aggregate_compensation
#print axioms local_own
#print axioms local_aggregate
end PTOP.GuardSufficiencyCompensationLinear
