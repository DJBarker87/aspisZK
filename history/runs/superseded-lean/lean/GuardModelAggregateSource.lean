import GuardModelDetBridge
import GuardModelWidePair
import GuardModelBaseCoordinates
import GuardSufficiencyConcreteAggregate
import GuardSufficiencyCompensationLinear

/-! Concrete source equations at the wide model. Geometry and the public
embedding are explicitly ADDED model identifications. Guard4 supplies the
determinant. No own-zero, aggregate-entry, compensation, or rank premise.
NonDegenerate is not used by these equations; they are not the failing step. -/
noncomputable section
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace PTOP.GuardModel
open FieldInstance54 PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.GuardSufficiencySourceCompensation PTOP.GuardSufficiencyPrimeLinear
open PTOP.GuardSufficiencyConcreteAggregate PTOP.GuardSufficiencyBalancedSource
open PTOP.GuardSufficiencySelectedAggregate PTOP.GuardSufficiencyCoefficientSource

def modelSource {Ch : Type} (c : Public Ch) :=
  sourceLinear (p:=P) (physicalRow 0) (PTOP.ConcreteSources.aSource qmBase 10) c

def modelAggregateSources {Ch : Type} (c : Public Ch) :=
  aggregateSources (f:=M31) (physicalRow 0) qmBase c widePair

def modelCompensation {Ch : Type} (c : Public Ch) :=
  PTOP.GuardSufficiencyCompensationLinear.compensation
    (p:=P) (physicalRow 0) qmBase c widePair

theorem model_selected_aggregate_entries {Ch : Type} (c : Public Ch)
    (AddedGeometry : geo (physicalRow 0) c)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE) (passed : guard4 c) :
    (((PTOP.GuardSufficiencyPQLinear.select
      (fun i => c.embedding (c.cx i)) (fun i => c.embedding (c.cy i)) c.lx c.ly).restrictScalars M31).comp
      (sourceAggregate c.gamma (modelSource c))).comp (modelAggregateSources c) =
    (balancedMap c.alpha0 c.alpha1 (Eval0 (physicalRow 0) c) (Eval1 c)
      (Tail (physicalRow 0) c)).restrictScalars M31 :=
  selected_aggregate_entries (physicalRow 0) qmBase c widePair AddedGeometry AddedEmbedding
    (model_pair_det_nonzero c passed)

theorem model_aggregate_own_zero {Ch : Type} (c : Public Ch) :
    (sourceOwn qmBaseRead (modelSource c)).comp (modelAggregateSources c) = 0 :=
  own_aggregate_zero qmBaseRead (physicalRow 0) qmBase c widePair

theorem model_compensation_own {Ch : Type} (c : Public Ch) :
    (sourceOwn qmBaseRead (modelSource c)).comp (modelCompensation c) =
      sourceOwn qmBaseRead (modelSource c) :=
  PTOP.GuardSufficiencyCompensationLinear.own_compensation
    qmBaseRead (physicalRow 0) qmBase c widePair

theorem model_compensation_aggregate {Ch : Type} (c : Public Ch)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE) (passed : guard4 c) :
    (sourceAggregate c.gamma (modelSource c)).comp (modelCompensation c) = 0 :=
  PTOP.GuardSufficiencyCompensationLinear.aggregate_compensation
    (physicalRow 0) qmBase c widePair AddedEmbedding (model_pair_det_nonzero c passed)

#print axioms model_selected_aggregate_entries
#print axioms model_aggregate_own_zero
#print axioms model_compensation_own
#print axioms model_compensation_aggregate
end PTOP.GuardModel
