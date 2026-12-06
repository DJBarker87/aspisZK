import GuardModelCompensatedColumns
import GuardModelCorrectedSource
import GuardModelCompensationScalars

/-! G2 actual canonical compensated columns and zero aggregate. Wide scalar
coordinates are rewritten symbolically before any source insertion. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows
open PTOP.GuardSufficiencyCompensatedUnit PTOP.GuardSufficiencyCompensatedSource
open PTOP.GuardSufficiencyGDSource PTOP.GuardSufficiencyCompensation
open PTOP.GuardSufficiencySourceCompensation

 theorem model_compensationA {Ch : Type} (c : Public Ch) (lane : Fin 10) :
    splitA widePair c.gamma (c.gamma^(PTOP.TypedSpecPivot.mLane lane).val)=(compensation c lane).1 := by
  simpa only [splitA,PTOP.TypedSpecPivot.mLane,compensation,gammaDet,Prod.fst] using
    congrArg Prod.fst (model_compensation_pair_coordinates c lane)

 theorem model_compensationB {Ch : Type} (c : Public Ch) (lane : Fin 10) :
    splitB widePair c.gamma (c.gamma^(PTOP.TypedSpecPivot.mLane lane).val)=(compensation c lane).2 := by
  simpa only [splitB,PTOP.TypedSpecPivot.mLane,compensation,gammaDet,Prod.snd] using
    congrArg Prod.snd (model_compensation_pair_coordinates c lane)

 def modelSemanticColumn {Ch : Type} (c : Public Ch) (lane : Fin 10) (row : Fin 1024) :
    PTOP.ConcreteSources.A qmBase 10 :=
  modelCompensation c (unitA qmBase lane (physicalRow row) 1)

 theorem model_semantic_column_native {Ch : Type} (c : Public Ch)
    (AddedEmbedding : c.embedding=algebraMap QM31 WideE) (lane : Fin 10) (row : Fin 1024) :
    modelSemanticColumn c lane row=nativeUnitA qmBase c widePair lane (physicalRow row) 1 := by
  simpa only [modelSemanticColumn,modelCompensation,
    PTOP.GuardSufficiencyCompensationLinear.compensation_apply] using
    native_unit_source_test (physicalRow 0) qmBase c widePair AddedEmbedding lane (physicalRow row) 1

 theorem model_semantic_column_source {Ch : Type} (c : Public Ch)
    (AddedEmbedding : c.embedding=algebraMap QM31 WideE) (lane : Fin 10) (row : Fin 1024) :
    PTOP.ConcreteSources.aSource qmBase 10 (modelSemanticColumn c lane row)=
      Pi.single (PTOP.TypedSpecPivot.mLane lane) (Pi.single (physicalRow row) 1)-
      Pi.single 27 (Pi.single (physicalRow row) (compensation c lane).1)-
      Pi.single 28 (Pi.single (physicalRow row) (compensation c lane).2) := by
  rw [model_semantic_column_native c AddedEmbedding,native_unit_columns,model_compensationA,model_compensationB]

 def model_semantic_column_aggregate {Ch : Type} (c : Public Ch)
    (AddedEmbedding : c.embedding=algebraMap QM31 WideE) (passed : guard4Fixed c)
    (lane : Fin 10) (row : Fin 1024) :=
  DFunLike.congr_fun (fixed_compensation_aggregate c AddedEmbedding passed)
    (unitA qmBase lane (physicalRow row) 1)

#print model_semantic_column_aggregate

#print axioms model_compensationA
#print axioms model_compensationB
#print axioms model_semantic_column_native
#print axioms model_semantic_column_source
#print axioms model_semantic_column_aggregate
end PTOP.GuardModel
