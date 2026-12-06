import GuardModelFamilySources
import GuardModelFamilyPacking
import GuardModelFamilyTailIdentified
import GuardModelCorrectedTail

/-! Exact actual-source tails of both sparse free-channel families. The two
retained identifications are the pivot exclusion and the field embedding. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords PTOP.GuardSufficiencyPrefix
open PTOP.GuardSufficiencyBalancedSource PTOP.GuardSufficiencyCoefficientSource
open PTOP.GuardSufficiencySourceNativePQ
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

def fixed_family0_tail_entries {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE) (ch : Fin 3) (d : Fin 256) :=
  family0_tail_identified (E:=WideE) c.alpha0 c.alpha1
    (PTOP.SpecAttemptPivot.weights (physicalRow 0) c) (sourceRaw (physicalRow 0) c)
    (fun i => c.embedding (c.cx i)) c.lx (tailColumnFixed c)
    (fixed_tailColumn_source c AddedPivotExcluded AddedEmbedding) ch d
    (familyTailFixed c 0 ch d.val) (by rfl)

def fixed_family1_tail_entries {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE) (ch : Fin 3) (d : Fin 64) :=
  family1_tail_identified (E:=WideE) c.alpha0 c.alpha1
    (PTOP.SpecAttemptPivot.weights (physicalRow 0) c) (sourceRaw (physicalRow 0) c)
    (fun i => c.embedding (c.cx i)) c.lx (tailColumnFixed c)
    (fixed_tailColumn_source c AddedPivotExcluded AddedEmbedding) ch d
    (familyTailFixed c 1 ch d.val) (by rfl)

#print axioms fixed_family0_tail_entries
#print axioms fixed_family1_tail_entries
end PTOP.GuardModel
