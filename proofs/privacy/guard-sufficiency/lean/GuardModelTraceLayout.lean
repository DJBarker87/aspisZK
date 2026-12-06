import GuardModelSourceIssued
import GuardModelCorrectedSource
import GuardBridgeTraceRaw
import GuardBridgeTraceRowEquiv

/-! T1 physical/list and template/issued metadata dictionary. Last-row
inactivity is displayed as a layout condition; it is not added to the target.
The fixed valid layout still must discharge it before trace composition. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54
attribute [local instance] Classical.propDecidable Classical.decEq

 theorem physical_zero_inactive {Ch : Type} (c : Public Ch) : inactive c 0 :=
  Finset.mem_insert_self _ _

 theorem balanced_raw_column {Ch : Type} (c : Public Ch) (p r : Fin 1024) :
    balancedRaw c p r=PTOP.GuardSufficiencyOwn.balancedColumn
      (raw c) {s | inactive c s} p r := rfl

 theorem fixed_trace_own_entries {Ch : Type} (c : Public Ch) (j : Fin 112) :
    (matricesFixed c).own ((matricesFixed c).semanticLane 0) j=
      PTOP.GuardSufficiencyOwn.balancedColumn (raw c) {s | inactive c s} 0 (ownRows j) := rfl

 theorem mem_private_rows (r : Fin 1024) : r∈privateRows ↔ r≠1023 := by
  simp only [privateRows,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · intro h he
    subst r
    omega
  · intro h
    by_contra hh
    apply h
    apply Fin.ext
    omega

 theorem mem_eligible_rows (lane : Fin 16) (r : Fin 1024) :
    r∈eligibleRows lane ↔ r≠1023 ∧ PTOP.TraceLinkP.eligible r.val lane.val := by
  simp only [eligibleRows,List.mem_filter,mem_private_rows,decide_eq_true_eq]

 theorem physical_trace_eligible {Ch : Type} (c : Public Ch)
    (AddedLastInactive : inactive c 1023) (lane : Fin 16) (r : Fin 1024) :
    physicalRow r∈PTOP.TraceModelP.elig (physicalRow 0) c lane ↔ r∈eligibleRows lane := by
  have hd := PTOP.TraceModelP.depR_eq_last (physicalRow 0) c ⟨AddedLastInactive⟩ lane
  change physicalRow r∈(PTOP.TraceModelP.eligR c lane).erase
    (PTOP.TraceModelP.depR (physicalRow 0) c lane) ↔ _
  rw [hd,mem_eligible_rows]
  constructor
  · intro h
    obtain ⟨hne,hin⟩ := Finset.mem_erase.mp h
    refine ⟨fun he => hne (congrArg physicalRow he),?_⟩
    obtain ⟨s,hs,he⟩ := Finset.mem_image.mp hin
    have hsr := PTOP.GuardBridgeTraceRowEquiv.row_injective he
    subst s
    exact (Finset.mem_filter.mp hs).2
  · rintro ⟨hne,hel⟩
    apply Finset.mem_erase.mpr
    refine ⟨fun he => hne (PTOP.GuardBridgeTraceRowEquiv.row_injective he),?_⟩
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hel⟩,rfl⟩

 variable (g : Public SourceChallenges)
    (rep : _root_.Equiv PVSim.Causal.Q4 QM31) (ext : _root_.Equiv PVSim.Causal.E5 WideE)
    (queryPoint : Nat → QM31 × QM31) (foldPoint : Nat → WideE × WideE)
    (ch : PVSim.Causal.PublicChallenges7)

 theorem source_issued_allInactive :
    PTOP.LinkModelPivot.allInactive (physicalRow 0) (sourceIssued g rep ext queryPoint foldPoint ch)=
      PTOP.LinkModelPivot.allInactive (physicalRow 0) (installSourceLayout g) := rfl

 theorem source_issued_trace_elig :
    PTOP.TraceModelP.elig (physicalRow 0) (sourceIssued g rep ext queryPoint foldPoint ch)=
      PTOP.TraceModelP.elig (physicalRow 0) (installSourceLayout g) := rfl

 theorem source_issued_trace_dep :
    PTOP.TraceModelP.depR (physicalRow 0) (sourceIssued g rep ext queryPoint foldPoint ch)=
      PTOP.TraceModelP.depR (physicalRow 0) (installSourceLayout g) := rfl

 theorem source_issued_bSource :
    PTOP.ConcreteSources2Pivot.bSource2 (physicalRow 0)
      (sourceIssued g rep ext queryPoint foldPoint ch) qmBase
      (PTOP.TraceModelP.elig (physicalRow 0) (sourceIssued g rep ext queryPoint foldPoint ch))
      (PTOP.TraceModelP.depR (physicalRow 0) (sourceIssued g rep ext queryPoint foldPoint ch))=
    PTOP.ConcreteSources2Pivot.bSource2 (physicalRow 0) (installSourceLayout g) qmBase
      (PTOP.TraceModelP.elig (physicalRow 0) (installSourceLayout g))
      (PTOP.TraceModelP.depR (physicalRow 0) (installSourceLayout g)) := rfl

#print axioms physical_zero_inactive
#print axioms balanced_raw_column
#print axioms fixed_trace_own_entries
#print axioms mem_private_rows
#print axioms mem_eligible_rows
#print axioms physical_trace_eligible
#print axioms source_issued_allInactive
#print axioms source_issued_trace_elig
#print axioms source_issued_trace_dep
#print axioms source_issued_bSource
end PTOP.GuardModel
