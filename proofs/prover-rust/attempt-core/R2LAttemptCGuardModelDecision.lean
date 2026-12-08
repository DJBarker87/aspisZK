import R2LAttemptCGuardCoverageDecision
import R2LAttemptCGuardRowSets

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Native/model rank-test transport from the actual balanced rows. The
premise is a cell-data binding, not a rank or successful-result assumption. -/
theorem guard_raw_lane_pass_model {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (raw : GuardRaw) (n lane : Usize) (width : n.val≤112) (hl : lane.val<16)
    (readback : ∀ (r : Usize) (hr : r.val<1024), guardPrivateVector raw n r =
      fun k => PTOP.GuardModel.balancedRaw c 1023 ⟨r.val,hr⟩ (Fin.castLE width k)) :
    guardRawLanePass raw lane n ↔
      let project := fun r (k : Fin n.val) => PTOP.GuardModel.balancedRaw c 1023 r (Fin.castLE width k)
      let rl := (PTOP.EndLink.searchColumns ((PTOP.GuardModel.eligibleRows ⟨lane.val,hl⟩).map project)).rank
      let rp := (PTOP.EndLink.searchColumns (PTOP.GuardModel.privateRows.map project)).rank
      rl=n.val ∨ rl=rp := by
  let rows := fun r (k : Fin n.val) => PTOP.GuardModel.balancedRaw c 1023 r (Fin.castLE width k)
  have privateSet := guard_private_set_transport raw n rows readback
  have laneSet := guard_lane_set_transport raw n lane hl rows readback
  dsimp only
  rw [PTOP.GuardSufficiencySearch.searchColumns_rank_eq,
    PTOP.GuardSufficiencySearch.searchColumns_rank_eq]
  have laneRank := congrArg (fun S : Set (Fin n.val → M31Exact) =>
    Module.finrank M31Exact (Submodule.span M31Exact S)) laneSet
  have privateRank := congrArg (fun S : Set (Fin n.val → M31Exact) =>
    Module.finrank M31Exact (Submodule.span M31Exact S)) privateSet
  change guardRawLaneRank raw lane n = _ at laneRank
  change guardRawPrivateRank raw n = _ at privateRank
  unfold guardRawLanePass
  rw [laneRank,privateRank]

/-- Complete native coverage decision at a model record, conditional ONLY on
canonical raw data, width, platform and the explicit balanced-row readback.
Issued-weight construction is deliberately not hidden in an abstract bundle. -/
theorem guard_covered_model_decision {Ch : Type} (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (raw : GuardRaw) (n : Usize) (width : n.val≤112)
    (canonical : ∀ r,r<1024 → ∀ k,k<112 → CanonM31 (raw[r]!)[k]!)
    (readback : ∀ (r : Usize) (hr : r.val<1024), guardPrivateVector raw n r =
      fun k => PTOP.GuardModel.balancedRaw c 1023 ⟨r.val,hr⟩ (Fin.castLE width k)) :
    prover.guard_covered raw n=ok (decide (PTOP.GuardModel.covered c n.val width)) := by
  rw [guard_covered_rank_decision hAny hPair platform raw n width canonical]
  have props : guardRawCoveredFrom raw n 0 ↔ PTOP.GuardModel.covered c n.val width := by
    constructor
    · intro all lane
      let native : Usize := Usize.ofNatCore lane.val (by scalar_tac)
      have value : native.val=lane.val := by simp only [native,Usize.ofNatCore_val_eq]
      have bound : native.val<16 := by rw [value];exact lane.isLt
      have pass := (guard_raw_lane_pass_model c raw n native width bound readback).mp
        (all native (by omega) bound)
      have same : (⟨native.val,bound⟩ : Fin 16)=lane := Fin.ext value
      simpa only [same] using pass
    · intro all lane _ bound
      exact (guard_raw_lane_pass_model c raw n lane width bound readback).mpr (all ⟨lane.val,bound⟩)
  apply congrArg Result.ok
  exact decide_eq_decide.mpr props

#print axioms guard_raw_lane_pass_model
#print axioms guard_covered_model_decision
end PTOP.R2L.C
end
