import R2LBridgeGuard3MG
import R2LBridge4SemOps

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Discharges `CoverageSemanticsMatches c alpha` for any model public record `c`
whose code-determined early fields agree with `issuedEarlyRecord c alpha`
(in particular `issuedEarlyRecord`, `issuedTraceRecord`, and `issuedGuardRecord`). -/
theorem coverageSemanticsMatches_of_early {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha)
    (hEarly : issuedEarlyRecord c alpha = c) :
    CoverageSemanticsMatches c alpha := by
  intro lane row hlane hrow
  have hl : 16 ≤ lane.val ∧ lane.val ≤ 28 ∧ lane.val ≠ 26 := by
    rcases hlane with ⟨h1, h2⟩ | h27 | h28 <;> omega
  obtain ⟨out, hout, hcan, heq⟩ := coverage_semantics_model platform c alpha ca lane row hl hrow
  refine ⟨out, ?_, ?_, ?_⟩
  · rw [guard3_coverage_semantics_spec platform]
    exact hout
  · intro k
    exact hcan k.val k.isLt
  · intro k
    have hk := heq k
    rw [hEarly] at hk
    exact hk

#print axioms coverageSemanticsMatches_of_early

end PTOP.R2L.C
end
