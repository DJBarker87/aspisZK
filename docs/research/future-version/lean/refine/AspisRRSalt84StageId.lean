import AspisRRSalt65Chain

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt84
open AspisRR.Repaired PVSim.Round23.Provenance
open AspisRR.RoundSalt11 AspisRR.RoundSalt65

/-- Within one call, a stage identifier determines its stage counter. -/
theorem stageId_counter_injective (m : Nat) (y z : Yc)
    (same : stageId m y = stageId m z) : y.s = z.s := by
  have ha := congrArg CommitmentId.attempt same
  have ht := congrArg (fun id : CommitmentId => id.tree.val) same
  simp only [stageId] at ha ht
  omega

#print axioms stageId_counter_injective
end AspisRR.RoundSalt84
end
