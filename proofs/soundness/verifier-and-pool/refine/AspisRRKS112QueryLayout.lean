import AspisRRKS112AdvanceLayout
import R1QuerySamplerBridge

/-! Successive query-row advance inputs carry the preceding advance output. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS112
open FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem query_advance_target {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (H : Addr L → State) (s : State) (k : Nat) :
    AspisRR.RoundKS60.nodeCTarget 4
      (advanceA p (QuerySampler.state p H s (k+1))).toBytes =
      some (H (advanceA p (QuerySampler.state p H s k))) := by
  rw [QuerySamplerBridge.state_step]
  exact advance_target p _

#print axioms query_advance_target
end AspisRR.RoundKS112
end
