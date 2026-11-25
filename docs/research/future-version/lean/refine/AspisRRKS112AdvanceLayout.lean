import AspisRRKS60Codec

/-! Ordinary and query sampler advance addresses carry their input state at offset zero. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS112
open FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem advance_target {M Cv : Type} {L : Nat} (p : Params M Cv L) (s : State) :
    AspisRR.RoundKS60.nodeCTarget 4 (advanceA p s).toBytes = some s := by
  change BinRawByteCollisionTargets.fixed 0 (advanceA p s).toBytes = some s
  exact BinRawByteCollisionTargets.prefix_of_take _ s (toBytes_advanceA p s)

#print axioms advance_target
end AspisRR.RoundKS112
end
