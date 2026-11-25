import AspisRRKS60Codec

/-! Absorb frames carry the previous transcript state at offset zero. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS112
open FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem absorb_target {M Cv : Type} {L : Nat} (p : Params M Cv L) (s : State)
    (label : AspisV8R19.DuplexFrames.Byte) (data : Bytes) (h : data.length ≤ p.D) :
    AspisRR.RoundKS60.nodeCTarget 4 (absorbA p s label data h).toBytes = some s := by
  change BinRawByteCollisionTargets.fixed 0 (absorbA p s label data h).toBytes = some s
  exact BinRawByteCollisionTargets.prefix_of_take _ s (toBytes_absorbA p s label data h)

#print axioms absorb_target
end AspisRR.RoundKS112
end
