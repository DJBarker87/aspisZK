import AspisRRKS60Codec
import R1OpeningReseedFrame

/-! The row-26 reseed carries the preceding advance output at its tail. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS112
open FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem reseed_target (tag : AspisV8R19.DuplexFrames.Byte) (s : State) {L : Nat} (hL : 62 ≤ L) :
    AspisRR.RoundKS60.nodeCTarget 2 (OpeningReseedFrame.addr tag hL s).toBytes = some s := by
  change BinRawByteCollisionTargets.trailing (OpeningReseedFrame.addr tag hL s).toBytes = some s
  rw [OpeningReseedFrame.addr_bytes]
  exact BinRawByteCollisionTargets.trailing_frame (OpeningReseedFrame.domain ++ [tag]) s

#print axioms reseed_target
end AspisRR.RoundKS112
end
