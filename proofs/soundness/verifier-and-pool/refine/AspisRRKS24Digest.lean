import AspisDigRuntime
import AspisRRKS9Layout

/-! A runtime digest helper for the item-29 node layout. -/
set_option autoImplicit false
namespace AspisRR.RoundKS24
open Aeneas Aeneas.Std AspisX1 AspisRefine
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RoundKS9

def parts (left right : DigestBytes) : Parts :=
  Array.to_slice (Array.make 4#usize [
    Array.to_slice (Array.make 1#usize [18#u8]), Array.to_slice left,
    Array.to_slice (Array.make 1#usize [255#u8]), Array.to_slice right])

theorem parts_frame (left right : State) :
    flatten (parts (bytesOf left) (bytesOf right)) = nodeC 0xFF left right := by
  have hl := Transcript.bytesOf_bytes left
  have hr := Transcript.bytesOf_bytes right
  change (bytesOf left).val.map byteOf = bytes left at hl
  change (bytesOf right).val.map byteOf = bytes right at hr
  simp [flatten, parts, Array.to_slice, Array.make, byteOf, hl, hr, nodeC]

theorem solana_nodeC (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (left right : State) (old : DigestBytes) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into ()
      (parts (bytesOf left) (bytesOf right)) old =
      .ok (bytesOf (H (nodeC 0xFF left right))) := by
  rw [solana_digest_into_eq H runtime, dig_into_total, parts_frame]

#print axioms parts_frame
#print axioms solana_nodeC
end AspisRR.RoundKS24
