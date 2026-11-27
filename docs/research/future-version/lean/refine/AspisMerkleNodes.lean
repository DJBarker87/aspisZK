import AspisMerkleBuffers

/-! Literal binary parent framing used by merged_level's digest_into sites. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1.BinMerkle32Path AspisR1.OracleDecisionMultiTree

theorem nodeBytes_children (left right : State) :
    nodeBytes (children left right) = bytes left ++ [0xFF] ++ bytes right := by
  have h := AspisR1.BinGrammar.nodeInput_slices (children left right)
  exact List.cons.inj h |>.2

def parentParts (left right : DigestBytes) : Parts :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize [
    Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [
      aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG]),
    Aeneas.Std.Array.to_slice left,
    Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [
      aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP]),
    Aeneas.Std.Array.to_slice right])

theorem parent_frame (left right : State) :
    flatten (parentParts (bytesOf left) (bytesOf right)) =
      nodeInput (children left right) := by
  have hl := Transcript.bytesOf_bytes left
  have hr := Transcript.bytesOf_bytes right
  change (bytesOf left).val.map byteOf = bytes left at hl
  change (bytesOf right).val.map byteOf = bytes right at hr
  simp [flatten, parentParts, Aeneas.Std.Array.to_slice,
    aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG,
    aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP, byteOf,
    hl, hr, nodeInput, nodeBytes_children]

#print axioms parent_frame
theorem parent_refines (H : Oracle) (left right : State) (old : DigestBytes) :
    (dig H).digest_into () (parentParts (bytesOf left) (bytesOf right)) old =
      .ok (bytesOf (H (nodeInput (children left right)))) := by
  rw [dig_into_total, parent_frame]

#print axioms parent_refines
theorem parent_deployed_refines (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (left right : State) (old : DigestBytes) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into ()
      (parentParts (bytesOf left) (bytesOf right)) old =
      .ok (bytesOf (H (nodeInput (children left right)))) := by
  rw [solana_digest_into_eq H runtime]
  exact parent_refines H left right old

#print axioms parent_deployed_refines
#print axioms nodeBytes_children
end AspisRefine.Merkle
