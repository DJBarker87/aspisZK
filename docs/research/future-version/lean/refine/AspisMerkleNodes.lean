import AspisMerkleBuffers

/-! Literal binary parent framing used by merged_level's digest_into sites. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1.BinMerkle32Path AspisR1.OracleDecisionMultiTree

theorem nodeBytes_children (left right : State) :
    nodeBytes (children left right) = bytes left ++ bytes right := by
  apply List.ext_getElem
  · simp [nodeBytes, bytes]
  · intro j h₁ h₂
    have hj : j < 64 := by simpa [nodeBytes] using h₁
    by_cases hl : j < 32
    · have hdiv : j / 32 = 0 := by omega
      have hmod : j % 32 = j := Nat.mod_eq_of_lt hl
      simp [nodeBytes, childByte, children, bytes, List.getElem_append,
        hl, hdiv, hmod]
    · have hdiv : j / 32 = 1 := by omega
      have hmod : j % 32 = j-32 := by omega
      simp [nodeBytes, childByte, children, bytes, List.getElem_append,
        hl, hdiv, hmod]

def parentParts (left right : DigestBytes) : Parts :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 3#usize [
    Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [
      aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG]),
    Aeneas.Std.Array.to_slice left, Aeneas.Std.Array.to_slice right])

theorem parent_frame (left right : State) :
    flatten (parentParts (bytesOf left) (bytesOf right)) =
      nodeInput (children left right) := by
  have hl := Transcript.bytesOf_bytes left
  have hr := Transcript.bytesOf_bytes right
  change (bytesOf left).val.map byteOf = bytes left at hl
  change (bytesOf right).val.map byteOf = bytes right at hr
  simp [flatten, parentParts, Aeneas.Std.Array.to_slice,
    aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG, byteOf,
    hl, hr, nodeInput, nodeBytes_children]

theorem parent_refines (H : Oracle) (left right : State) (old : DigestBytes) :
    (dig H).digest_into () (parentParts (bytesOf left) (bytesOf right)) old =
      .ok (bytesOf (H (nodeInput (children left right)))) := by
  rw [dig_into_total, parent_frame]

theorem parent_deployed_refines (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (left right : State) (old : DigestBytes) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into ()
      (parentParts (bytesOf left) (bytesOf right)) old =
      .ok (bytesOf (H (nodeInput (children left right)))) := by
  rw [solana_digest_into_eq H runtime]
  exact parent_refines H left right old

#print axioms nodeBytes_children
#print axioms parent_frame
#print axioms parent_refines
#print axioms parent_deployed_refines
end AspisRefine.Merkle
