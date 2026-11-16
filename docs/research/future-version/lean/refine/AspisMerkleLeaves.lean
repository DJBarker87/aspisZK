import AspisDigRuntime
import OraclePortSelectedDraft

/-! Pinned private-leaf framing. All oracle statements are pointwise values.
No statement here asserts the multiproof refinement. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem private_leaf_refines (H : Oracle) (tag : U8) (value : Slice U8)
    (salt : DigestBytes) :
    aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
      (dig H) () tag value salt =
      .ok (bytesOf (H (AspisR1.BinMerkle32Leaf.leafInput (byteOf tag)
        (value.val.map byteOf) (salt.val.map byteOf)))) := by
  simp [aspis_core.state_only_private_merkle.private_leaf_hash_with_digest,
    aspis_core.state_only_private_merkle.DOM_LEAF, dig, flatten, lift,
    Aeneas.Std.Array.to_slice, AspisR1.BinMerkle32Leaf.leafInput, byteOf]

theorem private_leaf_deployed_refines (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (tag : U8) (value : Slice U8) (salt : DigestBytes) :
    aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () tag value salt =
      .ok (bytesOf (H (AspisR1.BinMerkle32Leaf.leafInput (byteOf tag)
        (value.val.map byteOf) (salt.val.map byteOf)))) := by
  rw [solana_instance_eq H runtime]
  exact private_leaf_refines H tag value salt

/-- Byte preimage on an arbitrary opening prefix, using the EXISTING model
leafInput. The enclosing Parsed/opening join is a separate obligation. -/
def batchInput (tree : Nat) (q : Bytes) : Bytes :=
  if tree = 0 then AspisR1.BinMerkle32Leaf.leafInput 0x71
    (q.take 480) ((q.drop 608).take 32)
  else if tree = 1 then AspisR1.BinMerkle32Leaf.leafInput 0xf1
    ((q.drop 480).take 128) ((q.drop 640).take 32)
  else AspisR1.BinMerkle32Leaf.leafInput 0x72
    ((q.drop 672).take 128) ((q.drop 800).take 32)

theorem batchInput_model (p : AspisR1.OraclePortCompactDraft.Parsed)
    (tree pos : Nat) :
    batchInput tree (AspisR1.OraclePortSelectedDraft.opening p pos) =
      AspisR1.OraclePortSelectedDraft.leaf p tree pos := by
  rfl

def openingNeed (tree : Nat) : Nat :=
  if tree = 0 then 640 else if tree = 1 then 672 else 832

/-- Exact partial-domain semantics, including arbitrary trailing bytes. -/
theorem batch_leaf_refines (H : Oracle) (tree : Usize) (q : Slice U8) :
    aspis_r1_cost_probe.verifier.candidate.batch_leaf (dig H) () tree q =
      if openingNeed tree.val ≤ q.val.length then
        .ok (bytesOf (H (batchInput tree.val (q.val.map byteOf))))
      else .fail .panic := by
  unfold aspis_r1_cost_probe.verifier.candidate.batch_leaf
  split <;>
    simp_all [openingNeed, batchInput, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeUsizeSlice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index,
      core.array.TryFromArrayCopySlice.try_from, core.result.Result.unwrap,
      private_leaf_refines, Slice.length, UScalar.le_equiv, List.slice,
      aspis_core.r0.merkle.C1_TAG, aspis_core.r0.merkle.C2_TAG, byteOf]
  all_goals
    split <;> simp (disch := omega) [*, List.length_take, List.length_drop,
      List.map_take, List.map_drop]

  all_goals split <;> simp_all [List.map_take, List.map_drop]; omega

theorem batch_leaf_deployed_refines (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (tree : Usize) (q : Slice U8) :
    aspis_r1_cost_probe.verifier.candidate.batch_leaf
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () tree q =
      if openingNeed tree.val ≤ q.val.length then
        .ok (bytesOf (H (batchInput tree.val (q.val.map byteOf))))
      else .fail .panic := by
  rw [solana_instance_eq H runtime]
  exact batch_leaf_refines H tree q

theorem batchInput_prefix (tree : Nat) (q : Bytes) :
    batchInput tree (q.take 832) = batchInput tree q := by
  unfold batchInput
  split <;> (try split) <;>
    simp [List.take_take, List.drop_take]

/-- Construct the source slice from the existing model opening, including the
model's truncated openings. No wire-length premise is silently introduced. -/
def modelOpening (p : AspisR1.OraclePortCompactDraft.Parsed) (pos : Nat) : Slice U8 :=
  Slice.from ((AspisR1.OraclePortSelectedDraft.opening p pos).map u8Of) (by
    have h : (AspisR1.OraclePortSelectedDraft.opening p pos).length ≤ 832 := by
      unfold AspisR1.OraclePortSelectedDraft.opening AspisR1.OraclePortCompactDraft.slice
      exact List.length_take_le _ _
    simp only [List.length_map]
    scalar_tac)

theorem batch_leaf_model (H : Oracle) (tree : Usize)
    (p : AspisR1.OraclePortCompactDraft.Parsed) (pos : Nat) :
    aspis_r1_cost_probe.verifier.candidate.batch_leaf (dig H) () tree (modelOpening p pos) =
      if openingNeed tree.val ≤ (AspisR1.OraclePortSelectedDraft.opening p pos).length then
        .ok (bytesOf (H (AspisR1.OraclePortSelectedDraft.leaf p tree.val pos)))
      else .fail .panic := by
  rw [batch_leaf_refines]
  simp [modelOpening, List.map_map, Function.comp_def, Transcript.byte_roundtrip, batchInput_model]

theorem batch_leaf_model_deployed (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H) (tree : Usize)
    (p : AspisR1.OraclePortCompactDraft.Parsed) (pos : Nat) :
    aspis_r1_cost_probe.verifier.candidate.batch_leaf
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () tree (modelOpening p pos) =
      if openingNeed tree.val ≤ (AspisR1.OraclePortSelectedDraft.opening p pos).length then
        .ok (bytesOf (H (AspisR1.OraclePortSelectedDraft.leaf p tree.val pos)))
      else .fail .panic := by
  rw [solana_instance_eq H runtime]
  exact batch_leaf_model H tree p pos

#print axioms batch_leaf_model_deployed

#print axioms batch_leaf_model

#print axioms batch_leaf_deployed_refines
#print axioms batchInput_prefix

#print axioms batch_leaf_refines
#print axioms private_leaf_refines
#print axioms private_leaf_deployed_refines
#print axioms batchInput_model
end AspisRefine.Merkle
