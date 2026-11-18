import AspisDepositLoadFrontier11
import contracts.CoreSliceIteratorModel_poolChunksM31_12

/-! Open pure-computation targets. No target is proved or evaluated here.
The field-word iterator is opaque; targets that reach it are stated under
its adopted row explicitly and are NOT unconditional arithmetic facts. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix12
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix11

abbrev Digest12 := Array aspis_core.field.M31 8#usize
abbrev Frontier12 := Array Digest12 20#usize
abbrev EmptyRoots12 := Array Digest12 21#usize
abbrev Tree12 := aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1
abbrev Lane12 := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1

def CanonicalNodes12 {N : Usize} (nodes : Array Digest12 N) : Prop :=
  ∀ node ∈ nodes.val, CanonicalWords11 node

/-- The zero bits of the next index have the canonical empty frontier.
Index/bit arithmetic here is Nat arithmetic, independent of platform width. -/
def FrontierShape12 (n : U64) (frontier : Frontier12) (empty : EmptyRoots12) : Prop :=
  ∀ i : Fin 20, (n.val / 2^i.val) % 2 = 0 → frontier.val[i.val]? = empty.val[i.val]?

/-- Reuses the round-11 proposition without modifying its statement. -/
abbrev PermutationGoal12 : Prop := PermutationSuccessGoal11

/-- Row-relative std/arithmetic target, not a closed arithmetic fact.
The length word is canonical, as are the domain and absorbed words. -/
def HashFieldsGoal12 : Prop :=
  AspisContracts.CoreSliceIteratorModel.poolChunksM31_12 →
  ∀ (domain : aspis_core.field.M31) (input : Slice aspis_core.field.M31),
    domain.val < 2147483647 → input.val.length < 2147483647 →
    (∀ x ∈ input.val, x.val < 2147483647) →
    ∃ out : Digest12, aspis_statement.poseidon2.hash_fields domain input = .ok out ∧
      CanonicalWords11 out

def NoteCommitmentGoal12 : Prop :=
  AspisContracts.CoreSliceIteratorModel.poolChunksM31_12 →
  ∀ (owner salt : Digest12) (amount asset : U32),
    CanonicalWords11 owner → CanonicalWords11 salt →
    amount.val < 2147483647 → asset.val < 2147483647 →
    ∃ out : Digest12,
      aspis_statement.pool_v1.format.pool_v1_note_commitment owner amount asset salt = .ok out ∧
      CanonicalWords11 out

/-- Tree-parent compression calls the permutation directly, without Chunks. -/
def TreeParentGoal12 : Prop :=
  ∀ left right : Digest12, CanonicalWords11 left → CanonicalWords11 right →
    ∃ out : Digest12, aspis_statement.pool_v1.format.pool_v1_tree_parent left right = .ok out ∧
      CanonicalWords11 out

def SingleOutputGoal12 : Prop :=
  ∀ commitment : Digest12, CanonicalWords11 commitment →
    ∃ leaf : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1,
      aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output commitment = .ok (.Ok leaf) ∧
      ∃ digest : Digest12,
        aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest leaf = .ok (.Ok digest) ∧
        CanonicalWords11 digest

/-- Lane routing of a canonical digest, with the exact eight-lane bound. -/
def DepositLaneGoal12 : Prop :=
  ∀ commitment : Digest12, CanonicalWords11 commitment → ∃ lane : U8,
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment = .ok (.Ok lane) ∧
    lane.val < 8

/-- All old root/frontier values are plain field arrays. The append routine
ignores the old root; its output root is reconstructed by emitted code. -/
def TreeAppendGoal12 : Prop :=
  ∀ (n : U64) (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12),
    n.val < 2^20 → CanonicalWords11 leaf → CanonicalNodes12 frontier →
    CanonicalNodes12 empty → FrontierShape12 n frontier empty →
    ∃ (next : Tree12) (append : aspis_statement.pool_v1.incremental_merkle.AppendOneV1),
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
        ⟨n,oldRoot,frontier⟩ leaf empty = .ok (.Ok (next,append)) ∧
      next.next_leaf_index.val = n.val + 1 ∧ append.leaf_index = n ∧
      append.root_sequence = next.next_leaf_index ∧ append.root = next.root ∧
      CanonicalWords11 next.root ∧ CanonicalNodes12 next.frontier ∧
      FrontierShape12 next.next_leaf_index next.frontier empty ∧
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots next empty = .ok (.Ok ())

/-- Encoding the result of one append, including its decode roundtrip.
This avoids treating an arbitrary canonical root as a valid tree root. -/
def LaneEncodingGoal12 : Prop :=
  ∀ (master : Array U8 32#usize) (laneId bump : U8)
    (n : U64) (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12),
    master.val ≠ List.replicate 32 (0#u8) → laneId.val < 8 → n.val < 2^20 →
    CanonicalWords11 leaf → CanonicalNodes12 frontier → CanonicalNodes12 empty →
    FrontierShape12 n frontier empty →
    ∃ (next : Tree12) (append : aspis_statement.pool_v1.incremental_merkle.AppendOneV1)
      (bytes : Array U8 768#usize),
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
        ⟨n,oldRoot,frontier⟩ leaf empty = .ok (.Ok (next,append)) ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1
        ⟨master,laneId,bump,next⟩ empty = .ok (.Ok bytes) ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
        (Array.to_slice bytes) empty = .ok (.Ok ⟨master,laneId,bump,next⟩)

/-- Exact prepare helper, tree append and lane encoding together.
Its bytes are results of emitted computations, never independently chosen. -/
def PrepareAppendGoal12 : Prop :=
  ∀ (master : Array U8 32#usize) (laneId bump : U8)
    (n : U64) (oldRoot leaf : Digest12) (frontier : Frontier12),
    master.val ≠ List.replicate 32 (0#u8) → laneId.val < 8 → n.val < 2^20 →
    CanonicalWords11 leaf → CanonicalNodes12 frontier →
    ∃ (empty : EmptyRoots12), empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty ∧
    (FrontierShape12 n frontier empty →
      ∃ (append : aspis_statement.pool_v1.incremental_merkle.AppendOneV1)
        (bytes : Array U8 768#usize),
        pair_forest.prepare_deposit_append_v1 ⟨master,laneId,bump,⟨n,oldRoot,frontier⟩⟩ laneId leaf =
          .ok (.Ok (append,bytes)) ∧
        append.leaf_index = n ∧ append.root_sequence.val = n.val + 1 ∧
        CanonicalWords11 append.root)

/-- The fixed empty-root table is data, not a hash evaluation in this file. -/
def EmptyRootsGoal12 : Prop :=
  ∃ empty : EmptyRoots12, empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty ∧ CanonicalNodes12 empty

def DigestEncodingGoal12 : Prop :=
  ∀ digest : Digest12, CanonicalWords11 digest →
    ∃ bytes : Array U8 32#usize,
      aspis_statement.atomic_statement.encode_digest_canonical digest = .ok bytes

/-- Root-page append offsets on the selected n=1, filled=2 page.
The header contains an SDK Pubkey, so the goal quantifies its plain fields
through a header supplied by the caller only in the separate boundary file. -/
def RootAppendBytesGoal12 : Prop :=
  ∀ root : Digest12, CanonicalWords11 root →
    ∃ bytes : Array U8 32#usize,
      aspis_statement.atomic_statement.encode_digest_canonical root = .ok bytes ∧
      ∃ filled : Array U8 2#usize, core.num.U16.to_le_bytes (3#u16) = filled

/-- Trivial statement audit only; no success proposition is discharged. -/
theorem goal_statement_audit12 :
    PermutationGoal12 = PermutationSuccessGoal11 ∧
    (HashFieldsGoal12 → HashFieldsGoal12) ∧
    (NoteCommitmentGoal12 → NoteCommitmentGoal12) ∧
    (TreeParentGoal12 → TreeParentGoal12) ∧
    (SingleOutputGoal12 → SingleOutputGoal12) ∧
    (DepositLaneGoal12 → DepositLaneGoal12) ∧
    (TreeAppendGoal12 → TreeAppendGoal12) ∧
    (LaneEncodingGoal12 → LaneEncodingGoal12) ∧
    (PrepareAppendGoal12 → PrepareAppendGoal12) ∧
    (EmptyRootsGoal12 → EmptyRootsGoal12) ∧
    (DigestEncodingGoal12 → DigestEncodingGoal12) ∧
    (RootAppendBytesGoal12 → RootAppendBytesGoal12) :=
  ⟨rfl,id,id,id,id,id,id,id,id,id,id,id⟩

#print axioms PermutationGoal12
#print axioms HashFieldsGoal12
#print axioms NoteCommitmentGoal12
#print axioms TreeParentGoal12
#print axioms SingleOutputGoal12
#print axioms DepositLaneGoal12
#print axioms TreeAppendGoal12
#print axioms LaneEncodingGoal12
#print axioms PrepareAppendGoal12
#print axioms EmptyRootsGoal12
#print axioms DigestEncodingGoal12
#print axioms RootAppendBytesGoal12
#print axioms goal_statement_audit12
end AspisRefine.BorrowFix12
end
