import AspisGenesisTargets27
import AspisPoolHashAppendCoherent3
import AspisPoolHashClosed3
import AspisVaultConservationStatement1

/-! Round 30. Computation targets of the rollover deposit, lane part: a valid
lane tree with next_leaf_index = 255 (every lower level of the frontier full),
reached by 255 appends from the index-0 tree with a fixed canonical leaf; its
lane codec; the counter word; and the next append through the unchanged
`PrepareAppendGoal12`. Existence only: the tree is obtained by induction from
`append_coherent3`; no hash, tree level or frontier cell is evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash30
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.PoolHash27 AspisRefine.Pool.VaultCons
open aspis_statement.pool_v1.incremental_merkle
open aspis_statement.pool_v1.pair_forest_accounts

/-- A tree reached after `k` appends: validated, canonical, of frontier shape. -/
structure ValidAt30 (empty : EmptyRoots12) (k : Nat) (t : Tree12) : Prop where
  index : t.next_leaf_index.val = k
  root : CanonicalWords11 t.root
  frontier : CanonicalNodes12 t.frontier
  shape : FrontierShape12 t.next_leaf_index t.frontier empty
  valid : IncrementalMerkleTreeV1.validate_with_empty_roots t empty = .ok (.Ok ())

theorem valid_zero30 (empty : EmptyRoots12) (canonical : CanonicalNodes12 empty) :
    ValidAt30 empty 0 (GenesisTree27 empty) :=
  ⟨rfl,emptyTop_canonical27 empty canonical,emptyFrontier_canonical27 empty canonical,
    emptyFrontier_shape27 empty,genesis_valid27 empty⟩

theorem valid_step30 (empty : EmptyRoots12) (canonical : CanonicalNodes12 empty) (chain : EmptyChain3 empty)
    (leaf : Digest12) (leafCanonical : CanonicalWords11 leaf) (k : Nat) (bound : k + 1 < 2^20)
    (t : Tree12) (h : ValidAt30 empty k t) : ∃ t', ValidAt30 empty (k+1) t' := by
  obtain ⟨next,append,_,nv,_,_,_,rootC,frontC,shape,valid⟩ :=
    append_coherent3 t.next_leaf_index t.root leaf t.frontier empty (by rw [h.index]; omega)
      leafCanonical h.frontier canonical h.shape chain
  exact ⟨next,by rw [nv,h.index],rootC,frontC,shape,valid⟩

theorem valid_at30 (empty : EmptyRoots12) (canonical : CanonicalNodes12 empty) (chain : EmptyChain3 empty)
    (leaf : Digest12) (leafCanonical : CanonicalWords11 leaf) :
    ∀ k, k < 2^20 → ∃ t, ValidAt30 empty k t := by
  intro k
  induction k with
  | zero => intro _; exact ⟨_,valid_zero30 empty canonical⟩
  | succ k ih =>
    intro bound
    obtain ⟨t,h⟩ := ih (by omega)
    exact valid_step30 empty canonical chain leaf leafCanonical k bound t h

/-- The counter word of any lane image is the little-endian next leaf index. -/
theorem lane_counter30 (master : Array U8 32#usize) (laneId bump : U8) (tree : Tree12) :
    ((laneBytes3 master laneId bump tree).val.drop 88).take 8 =
      (core.num.U64.to_le_bytes tree.next_leaf_index).val := by
  obtain ⟨_,_,_,_,_,word,_⟩ := tree_parts3 tree
  have raw : ((treeImage3 tree).val.drop 8).take 8 =
      (core.num.U64.to_le_bytes tree.next_leaf_index).val := by
    simpa only [rangeSlice2,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
      Array.to_slice,Slice.length,Slice.from_val,UScalar.le_equiv,UScalar.ofNatCore_val_eq,
      Array.length_eq,show (8:Nat) ≤ 16 from by decide,show (16:Nat) ≤ 688 from by decide,
      and_self,ite_true,List.slice,Result.ok.injEq,Slice.eq_iff] using word
  simp [-List.reduceReplicate,laneBytes3,List.drop_append,List.take_append,raw]

theorem counter_255_30 : littleEndian1 (core.num.U64.to_le_bytes (255#u64)).val = 255 := by
  simp [core.num.U64.to_le_bytes,BitVec.toLEBytes,littleEndian1]
  decide

/-- The lane at index 255: its image encodes and decodes; the next append
through the unchanged prepare target yields leaf index 255, sequence 256 and a
canonical root. Every byte is an emitted-encoder result. -/
theorem rollover_lane_targets30 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (master : Array U8 32#usize) (laneId bump : U8) (leaf : Digest12)
    (nonzero : master.val ≠ List.replicate 32 (0#u8)) (laneRange : laneId.val < 8)
    (leafCanonical : CanonicalWords11 leaf) :
    ∃ (empty : EmptyRoots12) (tree : Tree12) (append : AppendOneV1) (nextImage : Array U8 768#usize),
      empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty ∧ CanonicalNodes12 empty ∧ EmptyChain3 empty ∧
      tree.next_leaf_index = 255#u64 ∧ CanonicalWords11 tree.root ∧ CanonicalNodes12 tree.frontier ∧
      FrontierShape12 tree.next_leaf_index tree.frontier empty ∧
      IncrementalMerkleTreeV1.validate_with_empty_roots tree empty = .ok (.Ok ()) ∧
      encode_pool_v1_pair_forest_lane_state_v1 ⟨bump,master,laneId,tree⟩ empty =
        .ok (.Ok (laneBytes3 master laneId bump tree)) ∧
      decode_pool_v1_pair_forest_lane_state_v1 (Array.to_slice (laneBytes3 master laneId bump tree)) empty =
        .ok (.Ok ⟨bump,master,laneId,tree⟩) ∧
      littleEndian1 (((laneBytes3 master laneId bump tree).val.drop 88).take 8) = 255 ∧
      pair_forest.prepare_deposit_append_v1 ⟨bump,master,laneId,tree⟩ laneId leaf =
        .ok (.Ok (append,nextImage)) ∧
      append.leaf_index = 255#u64 ∧ append.root_sequence.val = 256 ∧ CanonicalWords11 append.root := by
  obtain ⟨empty,source,canonical,chain⟩ := fixed_pair_empty_chain3
  obtain ⟨tree,h⟩ := valid_at30 empty canonical chain leaf leafCanonical 255 (by norm_num)
  have indexEq : tree.next_leaf_index = 255#u64 := by apply UScalar.eq_of_val_eq; simpa using h.index
  obtain ⟨empty',source',prepare⟩ := prepare_append3 master laneId bump tree.next_leaf_index tree.root leaf
    tree.frontier nonzero laneRange (by rw [h.index]; norm_num) leafCanonical h.frontier
  have same : empty' = empty := Result.ok_injective (source'.symm.trans source)
  subst same
  obtain ⟨append,nextImage,prepared,leafIndex,sequence,rootOk⟩ := prepare h.shape
  have treeEta : tree = ⟨tree.next_leaf_index,tree.root,tree.frontier⟩ := rfl
  refine ⟨empty',tree,append,nextImage,source,canonical,chain,indexEq,h.root,h.frontier,h.shape,h.valid,?_,?_,?_,
    ?_,?_,?_,rootOk⟩
  · exact lane_encode3 master laneId bump tree empty' nonzero laneRange (by rw [h.index]; norm_num) h.valid
  · exact lane_decode3 row master laneId bump tree empty' nonzero laneRange (by rw [h.index]; norm_num)
      h.root h.frontier h.valid
  · rw [lane_counter30,indexEq]; exact counter_255_30
  · rw [treeEta]; exact prepared
  · rw [leafIndex,indexEq]
  · rw [sequence,h.index]

#print axioms valid_at30
#print axioms lane_counter30
#print axioms counter_255_30
#print axioms rollover_lane_targets30
end AspisRefine.PoolHash30
end
