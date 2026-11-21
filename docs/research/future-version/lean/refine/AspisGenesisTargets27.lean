import AspisPoolHashClosed3

/-! Round 27. Computation targets of the genesis deposit (lane at index 0).
Reuses POOL-HASH rounds 2 and 3 (fixed empty-root table, reconstruction,
lane codec, prepare_append3). No hash or tree level is evaluated. New here:
the index-0 lane (validation, encoding, decoding) and its first-leaf append
through the unchanged PrepareAppendGoal12. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash27
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.incremental_merkle
open aspis_statement.pool_v1.pair_forest_accounts
attribute [local irreducible] treeImage3

/-- The empty frontier of a fresh lane: the first twenty empty roots. -/
def emptyFrontier27 (empty : EmptyRoots12) : Frontier12 :=
  Array.make 20#usize (empty.val.take 20) (by simp)

/-- The root of an empty tree: the table entry at the tree depth. -/
def emptyTop27 (empty : EmptyRoots12) : Digest12 := empty.val.getD 20 (Array.repeat 8#usize (0#u32))

/-- The lane tree before the first deposit: index 0, root = table entry 20. -/
def GenesisTree27 (empty : EmptyRoots12) : Tree12 := ⟨0#u64, emptyTop27 empty, emptyFrontier27 empty⟩

theorem emptyFrontier_shape27 (empty : EmptyRoots12) : FrontierShape12 (0#u64) (emptyFrontier27 empty) empty := by
  intro i _
  simp [emptyFrontier27,show i.val < 20 from i.isLt]

theorem emptyFrontier_canonical27 (empty : EmptyRoots12) (ec : CanonicalNodes12 empty) :
    CanonicalNodes12 (emptyFrontier27 empty) := by
  intro x hx
  have member : x ∈ empty.val.take 20 := by simpa only [emptyFrontier27,Array.make_val] using hx
  exact ec x (List.mem_of_mem_take member)

theorem emptyTop_eq27 (empty : EmptyRoots12) :
    Array.index_usize empty aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH = .ok (emptyTop27 empty) := by
  have b : (20#usize).val < empty.val.length := by simp [empty.length_eq]
  unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
  obtain ⟨_,fi,rfl⟩ := spec_result (Array.index_usize_spec empty (20#usize) (by simpa using b))
  simp only [emptyTop27,fi]
  rw [List.getD_eq_getElem?_getD]
  simp [List.getElem?_eq_getElem b]

theorem emptyTop_canonical27 (empty : EmptyRoots12) (ec : CanonicalNodes12 empty) :
    CanonicalWords11 (emptyTop27 empty) := by
  have b : 20 < empty.val.length := by simp [empty.length_eq]
  apply ec
  simp only [emptyTop27]
  rw [List.getD_eq_getElem?_getD]
  simp only [Option.getD_some, List.getElem?_eq_getElem b]
  exact List.getElem_mem b

/-- The index-0 tree validates: the frontier is the empty frontier and the
root is the table entry at the tree depth. -/
theorem genesis_valid27 (empty : EmptyRoots12) :
    IncrementalMerkleTreeV1.validate_with_empty_roots (GenesisTree27 empty) empty = .ok (.Ok ()) := by
  obtain ⟨capacity,cap,value⟩ := spec_result capacity3
  unfold IncrementalMerkleTreeV1.validate_with_empty_roots
  have nr : ¬(0#u64) > capacity := by scalar_tac
  simp only [GenesisTree27,cap,bind_ok,nr,ite_false,validate_shape3 (0#u64) (emptyFrontier27 empty) empty (emptyFrontier_shape27 empty),
    ite_true,emptyTop_eq27,field_array_ne_self3,Bool.false_eq_true]


/-- The counter word of an index-0 lane image is eight zero bytes. -/
theorem genesis_counter27 (master : Array U8 32#usize) (laneId bump : U8) (empty : EmptyRoots12) :
    ((laneBytes3 master laneId bump (GenesisTree27 empty)).val.drop 88).take 8 = List.replicate 8 (0#u8) := by
  obtain ⟨_,_,_,_,_,word,_⟩ := tree_parts3 (GenesisTree27 empty)
  have raw : ((treeImage3 (GenesisTree27 empty)).val.drop 8).take 8 =
      (core.num.U64.to_le_bytes (GenesisTree27 empty).next_leaf_index).val := by
    simpa only [rangeSlice2,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
      Array.to_slice,Slice.length,Slice.from_val,UScalar.le_equiv,UScalar.ofNatCore_val_eq,
      Array.length_eq,show (8:Nat) ≤ 16 from by decide,show (16:Nat) ≤ 688 from by decide,
      and_self,ite_true,List.slice,Result.ok.injEq,Slice.eq_iff] using word
  have zero : (core.num.U64.to_le_bytes (0#u64)).val = List.replicate 8 (0#u8) := by
    simp [core.num.U64.to_le_bytes,BitVec.toLEBytes]
    decide
  have zero' : (core.num.U64.to_le_bytes (GenesisTree27 empty).next_leaf_index).val = List.replicate 8 (0#u8) := zero
  simp [-List.reduceReplicate,laneBytes3,List.drop_append,List.take_append,raw,zero']

/-- The genesis lane at index 0: its image encodes and decodes; the first
append through the unchanged prepare target yields leaf index 0, sequence 1
and a canonical root. Every byte is an emitted-encoder result. -/
theorem genesis_lane_targets27 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (master : Array U8 32#usize) (laneId bump : U8) (leaf : Digest12)
    (nonzero : master.val ≠ List.replicate 32 (0#u8)) (laneRange : laneId.val < 8)
    (leafCanonical : CanonicalWords11 leaf) :
    ∃ (empty : EmptyRoots12) (append : AppendOneV1) (nextImage : Array U8 768#usize),
      empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty ∧ CanonicalNodes12 empty ∧
      EmptyChain3 empty ∧
      CanonicalWords11 (GenesisTree27 empty).root ∧
      encode_pool_v1_pair_forest_lane_state_v1 ⟨bump,master,laneId,GenesisTree27 empty⟩ empty =
        .ok (.Ok (laneBytes3 master laneId bump (GenesisTree27 empty))) ∧
      decode_pool_v1_pair_forest_lane_state_v1 (Array.to_slice (laneBytes3 master laneId bump (GenesisTree27 empty))) empty =
        .ok (.Ok ⟨bump,master,laneId,GenesisTree27 empty⟩) ∧
      ((laneBytes3 master laneId bump (GenesisTree27 empty)).val.drop 88).take 8 = List.replicate 8 (0#u8) ∧
      pair_forest.prepare_deposit_append_v1 ⟨bump,master,laneId,GenesisTree27 empty⟩ laneId leaf =
        .ok (.Ok (append,nextImage)) ∧
      append.leaf_index = 0#u64 ∧ append.root_sequence.val = 1 ∧ CanonicalWords11 append.root := by
  obtain ⟨empty,source,canonical,chain⟩ := fixed_pair_empty_chain3
  have valid := genesis_valid27 empty
  have rootCanonical := emptyTop_canonical27 empty canonical
  have frontierCanonical := emptyFrontier_canonical27 empty canonical
  obtain ⟨empty',source',prepare⟩ := prepare_append3 master laneId bump (0#u64) (emptyTop27 empty) leaf
    (emptyFrontier27 empty) nonzero laneRange (by scalar_tac) leafCanonical frontierCanonical
  have same : empty' = empty := Result.ok_injective (source'.symm.trans source)
  subst same
  obtain ⟨append,nextImage,prepared,leafIndex,sequence,rootOk⟩ := prepare (emptyFrontier_shape27 empty')
  refine ⟨empty',append,nextImage,source,canonical,chain,rootCanonical,?_,?_,genesis_counter27 master laneId bump empty',
    prepared,leafIndex,?_,rootOk⟩
  · exact lane_encode3 master laneId bump (GenesisTree27 empty') empty' nonzero laneRange
      (by simp [GenesisTree27]) valid
  · exact lane_decode3 row master laneId bump (GenesisTree27 empty') empty' nonzero laneRange
      (by simp [GenesisTree27]) rootCanonical frontierCanonical valid
  · simpa using sequence

#print axioms genesis_valid27
#print axioms genesis_counter27
#print axioms genesis_lane_targets27
end AspisRefine.PoolHash27
end
