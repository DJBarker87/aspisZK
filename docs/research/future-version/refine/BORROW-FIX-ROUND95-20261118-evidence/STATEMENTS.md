# Full statements

```lean
theorem checkpoint_master_image95
    (mv : PoolV1PairForestMasterV1) (lanes : Array LaneState59 8#usize)
    (G : AspisRefine.BorrowFix12.Digest12) (bump : U8)
    (plan : PoolV1PairForestCheckpointPlanV1)
    (hp : plan_pool_v1_pair_forest_checkpoint_v1 mv lanes G bump = .ok (.Ok plan))
    (mint tokenBytes registry authority binding : Array U8 32#usize)
    (hmint : mv.identity.asset_mint = mint) (htok : mv.identity.token_program = tokenBytes)
    (hasset : mv.identity.asset_id = 1#u32)
    (hpol : mv.verifier_policy = ⟨0#u8,registry,authority,binding⟩)
    (hmask : mv.initialized_lane_mask = 255#u8)
    (mi wi : Array U8 384#usize)
    (plannedEncode : encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi)) :
    ∃ laneSeq nx, U64.checked_add mv.next_checkpoint_sequence 1#u64 = some nx ∧
      (∀ i : Fin 8, laneSeq.val[i.val]'(by simp) = (lanes.val[i.val]'(by simp)).tree.next_leaf_index) ∧
      (encode_pool_v1_pair_forest_master_v1
        (MasterValue60 mv.identity.pool mint tokenBytes mv.identity.deployment_domain registry authority binding 1#u32 mv.bump nx laneSeq) = .ok (.Ok wi) → wi = mi)
```

```lean
theorem checkpoint_image95
    (mv : PoolV1PairForestMasterV1) (lanes : Array LaneState59 8#usize)
    (G : AspisRefine.BorrowFix12.Digest12) (bump : U8)
    (plan : PoolV1PairForestCheckpointPlanV1)
    (hp : plan_pool_v1_pair_forest_checkpoint_v1 mv lanes G bump = .ok (.Ok plan))
    (first : mv.next_checkpoint_sequence = 0#u64)
    (ci wi : Array U8 192#usize)
    (plannedEncode : encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok ci)) :
    ∃ laneSeq, (∀ i : Fin 8, laneSeq.val[i.val]'(by simp) = (lanes.val[i.val]'(by simp)).tree.next_leaf_index) ∧
      (encode_pool_v1_pair_forest_checkpoint_v1
        (CheckpointValue60 0#u64 laneSeq G mv.identity.pool mv.identity.deployment_domain bump) = .ok (.Ok wi) → wi = ci)
```

```lean
theorem checkpoint_lane_root95
    (masterBytes : Array U8 32#usize) (b0 b1 b2 b3 b4 b5 b6 b7 : U8)
    (t0 t1 t2 t3 t4 t5 t6 t7 : Tree12)
    (lanes : Array LaneState59 8#usize)
    (decoded : lanes.val = [⟨b0,masterBytes,0#u8,t0⟩,⟨b1,masterBytes,1#u8,t1⟩,
      ⟨b2,masterBytes,2#u8,t2⟩,⟨b3,masterBytes,3#u8,t3⟩,
      ⟨b4,masterBytes,4#u8,t4⟩,⟨b5,masterBytes,5#u8,t5⟩,
      ⟨b6,masterBytes,6#u8,t6⟩,⟨b7,masterBytes,7#u8,t7⟩])
    (i : Fin 8) :
    (lanes.val[i.val]'(by simp)).tree.root =
      ([t0,t1,t2,t3,t4,t5,t6,t7][i.val]'(by simp)).root
```

```lean
theorem checkpoint_anchor95
    (mv : PoolV1PairForestMasterV1) (lanes : Array LaneState59 8#usize)
    (G : Digest12) (bump : U8) (plan : PoolV1PairForestCheckpointPlanV1)
    (hp : plan_pool_v1_pair_forest_checkpoint_v1 mv lanes G bump = .ok (.Ok plan))
    (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12)
    (lc : CanonicalWords11 leaf) (fc : CanonicalNodes12 frontier) (ec : CanonicalNodes12 empty)
    (next : Tree12) (append : AppendOneV1)
    (app : IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots ⟨1#u64,oldRoot,frontier⟩ leaf empty = .ok (.Ok (next,append)))
    (global : Global57 (fun i => (lanes.val[i.val]'(by simp)).tree.root) G)
    (lane : Fin 8) (selected : (lanes.val[lane.val]'(by simp)).tree.root = next.root)
    (nul chg : Digest12) (master deployment destination : Array U8 32#usize) :
    plan.checkpoint.global_root = G ∧
    (WithdrawalValue60 mv.next_checkpoint_sequence G nul chg master deployment destination).anchor_root = G ∧
    next.next_leaf_index = 2#u64 ∧
    ∃ c, aspis_statement.pool_v1.format.pool_v1_tree_parent (frontier.val[0]'(by simp)) leaf = .ok c ∧
      Climb56 empty 1 c next.root ∧ LanePath57 lane.val next.root G
```

