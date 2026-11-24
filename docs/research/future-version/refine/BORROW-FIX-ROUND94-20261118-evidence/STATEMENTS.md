## docs/research/future-version/lean/refine/AspisCheckpointMasterImage94.lean

```lean
theorem checkpoint_master_image94
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (lanes : Array LaneState59 8#usize) (root : Digest12) (cbump : U8)
    (plan : PoolV1PairForestCheckpointPlanV1) (mi : Array U8 384#usize)
    (asset : id.asset_id = 1#u32)
    (hp : plan_pool_v1_pair_forest_checkpoint_v1 (masterValue3 id registry authority binding bump) lanes root cbump = .ok (.Ok plan))
    (hm : encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi)) :
    ∃ laneSeq : Array U64 8#usize,
      (∀ i : Fin 8, laneSeq.val[i.val]'(by simp) = (lanes.val[i.val]'(by simp)).tree.next_leaf_index) ∧
      encode_pool_v1_pair_forest_master_v1
        (MasterValue60 id.pool id.asset_mint id.token_program id.deployment_domain registry authority binding 1#u32 bump 1#u64 laneSeq) = .ok (.Ok mi)
```

## docs/research/future-version/lean/refine/AspisCheckpointImage94.lean

```lean
theorem checkpoint_image94
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (lanes : Array LaneState59 8#usize) (root : Digest12) (cbump : U8)
    (plan : PoolV1PairForestCheckpointPlanV1) (ci : Array U8 192#usize)
    (hp : plan_pool_v1_pair_forest_checkpoint_v1 (masterValue3 id registry authority binding bump) lanes root cbump = .ok (.Ok plan))
    (hc : encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok ci)) :
    ∃ laneSeq : Array U64 8#usize,
      (∀ i : Fin 8, laneSeq.val[i.val]'(by simp) = (lanes.val[i.val]'(by simp)).tree.next_leaf_index) ∧
      encode_pool_v1_pair_forest_checkpoint_v1
        (Stored59 root id.pool id.deployment_domain cbump 0#u64 laneSeq) = .ok (.Ok ci)
```

## docs/research/future-version/lean/refine/AspisCheckpointSelectedLane94.lean

```lean
theorem checkpoint_selected_lane94
    (master : Array U8 32#usize) (b : Fin 8 → U8) (t : Fin 8 → Tree12)
    (lanes : Array LaneState59 8#usize)
    (decoded : lanes.val = [⟨b 0,master,0#u8,t 0⟩,⟨b 1,master,1#u8,t 1⟩,
      ⟨b 2,master,2#u8,t 2⟩,⟨b 3,master,3#u8,t 3⟩,
      ⟨b 4,master,4#u8,t 4⟩,⟨b 5,master,5#u8,t 5⟩,
      ⟨b 6,master,6#u8,t 6⟩,⟨b 7,master,7#u8,t 7⟩]) :
    ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).tree.root = (t i).root
```

## docs/research/future-version/lean/refine/AspisCheckpointLeafPath94.lean

```lean
theorem checkpoint_leaf_path94
    (master : Array U8 32#usize) (b : Fin 8 → U8) (t : Fin 8 → Tree12)
    (lanes : Array LaneState59 8#usize)
    (decoded : lanes.val = [⟨b 0,master,0#u8,t 0⟩,⟨b 1,master,1#u8,t 1⟩,
      ⟨b 2,master,2#u8,t 2⟩,⟨b 3,master,3#u8,t 3⟩,
      ⟨b 4,master,4#u8,t 4⟩,⟨b 5,master,5#u8,t 5⟩,
      ⟨b 6,master,6#u8,t 6⟩,⟨b 7,master,7#u8,t 7⟩])
    (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12)
    (lc : CanonicalWords11 leaf) (fc : CanonicalNodes12 frontier) (ec : CanonicalNodes12 empty)
    (lane : Fin 8) (append : AppendOneV1)
    (app : IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots ⟨1#u64,oldRoot,frontier⟩ leaf empty = .ok (.Ok (t lane,append)))
    (G : Digest12) (hG : Global57 (fun i => (lanes.val[i.val]'(by simp)).tree.root) G) :
    (t lane).next_leaf_index = 2#u64 ∧
    ∃ c, aspis_statement.pool_v1.format.pool_v1_tree_parent (frontier.val[0]'(by simp)) leaf = .ok c ∧
      Climb56 empty 1 c (t lane).root ∧ LanePath57 lane.val (t lane).root G
```
