# Exact consumer propositions and domains

Definitions are reproduced without changing their statements. Names retain their source namespaces. The three SDK-bearing deposit parser goals are outside this inventory.

## `WithdrawalPublic18`

`docs/research/future-version/lean/refine/AspisWithdrawComputationGoals18.lean:25`.

```lean
abbrev WithdrawalPublic18 := aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1
abbrev Request18 := aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1
abbrev Checkpoint18 := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1
abbrev TerminalResult18 := aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1
```

## `Request18`

`docs/research/future-version/lean/refine/AspisWithdrawComputationGoals18.lean:26`.

```lean
abbrev Request18 := aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1
abbrev Checkpoint18 := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1
abbrev TerminalResult18 := aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1
```

## `Checkpoint18`

`docs/research/future-version/lean/refine/AspisWithdrawComputationGoals18.lean:27`.

```lean
abbrev Checkpoint18 := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1
abbrev TerminalResult18 := aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1
```

## `TerminalResult18`

`docs/research/future-version/lean/refine/AspisWithdrawComputationGoals18.lean:28`.

```lean
abbrev TerminalResult18 := aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1
```

## `NonzeroBytes18`

`docs/research/future-version/lean/refine/AspisWithdrawComputationGoals18.lean:30`.

```lean
def NonzeroBytes18 (b : Array U8 32#usize) : Prop := b.val ≠ List.replicate 32 (0#u8)
```

## `PublicDomain18`

`docs/research/future-version/lean/refine/AspisWithdrawComputationGoals18.lean:33`.

```lean
def PublicDomain18 (p : WithdrawalPublic18) : Prop :=
  NonzeroBytes18 p.pool ∧ NonzeroBytes18 p.deployment_domain ∧
  NonzeroBytes18 p.destination_token_account ∧ p.asset_id.val < 2147483647 ∧
  CanonicalWords11 p.anchor_root ∧ CanonicalWords11 p.nullifier ∧
  CanonicalWords11 p.change_commitment ∧ 0 < p.amount.val ∧ p.amount.val < 1073741824
```

## `HintSplitGoal18`

`docs/research/future-version/lean/refine/AspisWithdrawComputationGoals18.lean:51`.

```lean
def HintSplitGoal18 : Prop :=
  ∀ (request : Array U8 320#usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1),
    ∃ wire : Slice U8,
      wire.val = request.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
      pair_forest.split_pair_forest_terminal_bump_hints_v1 wire = .ok (.Ok (Array.to_slice request,hints))
```

## `CheckpointCodecGoal18`

`docs/research/future-version/lean/refine/AspisWithdrawComputationGoals18.lean:58`.

```lean
def CheckpointCodecGoal18 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ c : Checkpoint18, NonzeroBytes18 c.master → NonzeroBytes18 c.deployment_domain →
    CanonicalWords11 c.global_root → (∀ n ∈ c.lane_sequences.val, n.val ≤ 1048576) →
    ∃ bytes : Array U8 192#usize,
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 c = .ok (.Ok bytes) ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1
        (Array.to_slice bytes) = .ok (.Ok c)
```

## `TerminalResultCodecGoal18`

`docs/research/future-version/lean/refine/AspisWithdrawComputationGoals18.lean:69`.

```lean
def TerminalResultCodecGoal18 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (result : TerminalResult18) (bytes : Array U8 792#usize),
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result = .ok (.Ok bytes) →
    aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
      (Array.to_slice bytes) = .ok (.Ok result)
```

## `MarkerEncodingGoal18`

`docs/research/future-version/lean/refine/AspisWithdrawComputationGoals18.lean:77`.

```lean
def MarkerEncodingGoal18 : Prop :=
  ∀ marker : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1,
    aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker marker = .ok (.Ok ()) →
    ∃ bytes : Array U8 208#usize,
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker marker = .ok (.Ok bytes)
```

## `MarkerPackGoal18`

`docs/research/future-version/lean/refine/AspisWithdrawComputationGoals18.lean:84`.

```lean
def MarkerPackGoal18 : Prop :=
  ∀ digest : Array U8 32#usize, ∃ seed : Array U8 32#usize,
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧
    ∀ x ∈ seed.val, x.val < 128
```

## `WithdrawalRequestBoundedGoal18`

`docs/research/future-version/lean/refine/AspisWithdrawComputationCorrection18.lean:26`.

```lean
def WithdrawalRequestBoundedGoal18 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (profile release program : Array U8 32#usize) (p : WithdrawalPublic18),
  NonzeroBytes18 profile → NonzeroBytes18 release → NonzeroBytes18 program → PublicDomain18 p → p.anchor_sequence.val ≤ 1048576 →
  let request : Request18 := ⟨profile,release,program,.Withdrawal p⟩
  ∃ bytes : Array U8 320#usize,
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 request = .ok (.Ok bytes) ∧
    aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
      (Array.to_slice bytes) = .ok (.Ok request)
```

## `NextLaneRowGoal18`

`docs/research/future-version/lean/refine/AspisWithdrawComputationCorrection18.lean:36`.

```lean
def NextLaneRowGoal18 : Prop :=
  AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18 →
  ∀ (lane : Lane12) (result : TerminalResult18) (empty : EmptyRoots12),
    empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty →
    lane.tree.next_leaf_index.val < 1048576 →
    result.verified_afterstate.next_pair_index.val = lane.tree.next_leaf_index.val + 1 →
    FrontierShape12 result.verified_afterstate.next_pair_index result.verified_afterstate.next_frontier empty →
    ∃ next : Lane12, pair_forest.next_pair_forest_lane_v1 lane result = .ok (.Ok next) ∧
      next.master = lane.master ∧ next.bump = lane.bump ∧ next.lane_id = lane.lane_id ∧
      next.tree.next_leaf_index = result.verified_afterstate.next_pair_index ∧
      next.tree.root = result.verified_afterstate.next_root ∧
      next.tree.frontier = result.verified_afterstate.next_frontier
```

## `InvariantFrontierGoal19`

`docs/research/future-version/lean/refine/AspisWithdrawLane19.lean:19`.

```lean
def InvariantFrontierGoal19 : Prop :=
  ∀ (tree : Tree12) (empty : EmptyRoots12),
    empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty →
    CanonicalNodes12 tree.frontier → FrontierShape12 tree.next_leaf_index tree.frontier empty →
    pair_forest.decode_lane_bytes_from_program_invariant_v1_loop
      (Array.to_slice (treeImage3 tree)) tree.next_leaf_index
      (Array.repeat 20#usize (Array.repeat 8#usize aspis_core.field.M31.ZERO)) 0#u8 0#usize =
      .ok (tree.frontier,0#u8)
```

## `RegistryValue21`

`docs/research/future-version/lean/refine/AspisWithdrawRegistry21.lean:13`.

```lean
abbrev RegistryValue21 := aspis_statement.pool_v1.verifier_registry.VerifierRegistryV1
abbrev EntryValue21 := aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV1
```

## `EntryValue21`

`docs/research/future-version/lean/refine/AspisWithdrawRegistry21.lean:14`.

```lean
abbrev EntryValue21 := aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV1
```

## `Registry21`

`docs/research/future-version/lean/refine/AspisWithdrawRegistry21.lean:16`.

```lean
def Registry21 (master authority binding : Array U8 32#usize) (bump : U8) : RegistryValue21 :=
  ⟨0#u8,bump,master,authority,binding,0#u64,0#u64⟩
def RegistryEntry21 (master verifier profile release binding : Array U8 32#usize) (bump : U8) : EntryValue21 :=
  ⟨.Active,1#u8,bump,master,verifier,profile,release,0#u64,core.num.U64.MAX,binding⟩
```

## `RegistryEntry21`

`docs/research/future-version/lean/refine/AspisWithdrawRegistry21.lean:18`.

```lean
def RegistryEntry21 (master verifier profile release binding : Array U8 32#usize) (bump : U8) : EntryValue21 :=
  ⟨.Active,1#u8,bump,master,verifier,profile,release,0#u64,core.num.U64.MAX,binding⟩
```

## `RegistryImagesGoal21`

`docs/research/future-version/lean/refine/AspisWithdrawRegistry21.lean:23`.

```lean
def RegistryImagesGoal21 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (master verifier authority binding profile release : Array U8 32#usize) (rb eb : U8),
    (∀ b ∈ [master,verifier,authority,binding,profile,release], NonzeroBytes18 b) →
    ∃ (ri : Array U8 128#usize) (ei : Array U8 192#usize),
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 (Array.to_slice ri) =
        .ok (.Ok (Registry21 master authority binding rb)) ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice ei) =
        .ok (.Ok (RegistryEntry21 master verifier profile release binding eb))
```

## `ResultEncodingGoal18`

`docs/research/future-version/lean/refine/AspisWithdrawEncodingGoals18.lean:11`.

```lean
def ResultEncodingGoal18 : Prop :=
  ∀ result : TerminalResult18,
    aspis_statement.pool_v1.pair_forest_terminal.validate_result result = .ok (.Ok ()) →
    ∃ bytes : Array U8 792#usize,
      aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result = .ok (.Ok bytes)
```

## `AuthenticatedLanePositiveGoal22`

`docs/research/future-version/lean/refine/AspisWithdrawEncodingCorrection22.lean:104`.

```lean
def AuthenticatedLanePositiveGoal22 : Prop :=
  ∀ (lane : Lane12) (empty : EmptyRoots12),
    empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty →
    NonzeroBytes18 lane.master → lane.lane_id.val < 8 →
    0 < lane.tree.next_leaf_index.val → lane.tree.next_leaf_index.val ≤ 1048576 →
    CanonicalWords11 lane.tree.root → CanonicalNodes12 lane.tree.frontier →
    FrontierShape12 lane.tree.next_leaf_index lane.tree.frontier empty →
    ∃ bytes : Array U8 768#usize,
      pair_forest.encode_lane_from_authenticated_result_v1 lane = .ok (.Ok bytes)
```

## `EmptyFrontier22`

`docs/research/future-version/lean/refine/AspisWithdrawContinuationGoals22.lean:15`.

```lean
def EmptyFrontier22 (empty : EmptyRoots12) : Frontier12 :=
  Array.make 20#usize (empty.val.take 20) (by simp)
```

## `ResultValue22`

`docs/research/future-version/lean/refine/AspisWithdrawContinuationGoals22.lean:18`.

```lean
def ResultValue22 (master lane : Array U8 32#usize) (output : U8) (empty : EmptyRoots12) : TerminalResult18 :=
  ⟨.Withdrawal,master,lane,output,ZeroDigest11,⟨2#u64,ZeroDigest11,EmptyFrontier22 empty⟩⟩
```

## `Common22`

`docs/research/future-version/lean/refine/AspisWithdrawContinuationGoals22.lean:21`.

```lean
def Common22 (master checkpoint lane deployment : Array U8 32#usize) (old : Lane12)
    (output : U8) (result : TerminalResult18) :
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalCommonV1 :=
  ⟨master,checkpoint,lane,output,1#u64,ZeroDigest11,
    ⟨⟨master,deployment,old.tree.next_leaf_index,old.tree.next_leaf_index,old.tree.root,old.tree.frontier⟩,
      result.verified_afterstate⟩⟩
```

## `WithdrawalResultValidationGoal22`

`docs/research/future-version/lean/refine/AspisWithdrawContinuationGoals22.lean:31`.

```lean
def WithdrawalResultValidationGoal22 : Prop :=
  AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18 →
  ∀ (master checkpoint lane deployment destination : Array U8 32#usize)
    (old : Lane12) (output : U8) (empty : EmptyRoots12),
  (∀ b ∈ [master,checkpoint,lane,deployment,destination], NonzeroBytes18 b) →
  old.tree.next_leaf_index = 1#u64 → CanonicalWords11 old.tree.root → CanonicalNodes12 old.tree.frontier →
  aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok output) →
  empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty → CanonicalNodes12 empty →
  let result := ResultValue22 master lane output empty
  aspis_statement.pool_v1.pair_forest_terminal.validate_result result = .ok (.Ok ()) ∧
  aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
    (.Withdrawal (Common22 master checkpoint lane deployment old output result)
      (WithdrawalValue19 master deployment destination)) result = .ok (.Ok ())
```

## `WithdrawalWireTagGoal22`

`docs/research/future-version/lean/refine/AspisWithdrawContinuationGoals22.lean:46`.

```lean
def WithdrawalWireTagGoal22 : Prop :=
  ∀ (request : Request18) (pub : WithdrawalPublic18) (bytes : Array U8 320#usize),
    request.public = .Withdrawal pub →
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 request = .ok (.Ok bytes) →
    bytes.val[5]? = some (2#u8)
```

## `ClosedValues22c`

`docs/research/future-version/lean/refine/AspisWithdrawCoherentValues22.lean:17`.

```lean
def ClosedValues22c : Prop :=
  WithdrawalResultValidationGoal22 ∧ NextLaneRowGoal18 ∧ AuthenticatedLanePositiveGoal22 ∧
    ResultEncodingGoal18 ∧ TerminalResultCodecGoal18
```

## `Closed22c`

`docs/research/future-version/lean/refine/AspisWithdrawCoherentValues22.lean:21`.

```lean
def Closed22c : Prop :=
  ClosedLoad19 ∧ ClosedMarker21 ∧ RegistryImagesGoal21 ∧ ClosedValues22c ∧ WithdrawalWireTagGoal22
```

## `ClosedLoad19`

`docs/research/future-version/lean/refine/AspisWithdrawLoad19.lean:27`.

```lean
def ClosedLoad19 : Prop :=
  WithdrawalRequestBoundedGoal18 ∧ HintSplitGoal18 ∧ CheckpointCodecGoal18 ∧ InvariantFrontierGoal19
```

## `ClosedMarker21`

`docs/research/future-version/lean/refine/AspisWithdrawMarkerValue21.lean:35`.

```lean
def ClosedMarker21 : Prop := MarkerEncodingGoal18 ∧ MarkerPackGoal18
```

## `WithdrawalValue19`

`docs/research/future-version/lean/refine/AspisWithdrawCheckpoint19.lean:65`.

```lean
def WithdrawalValue19 (master deployment destination : Array U8 32#usize) : WithdrawalPublic18 :=
  ⟨master,deployment,1#u64,ZeroDigest11,ZeroDigest11,1#u32,1#u32,destination,ZeroDigest11⟩
```

## `Digest12`

`docs/research/future-version/lean/refine/AspisDepositClosedGoals12.lean:12`.

```lean
abbrev Digest12 := Array aspis_core.field.M31 8#usize
abbrev Frontier12 := Array Digest12 20#usize
abbrev EmptyRoots12 := Array Digest12 21#usize
abbrev Tree12 := aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1
abbrev Lane12 := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
```

## `Frontier12`

`docs/research/future-version/lean/refine/AspisDepositClosedGoals12.lean:13`.

```lean
abbrev Frontier12 := Array Digest12 20#usize
abbrev EmptyRoots12 := Array Digest12 21#usize
abbrev Tree12 := aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1
abbrev Lane12 := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
```

## `EmptyRoots12`

`docs/research/future-version/lean/refine/AspisDepositClosedGoals12.lean:14`.

```lean
abbrev EmptyRoots12 := Array Digest12 21#usize
abbrev Tree12 := aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1
abbrev Lane12 := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
```

## `Tree12`

`docs/research/future-version/lean/refine/AspisDepositClosedGoals12.lean:15`.

```lean
abbrev Tree12 := aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1
abbrev Lane12 := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
```

## `Lane12`

`docs/research/future-version/lean/refine/AspisDepositClosedGoals12.lean:16`.

```lean
abbrev Lane12 := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
```

## `CanonicalNodes12`

`docs/research/future-version/lean/refine/AspisDepositClosedGoals12.lean:18`.

```lean
def CanonicalNodes12 {N : Usize} (nodes : Array Digest12 N) : Prop :=
  ∀ node ∈ nodes.val, CanonicalWords11 node
```

## `FrontierShape12`

`docs/research/future-version/lean/refine/AspisDepositClosedGoals12.lean:23`.

```lean
def FrontierShape12 (n : U64) (frontier : Frontier12) (empty : EmptyRoots12) : Prop :=
  ∀ i : Fin 20, (n.val / 2^i.val) % 2 = 0 → frontier.val[i.val]? = empty.val[i.val]?
```

## `CanonicalWords11`

`lean/refine/AspisDepositLoadFrontier11.lean:12`.

```lean
def CanonicalWords11 {N : Usize} (xs : Array aspis_core.field.M31 N) : Prop :=
  ∀ x ∈ xs.val, x.val < 2147483647
```

## `ZeroDigest11`

`lean/refine/AspisDepositLoadFrontier11.lean:23`.

```lean
def ZeroDigest11 : Array aspis_core.field.M31 8#usize :=
  Array.repeat 8#usize (0#u32)
```

## Adopted row statements

These are existing row definitions, retained as explicit hypotheses.

`lean/refine/contracts/CoreArraySliceOps_poolSliceArrayNe.lean`; resolved inside `namespace AspisX2`.

```lean
def _root_.AspisContracts.CoreArraySliceOps.poolSliceArrayNe : Prop :=
  ∀ {n : Usize} (s : Slice U8) (a : Array U8 n),
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s a =
      .ok (decide (s.val ≠ a.val))
```

`lean/refine/contracts/CoreOptionResultCombinators_poolOptionU64Eq18.lean`; resolved inside `namespace AspisX2`.

```lean
def _root_.AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18 : Prop :=
  ∀ x y : Option U64,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 x y =
      .ok (decide (x = y))
```
