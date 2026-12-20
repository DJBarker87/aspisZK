import E2EPortHG1MorningMerkleAppendPrefix

/-! Retain the completed source append and lane validation charges in
AS8D deposit preparation. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.DepositPreparePrefix

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisE2E.PoolCostF AspisE2E.PortH.G1.CheckpointPrefix.Retained
open AspisE2E.PortH.G1.MerkleAppendPrefix

private abbrev Digest := Array aspis_core.field.M31 8#usize
private abbrev EmptyRoots := Array Digest 21#usize
private abbrev Tree := aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1
private abbrev TreeError := aspis_statement.pool_v1.incremental_merkle.PoolV1TreeError
private abbrev Lane := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
private abbrev LaneError := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1
private abbrev Append := aspis_statement.pool_v1.incremental_merkle.AppendOneV1
private abbrev ProgramError := solana_program_error.ProgramError
private abbrev Prepared := core.result.Result (Append × Array U8 768#usize) ProgramError

private theorem rebuild_agrees (self : Tree) (empty : EmptyRoots) :
    Agrees 20 (reportReconstructFrom self empty 0#usize)
      (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root self empty)
      (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root self empty) :=
  reportReconstructFrom_agrees self empty 0#usize

private theorem rebuild_total (self : Tree) (empty : EmptyRoots) :
    Total (reportReconstructFrom self empty 0#usize) :=
  reportReconstructFrom_total self empty 0#usize

private def validate {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (self : Tree) (empty : EmptyRoots)
    (rebuild : Tree → EmptyRoots → M (core.result.Result Digest TreeError)) : M (core.result.Result Unit TreeError) := do
  let i ← aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY
  if self.next_leaf_index > i
  then
    pure (core.result.Result.Err
      aspis_statement.pool_v1.incremental_merkle.PoolV1TreeError.IndexOutOfRange)
  else
    let canonical ←
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots_loop
        self.next_leaf_index self.frontier empty true 0#usize
    if canonical
    then
      if self.next_leaf_index = 0#u64
      then
        let a ←
          Array.index_usize empty
            aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
        let b ←
          core.array.equality.PartialEqArray.ne
            aspis_core.field.M31.Insts.CoreCmpPartialEqM31 self.root a
        if b
        then
          pure (core.result.Result.Err
            aspis_statement.pool_v1.incremental_merkle.PoolV1TreeError.RootMismatch)
        else pure (core.result.Result.Ok ())
      else
        if self.next_leaf_index < i
        then
          let r ←
            rebuild
              self empty
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let b ←
              core.array.equality.PartialEqArray.ne
                aspis_core.field.M31.Insts.CoreCmpPartialEqM31 val self.root
            if b
            then
              pure (core.result.Result.Err
                aspis_statement.pool_v1.incremental_merkle.PoolV1TreeError.RootMismatch)
            else pure (core.result.Result.Ok ())
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame
              aspis_statement.pool_v1.incremental_merkle.PoolV1TreeError)
              residual
        else pure (core.result.Result.Ok ())
    else
      pure (core.result.Result.Err
        aspis_statement.pool_v1.incremental_merkle.PoolV1TreeError.NonCanonicalFrontier)

def reportValidate (self : Tree) (empty : EmptyRoots) : Prefix (core.result.Result Unit TreeError) :=
  validate self empty
    (fun self empty => reportReconstructFrom self empty 0#usize)

theorem reportValidate_agrees (self : Tree) (empty : EmptyRoots) :
    Agrees 20 (reportValidate self empty)
      (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots self empty)
      (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots self empty) := by
  change Agrees 20 (reportValidate self empty)
    (validate self empty
      C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root)
    (validate self empty
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root)
  unfold reportValidate validate
  repeat' first
    | apply agrees_lift
    | apply agrees_pure
    | apply agrees_lift_bind
    | refine agrees_bind (u := 20) (v := 0) (rebuild_agrees _ _) ?_ (by omega)
    | dsimp only
    | split
    | intro _

theorem reportValidate_total (self : Tree) (empty : EmptyRoots) :
    Total (reportValidate self empty) := by
  unfold reportValidate validate
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply rebuild_total
    | apply total_bind
    | dsimp only
    | split
    | intro _

private def encodeTree {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (self : Tree) (empty : EmptyRoots)
    (check : Tree → EmptyRoots → M (core.result.Result Unit TreeError)) : M (core.result.Result (Array U8 688#usize) TreeError) := do
  let r ←
    check
      self empty
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let output := Array.repeat 688#usize 0#u8
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) output
        { «end» := 4#usize }
    let s1 ←
      lift (Array.to_slice
        aspis_statement.pool_v1.incremental_merkle.POOL_V1_TREE_STATE_MAGIC)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let output1 := index_mut_back s2
    let output2 ←
      Array.update output1 4#usize
        aspis_statement.pool_v1.incremental_merkle.POOL_V1_TREE_STATE_VERSION
    let i ←
      lift (UScalar.cast .U8 aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH)
    let output3 ← Array.update output2 5#usize i
    let output4 ←
      Array.update output3 6#usize
        aspis_statement.pool_v1.format.POOL_V1_TREE_HASH_VERSION
    let output5 ←
      Array.update output4 7#usize
        aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION
    let (s3, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) output5
        { start := 8#usize, «end» := 16#usize }
    let a ← lift (core.num.U64.to_le_bytes self.next_leaf_index)
    let s4 ← lift (Array.to_slice a)
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
    let output6 := index_mut_back1 s5
    let (s6, index_mut_back2) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) output6
        { start := 16#usize, «end» := 48#usize }
    let a1 ←
      aspis_statement.atomic_statement.encode_digest_canonical self.root
    let s7 ← lift (Array.to_slice a1)
    let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
    let s9 ← lift (Array.to_slice self.frontier)
    let i1 ← core.slice.Slice.iter s9
    let iter ←
      core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorSliceIter (Array
        aspis_core.field.M31 8#usize)) i1
    let output7 := index_mut_back2 s8
    let output8 ←
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots_loop
        iter output7
    pure (core.result.Result.Ok output8)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Array Std.U8 688#usize) (core.convert.FromSame
      aspis_statement.pool_v1.incremental_merkle.PoolV1TreeError) residual

private def reportEncodeTree (self : Tree) (empty : EmptyRoots) : Prefix (core.result.Result (Array U8 688#usize) TreeError) :=
  encodeTree self empty
    reportValidate

private theorem reportEncodeTree_agrees (self : Tree) (empty : EmptyRoots) :
    Agrees 20 (reportEncodeTree self empty)
      (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots self empty)
      (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots self empty) := by
  change Agrees 20 (reportEncodeTree self empty)
    (encodeTree self empty
      C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots)
    (encodeTree self empty
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots)
  unfold reportEncodeTree encodeTree
  repeat' first
    | apply agrees_lift
    | apply agrees_pure
    | apply agrees_lift_bind
    | refine agrees_bind (u := 20) (v := 0) (reportValidate_agrees _ _) ?_ (by omega)
    | dsimp only
    | split
    | intro _

private theorem reportEncodeTree_total (self : Tree) (empty : EmptyRoots) :
    Total (reportEncodeTree self empty) := by
  unfold reportEncodeTree encodeTree
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply reportValidate_total
    | apply total_bind
    | dsimp only
    | split
    | intro _

private def encodeLane {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (lane : Lane) (pair_empty_roots : EmptyRoots)
    (encode : Tree → EmptyRoots → M (core.result.Result (Array U8 688#usize) TreeError)) : M (core.result.Result (Array U8 768#usize) LaneError) := do
  let i ← lift (core.convert.num.FromUsizeU8.from lane.lane_id)
  if i >=
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT
  then
    pure (core.result.Result.Err
      aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1.InvalidLane)
  else
    let a := Array.repeat 32#usize 0#u8
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 lane.master a
    if b
    then
      pure (core.result.Result.Err
        aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1.ZeroRequiredBinding)
    else
      let i1 ←
        aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
      if lane.tree.next_leaf_index > i1
      then
        pure (core.result.Result.Err
          aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1.InvalidMasterState)
      else
        let r ←
          encode
            lane.tree pair_empty_roots
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let output := Array.repeat 768#usize 0#u8
          let (s, index_mut_back) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) output
              { «end» := 4#usize }
          let s1 ←
            lift (Array.to_slice
              aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_MAGIC)
          let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
          let output1 := index_mut_back s2
          let output2 ←
            Array.update output1 4#usize
              aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_VERSION
          let output3 ← Array.update output2 5#usize lane.lane_id
          let i2 ←
            lift (UScalar.cast .U8
              aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT)
          let output4 ← Array.update output3 6#usize i2
          let i3 ←
            lift (UScalar.cast .U8
              aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH)
          let output5 ← Array.update output4 7#usize i3
          let (s3, index_mut_back1) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) output5
              { start := 8#usize, «end» := 40#usize }
          let a1 ←
            aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING
          let s4 ← lift (Array.to_slice a1)
          let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
          let output6 := index_mut_back1 s5
          let (s6, index_mut_back2) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) output6
              {
                start :=
                  aspis_statement.pool_v1.pair_forest_accounts.LANE_MASTER_OFFSET,
                «end» := 72#usize
              }
          let s7 ← lift (Array.to_slice lane.master)
          let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
          let output7 := index_mut_back2 s8
          let output8 ← Array.update output7 72#usize lane.bump
          let (s9, index_mut_back3) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) output8
              {
                start :=
                  aspis_statement.pool_v1.pair_forest_accounts.LANE_TREE_OFFSET
              }
          let s10 ← lift (Array.to_slice val)
          let s11 ←
            core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
          let output9 := index_mut_back3 s11
          pure (core.result.Result.Ok output9)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Array Std.U8 768#usize)
            aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1.Insts.CoreConvertFromPoolV1TreeError
            residual

private def reportEncodeLane (lane : Lane) (pair_empty_roots : EmptyRoots) : Prefix (core.result.Result (Array U8 768#usize) LaneError) :=
  encodeLane lane pair_empty_roots
    reportEncodeTree

private theorem reportEncodeLane_agrees (lane : Lane) (pair_empty_roots : EmptyRoots) :
    Agrees 20 (reportEncodeLane lane pair_empty_roots)
      (C.aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1 lane pair_empty_roots)
      (aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1 lane pair_empty_roots) := by
  change Agrees 20 (reportEncodeLane lane pair_empty_roots)
    (encodeLane lane pair_empty_roots
      C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots)
    (encodeLane lane pair_empty_roots
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots)
  unfold reportEncodeLane encodeLane
  repeat' first
    | apply agrees_lift
    | apply agrees_pure
    | apply agrees_lift_bind
    | refine agrees_bind (u := 20) (v := 0) (reportEncodeTree_agrees _ _) ?_ (by omega)
    | dsimp only
    | split
    | intro _

private theorem reportEncodeLane_total (lane : Lane) (pair_empty_roots : EmptyRoots) :
    Total (reportEncodeLane lane pair_empty_roots) := by
  unfold reportEncodeLane encodeLane
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply reportEncodeTree_total
    | apply total_bind
    | dsimp only
    | split
    | intro _

private theorem append_agrees (self : Tree) (leaf : Digest) (empty : EmptyRoots) :
    Agrees 20 (reportAppend self.next_leaf_index self.frontier leaf empty)
      (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
        self leaf empty)
      (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
        self leaf empty) :=
  reportAppend_agrees self.next_leaf_index self.frontier leaf empty

private theorem append_total (self : Tree) (leaf : Digest) (empty : EmptyRoots) :
    Total (reportAppend self.next_leaf_index self.frontier leaf empty) :=
  reportAppend_total self.next_leaf_index self.frontier leaf empty

private def prepare {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (lane : Lane) (lane_id : U8) (pair_leaf : Digest)
    (append : Tree → Digest → EmptyRoots → M (core.result.Result (Tree × Append) TreeError))
    (encode : Lane → EmptyRoots → M (core.result.Result (Array U8 768#usize) LaneError)) : M (Prepared) := do
  let a ← empty_roots.POOL_V1_PAIR_EMPTY_ROOTS
  let r ←
    append
      lane.tree pair_leaf a
  let r1 ←
    core.result.Result.map_err
      pair_forest.prepare_deposit_append_v1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1TreeErrorPoolV1ProgramError
      r ()
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (next_tree, append) := val
    let r2 ←
      encode
        { lane with lane_id, tree := next_tree } a
    let r3 ←
      core.result.Result.map_err
        pair_forest.prepare_deposit_append_v1.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1ProgramError
        r2 ()
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      pure (core.result.Result.Ok (append, val1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (aspis_statement.pool_v1.incremental_merkle.AppendOneV1 × (Array
        Std.U8 768#usize))
        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (aspis_statement.pool_v1.incremental_merkle.AppendOneV1 × (Array Std.U8
      768#usize))
      solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
      residual

def reportPrepare (lane : Lane) (lane_id : U8) (pair_leaf : Digest) : Prefix (Prepared) :=
  prepare lane lane_id pair_leaf
    (fun self leaf empty => reportAppend self.next_leaf_index self.frontier leaf empty)
    reportEncodeLane

theorem reportPrepare_agrees (lane : Lane) (lane_id : U8) (pair_leaf : Digest) :
    Agrees 40 (reportPrepare lane lane_id pair_leaf)
      (C.pair_forest.prepare_deposit_append_v1 lane lane_id pair_leaf)
      (pair_forest.prepare_deposit_append_v1 lane lane_id pair_leaf) := by
  change Agrees 40 (reportPrepare lane lane_id pair_leaf)
    (prepare lane lane_id pair_leaf
      C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
      C.aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1)
    (prepare lane lane_id pair_leaf
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1)
  unfold reportPrepare prepare
  repeat' first
    | apply agrees_lift
    | apply agrees_pure
    | apply agrees_lift_bind
    | refine agrees_bind (u := 20) (v := 20) (append_agrees _ _ _) ?_ (by omega)
    | refine agrees_bind (u := 20) (v := 0) (reportEncodeLane_agrees _ _) ?_ (by omega)
    | dsimp only
    | split
    | intro _

theorem reportPrepare_total (lane : Lane) (lane_id : U8) (pair_leaf : Digest) :
    Total (reportPrepare lane lane_id pair_leaf) := by
  unfold reportPrepare prepare
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply append_total
    | apply reportEncodeLane_total
    | apply total_bind
    | dsimp only
    | split
    | intro _

private def ReportsNoCharge {α : Type} (m : Prefix α) (r : Result α) : Prop :=
  ∀ start, m start = some (r, start)

private theorem reports_lift {α : Type} (r : Result α) : ReportsNoCharge (monadLift r) r :=
  fun _ => rfl

private theorem reports_pure {α : Type} (a : α) : ReportsNoCharge (pure a) (.ok a) :=
  fun _ => rfl

private theorem reports_bind {α β : Type} {m : Prefix α} {r : Result α}
    {f : α → Prefix β} {g : α → Result β} (head : ReportsNoCharge m r)
    (tail : ∀ a, ReportsNoCharge (f a) (g a)) :
    ReportsNoCharge (m >>= f) (r >>= g) := by
  intro start
  change ((m start).bind fun (answer, last) => match answer.match with
    | .ok a => f a last
    | .vis (.fail err) _ => some (.fail err, last)
    | .div => some (.div, last)) = some (Aeneas.Std.bind r g, start)
  rw [head start, Option.bind_some]
  rcases result_trichotomy r with ⟨a, rfl⟩ | ⟨err, rfl⟩ | rfl
  · simp only [Result.match.ok, Aeneas.Std.bind_ok]
    exact tail a start
  · rw [Aeneas.Std.bind_fail]
    rfl
  · rw [Aeneas.Std.bind_div]
    rfl

/-- This is the only validation subpath from AS8I genesis encoding to the
sponge. The actual created genesis state excludes reconstruction even if
a plain validation operation itself fails or diverges. -/
theorem genesis_validation_prefix_zero
    (pool : solana_pubkey.Pubkey) (laneId bump : U8) (lane : Lane)
    (ready : pair_forest.genesis_lane_state pool laneId bump = .ok lane)
    (empty : EmptyRoots) (start : Nat) :
    reportValidate lane.tree empty start = some
      (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots
        lane.tree empty, start) := by
  have zero := AspisE2E.PoolCostF.genesis_state_zero pool laneId bump lane ready
  have proof : ReportsNoCharge (reportValidate lane.tree empty)
      (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots
        lane.tree empty) := by
    change ReportsNoCharge (reportValidate lane.tree empty)
      (validate lane.tree empty
        aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root)
    unfold reportValidate validate
    simp only [zero, ite_true]
    repeat' first
      | apply reports_lift
      | apply reports_pure
      | apply reports_bind
      | split
      | intro _
  exact proof start

#print axioms genesis_validation_prefix_zero
#print axioms reportValidate_agrees
#print axioms reportPrepare_agrees
#print axioms reportPrepare_total

end AspisE2E.PortH.G1.DepositPreparePrefix
