import E2EPortHG1MorningDepositPreparePrefix

/-! Retain the modeled reconstruction charge inside the AS8D lane decoder. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.DepositLanePrefix

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisE2E.PoolCostF AspisE2E.PortH.G1.CheckpointPrefix.Retained
open AspisE2E.PortH.G1.DepositPreparePrefix

private abbrev Digest := Array aspis_core.field.M31 8#usize
private abbrev Frontier := Array Digest 20#usize
private abbrev EmptyRoots := Array Digest 21#usize
private abbrev Tree := aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1
private abbrev ValidTree := aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1
private abbrev TreeError := aspis_statement.pool_v1.incremental_merkle.PoolV1TreeError
private abbrev Lane := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
private abbrev LaneError := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1
private abbrev ProgramError := solana_program_error.ProgramError
private abbrev Account := solana_account_info.AccountInfo
private abbrev DecodedLane := core.result.Result Lane ProgramError

private theorem agrees_if {α : Type} {budget : Nat} {p : Prop} [Decidable p]
    {my mn : Prefix α} {cy cn : CR α} {ry rn : Result α}
    (yes : p → Agrees budget my cy ry) (no : ¬ p → Agrees budget mn cn rn) :
    Agrees budget (if p then my else mn) (if p then cy else cn) (if p then ry else rn) := by
  by_cases hp : p
  · simpa only [if_pos hp] using yes hp
  · simpa only [if_neg hp] using no hp

private def fromParts {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (next_leaf_index : U64) (root : Digest) (frontier : Frontier) (empty : EmptyRoots)
    (check : Tree → EmptyRoots → M (core.result.Result Unit TreeError)) : M (core.result.Result ValidTree TreeError) := do
  let r ←
    check
      { next_leaf_index, root, frontier } empty
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    pure (core.result.Result.Ok
      { inner := { next_leaf_index, root, frontier }, empty })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1
      (core.convert.FromSame
      aspis_statement.pool_v1.incremental_merkle.PoolV1TreeError) residual

private def reportFromParts (next_leaf_index : U64) (root : Digest) (frontier : Frontier) (empty : EmptyRoots) : Prefix (core.result.Result ValidTree TreeError) :=
  fromParts next_leaf_index root frontier empty
    reportValidate

private theorem reportFromParts_agrees (next_leaf_index : U64) (root : Digest) (frontier : Frontier) (empty : EmptyRoots) :
    Agrees 20 (reportFromParts next_leaf_index root frontier empty)
      (C.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.from_parts next_leaf_index root frontier empty)
      (aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.from_parts next_leaf_index root frontier empty) := by
  change Agrees 20 (reportFromParts next_leaf_index root frontier empty)
    (fromParts next_leaf_index root frontier empty
      C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots)
    (fromParts next_leaf_index root frontier empty
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots)
  unfold reportFromParts fromParts
  repeat' first
    | apply agrees_lift
    | apply agrees_pure
    | apply agrees_lift_bind
    | refine agrees_bind (u := 20) (v := 0) (reportValidate_agrees _ _) ?_ (by omega)
    | dsimp only
    | split
    | intro _

private theorem reportFromParts_total (next_leaf_index : U64) (root : Digest) (frontier : Frontier) (empty : EmptyRoots) :
    Total (reportFromParts next_leaf_index root frontier empty) := by
  unfold reportFromParts fromParts
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply reportValidate_total
    | apply total_bind
    | dsimp only
    | split
    | intro _

private def decodeValid {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (bytes : Slice U8) (empty : EmptyRoots)
    (fromParts : U64 → Digest → Frontier → EmptyRoots → M (core.result.Result ValidTree TreeError)) : M (core.result.Result ValidTree TreeError) := do
  let r ←
    aspis_statement.pool_v1.incremental_merkle.decode_tree_image_unvalidated
      bytes
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    fromParts
      val.next_leaf_index val.root val.frontier empty
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1
      (core.convert.FromSame
      aspis_statement.pool_v1.incremental_merkle.PoolV1TreeError) residual

private def reportDecodeValid (bytes : Slice U8) (empty : EmptyRoots) : Prefix (core.result.Result ValidTree TreeError) :=
  decodeValid bytes empty
    reportFromParts

private theorem reportDecodeValid_agrees (bytes : Slice U8) (empty : EmptyRoots) :
    Agrees 20 (reportDecodeValid bytes empty)
      (C.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.decode bytes empty)
      (aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.decode bytes empty) := by
  change Agrees 20 (reportDecodeValid bytes empty)
    (decodeValid bytes empty
      C.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.from_parts)
    (decodeValid bytes empty
      aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.from_parts)
  unfold reportDecodeValid decodeValid
  repeat' first
    | apply agrees_lift
    | apply agrees_pure
    | apply agrees_lift_bind
    | apply reportFromParts_agrees
    | dsimp only
    | split
    | intro _

private theorem reportDecodeValid_total (bytes : Slice U8) (empty : EmptyRoots) :
    Total (reportDecodeValid bytes empty) := by
  unfold reportDecodeValid decodeValid
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply reportFromParts_total
    | apply total_bind
    | dsimp only
    | split
    | intro _

private def decodeTree {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (bytes : Slice U8) (empty : EmptyRoots)
    (decode : Slice U8 → EmptyRoots → M (core.result.Result ValidTree TreeError)) : M (core.result.Result Tree TreeError) := do
  let r ←
    decode
      bytes empty
  match r with
  | core.result.Result.Ok vimtv =>
    let imtv ←
      aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.into_inner
        vimtv
    pure (core.result.Result.Ok imtv)
  | core.result.Result.Err err => pure (core.result.Result.Err err)

private def reportDecodeTree (bytes : Slice U8) (empty : EmptyRoots) : Prefix (core.result.Result Tree TreeError) :=
  decodeTree bytes empty
    reportDecodeValid

private theorem reportDecodeTree_agrees (bytes : Slice U8) (empty : EmptyRoots) :
    Agrees 20 (reportDecodeTree bytes empty)
      (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.decode_with_empty_roots bytes empty)
      (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.decode_with_empty_roots bytes empty) := by
  change Agrees 20 (reportDecodeTree bytes empty)
    (decodeTree bytes empty
      C.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.decode)
    (decodeTree bytes empty
      aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.decode)
  unfold reportDecodeTree decodeTree
  repeat' first
    | apply agrees_lift
    | apply agrees_pure
    | apply agrees_lift_bind
    | refine agrees_bind (u := 20) (v := 0) (reportDecodeValid_agrees _ _) ?_ (by omega)
    | dsimp only
    | split
    | intro _

private theorem reportDecodeTree_total (bytes : Slice U8) (empty : EmptyRoots) :
    Total (reportDecodeTree bytes empty) := by
  unfold reportDecodeTree decodeTree
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply reportDecodeValid_total
    | apply total_bind
    | dsimp only
    | split
    | intro _

private def decodeLane {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (bytes : Slice U8) (pair_empty_roots : EmptyRoots)
    (decode : Slice U8 → EmptyRoots → M (core.result.Result Tree TreeError)) : M (core.result.Result Lane LaneError) := do
  let i := Slice.len bytes
  let i1 ←
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES
  if i != i1
  then
    pure (core.result.Result.Err
      aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1.WrongLength)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := 4#usize }
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8))
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_MAGIC
        ()
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s1
    if b
    then
      pure (core.result.Result.Err
        aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1.WrongMagic)
    else
      let i2 ← Slice.index_usize bytes 4#usize
      if i2 !=
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_VERSION
      then
        pure (core.result.Result.Err
          aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1.WrongVersion)
      else
        let i3 ← Slice.index_usize bytes 5#usize
        let i4 ← lift (core.convert.num.FromUsizeU8.from i3)
        if i4 >=
          aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT
        then
          pure (core.result.Result.Err
            aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1.InvalidLane)
        else
          let i5 ← Slice.index_usize bytes 6#usize
          let i6 ←
            lift (UScalar.cast .U8
              aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT)
          if i5 != i6
          then
            pure (core.result.Result.Err
              aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1.WrongLaneCount)
          else
            let i7 ← Slice.index_usize bytes 7#usize
            let i8 ←
              lift (UScalar.cast .U8
                aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH)
            if i7 != i8
            then
              pure (core.result.Result.Err
                aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1.WrongDepth)
            else
              let s2 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                  { start := 8#usize, «end» := 40#usize }
              let a ←
                aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING
              let s3 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
              let b1 ←
                core.cmp.PartialEq.ne.trait_default
                  (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s2
                  s3
              if b1
              then
                pure (core.result.Result.Err
                  aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1.WrongFormatBinding)
              else
                let s4 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                    {
                      start :=
                        aspis_statement.pool_v1.pair_forest_accounts.LANE_MASTER_OFFSET,
                      «end» := 72#usize
                    }
                let r ←
                  core.array.TryFromArrayCopySlice.try_from 32#usize
                    core.marker.CopyU8 s4
                let master ←
                  core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
                let a1 := Array.repeat 32#usize 0#u8
                let b2 ←
                  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                    master a1
                if b2
                then
                  pure (core.result.Result.Err
                    aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1.ZeroRequiredBinding)
                else
                  let s5 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                      {
                        start := 73#usize,
                        «end» :=
                          aspis_statement.pool_v1.pair_forest_accounts.LANE_TREE_OFFSET
                      }
                  let b3 ←
                    aspis_statement.pool_v1.pair_forest_accounts.any_nonzero_byte
                      s5
                  if b3
                  then
                    pure (core.result.Result.Err
                      aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1.NonZeroReserved)
                  else
                    let s6 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                        bytes
                        {
                          start :=
                            aspis_statement.pool_v1.pair_forest_accounts.LANE_TREE_OFFSET
                        }
                    let r1 ←
                      decode
                        s6 pair_empty_roots
                    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
                    match cf with
                    | core.ops.control_flow.ControlFlow.Continue val =>
                      let i9 ←
                        aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
                      if val.next_leaf_index > i9
                      then
                        pure (core.result.Result.Err
                          aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1.InvalidMasterState)
                      else
                        let i10 ← Slice.index_usize bytes 72#usize
                        pure (core.result.Result.Ok
                          { bump := i10, master, lane_id := i3, tree := val })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
                        aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestAccountErrorV1.Insts.CoreConvertFromPoolV1TreeError
                        residual

private def reportDecodeLane (bytes : Slice U8) (pair_empty_roots : EmptyRoots) : Prefix (core.result.Result Lane LaneError) :=
  decodeLane bytes pair_empty_roots
    reportDecodeTree

set_option maxHeartbeats 600000 in
private theorem reportDecodeLane_agrees (bytes : Slice U8) (pair_empty_roots : EmptyRoots) :
    Agrees 20 (reportDecodeLane bytes pair_empty_roots)
      (C.aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1 bytes pair_empty_roots)
      (aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1 bytes pair_empty_roots) := by
  change Agrees 20 (reportDecodeLane bytes pair_empty_roots)
    (decodeLane bytes pair_empty_roots
      C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.decode_with_empty_roots)
    (decodeLane bytes pair_empty_roots
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.decode_with_empty_roots)
  unfold reportDecodeLane decodeLane
  dsimp only
  apply agrees_lift_bind
  intro expectedLen
  by_cases wrongLength : (bytes.len != expectedLen) = true
  · simp only [if_pos wrongLength]
    apply agrees_pure
  · simp only [if_neg wrongLength]
    repeat' first
        | apply agrees_if
        | apply agrees_lift
        | apply agrees_pure
        | apply agrees_lift_bind
        | refine agrees_bind (u := 20) (v := 0) (reportDecodeTree_agrees _ _) ?_ (by omega)
        | dsimp only
        | split
        | intro _

private theorem reportDecodeLane_total (bytes : Slice U8) (pair_empty_roots : EmptyRoots) :
    Total (reportDecodeLane bytes pair_empty_roots) := by
  unfold reportDecodeLane decodeLane
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply reportDecodeTree_total
    | apply total_bind
    | dsimp only
    | split
    | intro _

private def decodeAccount {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (program_id master : solana_pubkey.Pubkey) (expected_lane : U8) (account : Account) (writable : Bool)
    (decode : Slice U8 → EmptyRoots → M (core.result.Result Lane LaneError)) : M (DecodedLane) := do
  let r ← history.require_program_account account program_id writable
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← pair_forest.stored_lane_bump account
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | none =>
        let r2 ←
          pair_forest.pool_v1_pair_forest_lane_address program_id master
            expected_lane
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (expected, bump) := val1
          if account.is_signer
          then
            let pe ←
              core.convert.IntoFrom.into
                solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                error.PoolV1ProgramError.InvalidPoolStateAddress
            pure (core.result.Result.Err pe)
          else
            let b ←
              core.cmp.PartialEq.ne.trait_default
                solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey account.key
                expected
            if b
            then
              let pe ←
                core.convert.IntoFrom.into
                  solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                  error.PoolV1ProgramError.InvalidPoolStateAddress
              pure (core.result.Result.Err pe)
            else
              let (r3, _) ←
                solana_account_info.AccountInfo.try_borrow_data account
              match r3 with
              | core.result.Result.Ok data =>
                let s ← core.cell.Ref.Insts.CoreOpsDerefDeref.deref data
                let a ← empty_roots.POOL_V1_PAIR_EMPTY_ROOTS
                let r4 ←
                  decode
                    s a
                let r5 ←
                  core.result.Result.map_err
                    pair_forest.decode_lane_account.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1ProgramError
                    r4 ()
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  let a1 ← solana_pubkey.Pubkey.to_bytes master
                  let b1 ←
                    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                      val2.master a1
                  if b1
                  then
                    let pe ←
                      core.convert.IntoFrom.into
                        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                        error.PoolV1ProgramError.StateHistoryMismatch
                    pure (core.result.Result.Err pe)
                  else
                    if val2.lane_id != expected_lane
                    then
                      let pe ←
                        core.convert.IntoFrom.into
                          solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                          error.PoolV1ProgramError.StateHistoryMismatch
                      pure (core.result.Result.Err pe)
                    else
                      if val2.bump != bump
                      then
                        let pe ←
                          core.convert.IntoFrom.into
                            solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                            error.PoolV1ProgramError.StateHistoryMismatch
                        pure (core.result.Result.Err pe)
                      else pure (core.result.Result.Ok val2)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
                    solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                    residual
              | core.result.Result.Err err => pure (core.result.Result.Err err)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
            (core.convert.FromSame solana_program_error.ProgramError) residual
      | some bump =>
        let r2 ←
          pair_forest.lane_address_matches program_id master expected_lane bump
            account.key
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          if val1
          then
            if account.is_signer
            then
              let pe ←
                core.convert.IntoFrom.into
                  solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                  error.PoolV1ProgramError.InvalidPoolStateAddress
              pure (core.result.Result.Err pe)
            else
              let b ←
                core.cmp.PartialEq.ne.trait_default
                  solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey account.key
                  account.key
              if b
              then
                let pe ←
                  core.convert.IntoFrom.into
                    solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                    error.PoolV1ProgramError.InvalidPoolStateAddress
                pure (core.result.Result.Err pe)
              else
                let (r3, _) ←
                  solana_account_info.AccountInfo.try_borrow_data account
                match r3 with
                | core.result.Result.Ok data =>
                  let s ← core.cell.Ref.Insts.CoreOpsDerefDeref.deref data
                  let a ← empty_roots.POOL_V1_PAIR_EMPTY_ROOTS
                  let r4 ←
                    decode
                      s a
                  let r5 ←
                    core.result.Result.map_err
                      pair_forest.decode_lane_account.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1ProgramError
                      r4 ()
                  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
                  match cf3 with
                  | core.ops.control_flow.ControlFlow.Continue val2 =>
                    let a1 ← solana_pubkey.Pubkey.to_bytes master
                    let b1 ←
                      core.array.equality.PartialEqArray.ne
                        core.cmp.PartialEqU8 val2.master a1
                    if b1
                    then
                      let pe ←
                        core.convert.IntoFrom.into
                          solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                          error.PoolV1ProgramError.StateHistoryMismatch
                      pure (core.result.Result.Err pe)
                    else
                      if val2.lane_id != expected_lane
                      then
                        let pe ←
                          core.convert.IntoFrom.into
                            solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                            error.PoolV1ProgramError.StateHistoryMismatch
                        pure (core.result.Result.Err pe)
                      else
                        if val2.bump != bump
                        then
                          let pe ←
                            core.convert.IntoFrom.into
                              solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                              error.PoolV1ProgramError.StateHistoryMismatch
                          pure (core.result.Result.Err pe)
                        else pure (core.result.Result.Ok val2)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
                      solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                      residual
                | core.result.Result.Err err => pure (core.result.Result.Err err)
          else
            let r3 ←
              pair_forest.pool_v1_pair_forest_lane_address program_id master
                expected_lane
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (expected, bump1) := val2
              if account.is_signer
              then
                let pe ←
                  core.convert.IntoFrom.into
                    solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                    error.PoolV1ProgramError.InvalidPoolStateAddress
                pure (core.result.Result.Err pe)
              else
                let b ←
                  core.cmp.PartialEq.ne.trait_default
                    solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey
                    account.key expected
                if b
                then
                  let pe ←
                    core.convert.IntoFrom.into
                      solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                      error.PoolV1ProgramError.InvalidPoolStateAddress
                  pure (core.result.Result.Err pe)
                else
                  let (r4, _) ←
                    solana_account_info.AccountInfo.try_borrow_data account
                  match r4 with
                  | core.result.Result.Ok data =>
                    let s ← core.cell.Ref.Insts.CoreOpsDerefDeref.deref data
                    let a ← empty_roots.POOL_V1_PAIR_EMPTY_ROOTS
                    let r5 ←
                      decode
                        s a
                    let r6 ←
                      core.result.Result.map_err
                        pair_forest.decode_lane_account.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1ProgramError
                        r5 ()
                    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
                    match cf4 with
                    | core.ops.control_flow.ControlFlow.Continue val3 =>
                      let a1 ← solana_pubkey.Pubkey.to_bytes master
                      let b1 ←
                        core.array.equality.PartialEqArray.ne
                          core.cmp.PartialEqU8 val3.master a1
                      if b1
                      then
                        let pe ←
                          core.convert.IntoFrom.into
                            solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                            error.PoolV1ProgramError.StateHistoryMismatch
                        pure (core.result.Result.Err pe)
                      else
                        if val3.lane_id != expected_lane
                        then
                          let pe ←
                            core.convert.IntoFrom.into
                              solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                              error.PoolV1ProgramError.StateHistoryMismatch
                          pure (core.result.Result.Err pe)
                        else
                          if val3.bump != bump1
                          then
                            let pe ←
                              core.convert.IntoFrom.into
                                solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                                error.PoolV1ProgramError.StateHistoryMismatch
                            pure (core.result.Result.Err pe)
                          else pure (core.result.Result.Ok val3)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
                        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                        residual
                  | core.result.Result.Err err =>
                    pure (core.result.Result.Err err)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
                (core.convert.FromSame solana_program_error.ProgramError)
                residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
            (core.convert.FromSame solana_program_error.ProgramError) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
        (core.convert.FromSame solana_program_error.ProgramError) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
      (core.convert.FromSame solana_program_error.ProgramError) residual

private def reportDecodeAccount (program_id master : solana_pubkey.Pubkey) (expected_lane : U8) (account : Account) (writable : Bool) : Prefix (DecodedLane) :=
  decodeAccount program_id master expected_lane account writable
    reportDecodeLane

set_option maxHeartbeats 600000 in
private theorem reportDecodeAccount_agrees (program_id master : solana_pubkey.Pubkey) (expected_lane : U8) (account : Account) (writable : Bool) :
    Agrees 20 (reportDecodeAccount program_id master expected_lane account writable)
      (C.pair_forest.decode_lane_account program_id master expected_lane account writable)
      (pair_forest.decode_lane_account program_id master expected_lane account writable) := by
  change Agrees 20 (reportDecodeAccount program_id master expected_lane account writable)
    (decodeAccount program_id master expected_lane account writable
      C.aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1)
    (decodeAccount program_id master expected_lane account writable
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1)
  unfold reportDecodeAccount decodeAccount
  repeat' first
    | apply agrees_lift
    | apply agrees_pure
    | apply agrees_lift_bind
    | refine agrees_bind (u := 20) (v := 0) (reportDecodeLane_agrees _ _) ?_ (by omega)
    | dsimp only
    | split
    | intro _

private theorem reportDecodeAccount_total (program_id master : solana_pubkey.Pubkey) (expected_lane : U8) (account : Account) (writable : Bool) :
    Total (reportDecodeAccount program_id master expected_lane account writable) := by
  unfold reportDecodeAccount decodeAccount
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply reportDecodeLane_total
    | apply total_bind
    | dsimp only
    | split
    | intro _

private def decodeDeposit {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (program_id master : solana_pubkey.Pubkey) (lane_id : U8) (lane_account : Account)
    (decodeAccount : solana_pubkey.Pubkey → solana_pubkey.Pubkey → U8 → Account → Bool → M DecodedLane) : M (DecodedLane) := do
  let r ←
    decodeAccount program_id master lane_id lane_account true
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    pure (core.result.Result.Ok val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
      (core.convert.FromSame solana_program_error.ProgramError) residual

def reportDecodeDeposit (program_id master : solana_pubkey.Pubkey) (lane_id : U8) (lane_account : Account) : Prefix (DecodedLane) :=
  decodeDeposit program_id master lane_id lane_account
    reportDecodeAccount

theorem reportDecodeDeposit_agrees (program_id master : solana_pubkey.Pubkey) (lane_id : U8) (lane_account : Account) :
    Agrees 20 (reportDecodeDeposit program_id master lane_id lane_account)
      (C.pair_forest.decode_deposit_lane_box_v1 program_id master lane_id lane_account)
      (pair_forest.decode_deposit_lane_box_v1 program_id master lane_id lane_account) := by
  change Agrees 20 (reportDecodeDeposit program_id master lane_id lane_account)
    (decodeDeposit program_id master lane_id lane_account
      C.pair_forest.decode_lane_account)
    (decodeDeposit program_id master lane_id lane_account
      pair_forest.decode_lane_account)
  unfold reportDecodeDeposit decodeDeposit
  refine agrees_bind (u := 20) (v := 0)
    (reportDecodeAccount_agrees program_id master lane_id lane_account true) ?_ (by omega)
  intro reply
  repeat' first
    | apply agrees_lift
    | apply agrees_pure
    | apply agrees_lift_bind
    | dsimp only
    | split
    | intro _

theorem reportDecodeDeposit_total (program_id master : solana_pubkey.Pubkey) (lane_id : U8) (lane_account : Account) :
    Total (reportDecodeDeposit program_id master lane_id lane_account) := by
  unfold reportDecodeDeposit decodeDeposit
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply reportDecodeAccount_total
    | apply total_bind
    | dsimp only
    | split
    | intro _

#print axioms reportDecodeDeposit_agrees
#print axioms reportDecodeDeposit_total

end AspisE2E.PortH.G1.DepositLanePrefix
