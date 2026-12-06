import AspisBlitzRustNV3B3Lane

/-! Shared definitions for Rust verifier non-vacuity (JOB nv4a / nv4b).
Provides both abstract-`d : HonestSpend.Data` definitions and their `d := nvData`
instantiations matching `AspisBlitzRustNV3Final.draft.lean` (with
`minimum_activation_delay_slots := 1#u64` per `validate_verifier_registry_v1`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Join AspisRefine.Semantic
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_forest_terminal
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_terminal
open aspis_statement.pool_v1.payment_relation
open aspis_statement.pool_v1.verifier_registry
open aspis_statement.pool_v1.format
open aspis_statement.pool_v1.incremental_merkle
attribute [local instance] Classical.propDecidable

/-! ### Shared account payloads, statement data, and 7-account `EntryContext` -/

def nvVerifierProgramBytes : Array U8 32#usize :=
  bytes32Of ⟨(6 : Fin 256) :: List.replicate 31 0, by simp⟩

/-- Parameterized withdrawal common header with arbitrary `checkpoint_account` and
`selected_lane_account` (eliminating the hardcoded `nvCheckpointAcct`/`nvLaneAcct` literals). -/
def nvCommonRustWith (d : HonestSpend.Data) (ckpt lane : Array U8 32#usize) :
    PoolV1PairForestTerminalCommonV1 where
  master_account := bytes32Of d.pool
  checkpoint_account := ckpt
  selected_lane_account := lane
  output_lane := nvOutputLane d
  checkpoint_sequence := 0#u64
  historical_global_anchor := digestOf (HonestSpend.statement d).anchor
  lane_transition := nvLaneTransition d

/-- Parameterized withdrawal statement with arbitrary `checkpoint_account` and
`selected_lane_account`. -/
def nvStatementWith (d : HonestSpend.Data) (ckpt lane : Array U8 32#usize) :
    PoolV1PairForestTerminalStatementV1 :=
  .Withdrawal (nvCommonRustWith d ckpt lane) (nvWithdrawalPub d)

/-- `semantic_public` projects away `checkpoint_account` and `selected_lane_account`, so the
emitted public input `nvEmittedPub d` (and all model objects `nvInput`, `nv_model_accepted`,
`nv_not_bad`, `nv_transition_consistent`, `nv_input_image`) is independent of `ckpt` and `lane`. -/
theorem nv_semantic_public_with (d : HonestSpend.Data) (ckpt lane : Array U8 32#usize) :
    PoolV1PairForestTerminalStatementV1.semantic_public (nvStatementWith d ckpt lane) =
      .ok (nvEmittedPub d) := rfl

-- `nvAssetMintBytes`, `nvTokenProgramBytes`, `nvMasterOf` live in `AspisBlitzRustNV3B2Master`.
-- `nvCheckpointOf` lives in `AspisBlitzRustNV3B1Ckpt`.
-- `nvLaneOf` lives in `AspisBlitzRustNV3B3Lane`.

def nvRequestOf (d : HonestSpend.Data) (poolId : Array U8 32#usize) :
    PoolV1PairForestTerminalRequestV1 where
  verifier_profile := r1_pool_adapter.PROFILE_BINDING
  verifier_release := r1_pool_adapter.RELEASE_BINDING
  pool_program := poolId
  «public» := .Withdrawal (nvWithdrawalPub d)

abbrev nvRequest (poolId : Array U8 32#usize) : PoolV1PairForestTerminalRequestV1 :=
  nvRequestOf nvData poolId

abbrev nvMaster (regId : Array U8 32#usize) (bMaster : U8) : PoolV1PairForestMasterV1 :=
  nvMasterOf nvData regId bMaster

def nvRegistryOf (d : HonestSpend.Data) (bReg : U8) : VerifierRegistryV1 where
  flags := 2#u8
  bump := bReg
  pool := bytes32Of d.pool
  authority := Array.repeat 32#usize 0#u8
  policy_binding := r1_pool_adapter.AUDIT_POLICY_BINDING
  generation := 0#u64
  minimum_activation_delay_slots := 1#u64

abbrev nvRegistry (bReg : U8) : VerifierRegistryV1 :=
  nvRegistryOf nvData bReg

def nvRegistryEntryOf (d : HonestSpend.Data) (bEntry : U8) : VerifierRegistryEntryV1 where
  status := .Active
  statement_version := POOL_V1_PAIR_FOREST_TERMINAL_VERSION
  bump := bEntry
  pool := bytes32Of d.pool
  verifier_program := nvVerifierProgramBytes
  profile_binding := r1_pool_adapter.PROFILE_BINDING
  release_binding := r1_pool_adapter.RELEASE_BINDING
  activation_slot := 0#u64
  retirement_slot := POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT
  policy_binding := r1_pool_adapter.AUDIT_POLICY_BINDING

abbrev nvRegistryEntry (bEntry : U8) : VerifierRegistryEntryV1 :=
  nvRegistryEntryOf nvData bEntry

abbrev nvCheckpoint (bCkpt : U8) : PoolV1PairForestCheckpointV1 :=
  nvCheckpointOf nvData bCkpt

abbrev nvLane (bLane : U8) : PoolV1PairForestLaneStateV1 :=
  nvLaneOf nvData bLane

def nvAcc0VecOf (d : HonestSpend.Data) (afterstateArr : Array U8 688#usize)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from (afterstateArr.val ++ (nvProofSlice d n0 n1 n2).val) (by
    rw [List.length_append, afterstateArr.property, nv_proofSlice_len]
    scalar_tac)

abbrev nvAcc0Vec (afterstateArr : Array U8 688#usize)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) : alloc.vec.Vec U8 :=
  nvAcc0VecOf nvData afterstateArr n0 n1 n2

def nvReqData (reqTail : List U8) (htail : reqTail.length = 384) : Slice U8 :=
  Slice.from (POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC.val ++ reqTail) (by
    rw [List.length_append, POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC.property, htail]
    scalar_tac)

def nvOwnedAccount (k o : solana_pubkey.Pubkey) (len : Usize) (v : alloc.vec.Vec U8) :
    r1_pool_adapter.owned.OwnedAccount where
  key := k
  owner := o
  is_signer := false
  is_writable := false
  executable := false
  length := .Ok len
  bytes := .Ok v

def nvAccountsSliceOf (d : HonestSpend.Data)
    (verifier_program pool_program registry_program : solana_pubkey.Pubkey)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (afterstateArr : Array U8 688#usize)
    (masterVec ckptVec laneVec regVec entryVec verifierCkptVec : alloc.vec.Vec U8)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    Slice r1_pool_adapter.owned.OwnedAccount :=
  Slice.from [
    nvOwnedAccount (keys 0) verifier_program 56503#usize (nvAcc0VecOf d afterstateArr n0 n1 n2),
    nvOwnedAccount (keys 1) pool_program (alloc.vec.Vec.len masterVec) masterVec,
    nvOwnedAccount (keys 2) pool_program (alloc.vec.Vec.len ckptVec) ckptVec,
    nvOwnedAccount (keys 3) pool_program (alloc.vec.Vec.len laneVec) laneVec,
    nvOwnedAccount (keys 4) registry_program (alloc.vec.Vec.len regVec) regVec,
    nvOwnedAccount (keys 5) registry_program (alloc.vec.Vec.len entryVec) entryVec,
    nvOwnedAccount (keys 6) verifier_program 1768#usize verifierCkptVec
  ] (by simp; scalar_tac)

abbrev nvAccountsSlice (verifier_program pool_program registry_program : solana_pubkey.Pubkey)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (afterstateArr : Array U8 688#usize)
    (masterVec ckptVec laneVec regVec entryVec verifierCkptVec : alloc.vec.Vec U8)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    Slice r1_pool_adapter.owned.OwnedAccount :=
  nvAccountsSliceOf nvData verifier_program pool_program registry_program keys
    afterstateArr masterVec ckptVec laneVec regVec entryVec verifierCkptVec n0 n1 n2

def nvCtxOf (d : HonestSpend.Data)
    (verifier_program pool_program registry_program : solana_pubkey.Pubkey)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (reqTail : List U8) (htail : reqTail.length = 384)
    (afterstateArr : Array U8 688#usize)
    (masterVec ckptVec laneVec regVec entryVec verifierCkptVec : alloc.vec.Vec U8)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    EntryContext where
  program_id := verifier_program
  accounts := nvAccountsSliceOf d verifier_program pool_program registry_program keys
    afterstateArr masterVec ckptVec laneVec regVec entryVec verifierCkptVec n0 n1 n2
  data := nvReqData reqTail htail
  current_slot := .Ok 0#u64

abbrev nvCtx (verifier_program pool_program registry_program : solana_pubkey.Pubkey)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (reqTail : List U8) (htail : reqTail.length = 384)
    (afterstateArr : Array U8 688#usize)
    (masterVec ckptVec laneVec regVec entryVec verifierCkptVec : alloc.vec.Vec U8)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    EntryContext :=
  nvCtxOf nvData verifier_program pool_program registry_program keys reqTail htail
    afterstateArr masterVec ckptVec laneVec regVec entryVec verifierCkptVec n0 n1 n2

/-! ### Narrow positive contracts on emitted Rust opaque externals -/

/-- Narrow positive contract on `core.hint.black_box` (via `pool_program_id` /
`registry_program_id`): returns the pinned nonzero program IDs. -/
def ProgramIdsPositive (poolId regId : Array U8 32#usize) : Prop :=
  r1_pool_adapter.pool_program_id = .ok poolId ∧
  r1_pool_adapter.registry_program_id = .ok regId ∧
  regId.val ≠ List.replicate 32 0#u8

/-- Narrow positive contract on `Pubkey::eq`: pairwise distinctness on the 7 accounts
and reflexivity on the 3 program pubkeys. -/
def PubkeyEqPositive (verifier_program pool_program registry_program : solana_pubkey.Pubkey)
    (keys : Fin 7 → solana_pubkey.Pubkey) : Prop :=
  (∀ i j : Fin 7,
    solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq (keys i) (keys j) = .ok (decide (i = j))) ∧
  solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq verifier_program verifier_program = .ok true ∧
  solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq pool_program pool_program = .ok true ∧
  solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq registry_program registry_program = .ok true

/-- Narrow positive contract on `Pubkey::{new_from_array, to_bytes, as_ref}` for the
pubkeys used in `nvCtxOf d`, with parameterized checkpoint and lane account byte arrays
`ckpt` and `lane`. -/
def PubkeyBytesPositiveOf (d : HonestSpend.Data) (ckpt lane : Array U8 32#usize)
    (verifier_program pool_program registry_program asset_mint : solana_pubkey.Pubkey)
    (poolId regId : Array U8 32#usize) (keys : Fin 7 → solana_pubkey.Pubkey) : Prop :=
  solana_pubkey.Pubkey.new_from_array poolId = .ok pool_program ∧
  solana_pubkey.Pubkey.new_from_array regId = .ok registry_program ∧
  solana_pubkey.Pubkey.new_from_array nvAssetMintBytes = .ok asset_mint ∧
  solana_pubkey.Pubkey.to_bytes verifier_program = .ok nvVerifierProgramBytes ∧
  solana_pubkey.Pubkey.to_bytes pool_program = .ok poolId ∧
  solana_pubkey.Pubkey.to_bytes (keys 1) = .ok (bytes32Of d.pool) ∧
  solana_pubkey.Pubkey.to_bytes (keys 2) = .ok ckpt ∧
  solana_pubkey.Pubkey.to_bytes (keys 3) = .ok lane ∧
  solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (keys 1) =
    .ok (Array.to_slice (bytes32Of d.pool)) ∧
  solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref asset_mint =
    .ok (Array.to_slice nvAssetMintBytes)

abbrev PubkeyBytesPositive
    (verifier_program pool_program registry_program asset_mint : solana_pubkey.Pubkey)
    (poolId regId : Array U8 32#usize) (keys : Fin 7 → solana_pubkey.Pubkey) : Prop :=
  PubkeyBytesPositiveOf nvData nvCheckpointAcct nvLaneAcct
    verifier_program pool_program registry_program asset_mint poolId regId keys

/-- Narrow positive contract on `Pubkey::create_program_address` for the 5 PDA
seed tuples (master, registry v1, entry v1, checkpoint, lane) with bumps
`bMaster, bReg, bEntry, bCkpt, bLane`. -/
def PubkeyPdaPositiveOf (d : HonestSpend.Data)
    (pool_program registry_program : solana_pubkey.Pubkey)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (bMaster bReg bEntry bCkpt bLane : U8) : Prop :=
  solana_pubkey.Pubkey.create_program_address
    (Array.to_slice (Array.make 3#usize [r1_pool_adapter.PAIR_FOREST_MASTER_SEED,
      Array.to_slice nvAssetMintBytes, Array.to_slice (Array.make 1#usize [bMaster])]))
    pool_program = .ok (.Ok (keys 1)) ∧
  solana_pubkey.Pubkey.create_program_address
    (Array.to_slice (Array.make 3#usize [r1_pool_adapter.VERIFIER_REGISTRY_SEED,
      Array.to_slice (bytes32Of d.pool), Array.to_slice (Array.make 1#usize [bReg])]))
    registry_program = .ok (.Ok (keys 4)) ∧
  solana_pubkey.Pubkey.create_program_address
    (Array.to_slice (Array.make 5#usize [r1_pool_adapter.VERIFIER_ENTRY_SEED,
      Array.to_slice (bytes32Of d.pool), Array.to_slice r1_pool_adapter.PROFILE_BINDING,
      Array.to_slice r1_pool_adapter.RELEASE_BINDING, Array.to_slice (Array.make 1#usize [bEntry])]))
    registry_program = .ok (.Ok (keys 5)) ∧
  solana_pubkey.Pubkey.create_program_address
    (Array.to_slice (Array.make 4#usize [r1_pool_adapter.PAIR_FOREST_CHECKPOINT_SEED,
      Array.to_slice (bytes32Of d.pool), Array.to_slice (core.num.U64.to_le_bytes 0#u64),
      Array.to_slice (Array.make 1#usize [bCkpt])]))
    pool_program = .ok (.Ok (keys 2)) ∧
  solana_pubkey.Pubkey.create_program_address
    (Array.to_slice (Array.make 4#usize [r1_pool_adapter.PAIR_FOREST_LANE_SEED,
      Array.to_slice (bytes32Of d.pool),
      Array.to_slice (Array.make 1#usize [nvOutputLane d]),
      Array.to_slice (Array.make 1#usize [bLane])]))
    pool_program = .ok (.Ok (keys 3))

abbrev PubkeyPdaPositive (pool_program registry_program : solana_pubkey.Pubkey)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (bMaster bReg bEntry bCkpt bLane : U8) : Prop :=
  PubkeyPdaPositiveOf nvData pool_program registry_program keys bMaster bReg bEntry bCkpt bLane

/-- Narrow positive contract on `Slice::first`, `Result::<usize, ProgramError>::clone`, and
`Option::<u64>::eq` at the single concrete values used by `validate_asq8`. -/
def EntryStdOpaquePositive
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount)
    (oa0 : r1_pool_adapter.owned.OwnedAccount) : Prop :=
  core.slice.Slice.first accounts = .ok (some oa0) ∧
  core.result.Result.Insts.CoreCloneClone.clone core.clone.CloneUsize
    solana_program_error.ProgramError.Insts.CoreCloneClone
    (core.result.Result.Ok 1768#usize) = .ok (core.result.Result.Ok 1768#usize) ∧
  core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64
    (some 1#u64) (some 1#u64) = .ok true

end AspisBlitzRustNV
end
