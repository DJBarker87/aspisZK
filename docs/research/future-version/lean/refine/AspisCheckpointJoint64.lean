import AspisCheckpointWithdrawJoint60
import AspisMasterCodec64
import AspisCheckpointCanonical64

/-! The round-60 load join with its codec premise discharged. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix64
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix60
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash57 AspisRefine.PoolHash59 AspisRefine.PoolHash60

theorem joint_load64 (eachRef : AspisContracts.CoreArraySliceOps.arrayEachRef59)
    (mapRow : AspisContracts.CoreArraySliceOps.arrayMapPool59) (fixed : Fixed10)
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 out : R)
    (h : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst pool accounts data rent r0 = .ok (.Ok (), out))
    (token loader system : solana_pubkey.Pubkey) (raw : Fin 17 → solana_account_info.AccountInfo)
    (hraw0 : Slice.index_usize accounts pair_forest.FOREST_MASTER_ACCOUNT_INDEX = .ok (raw 0))
    (hraw1 : Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok (raw 1))
    (nul chg : Digest12) (nulC : CanonicalWords11 nul) (chgC : CanonicalWords11 chg)
    (mint tokenBytes registry authority binding destination profile release programBytes checkpointBytes : Array U8 32#usize)
    (laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (empty : EmptyRoots12) (tree : Tree12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) (indexTwo : tree.next_leaf_index = 2#u64)
    (canonical : CanonicalWords11 tree.root) (nodes : CanonicalNodes12 tree.frontier)
    (shape : FrontierShape12 tree.next_leaf_index tree.frontier empty) :
    ∃ (planned : pair_forest.PlannedPairForestCheckpointAccountsV1) (len : Usize) (lanes : Slice solana_account_info.AccountInfo)
      (mv : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
      (ls : Array LaneState59 8#usize) (G : Digest12) (addr : solana_pubkey.Pubkey) (bump : U8)
      (laneSeq : Array U64 8#usize) (nx : U64),
    (raw 1).key = addr ∧
    pair_forest.decode_checkpoint_master_box_v1 pool (raw 0) = .ok (.Ok mv) ∧
    pair_forest.decode_checkpoint_lanes_box_v1 pool (raw 0).key lanes = .ok (.Ok ls) ∧
    pair_forest.write_checkpoint_accounts_v1 (raw 1) (raw 0) len planned.checkpoint_image planned.next_master_image = .ok (.Ok ()) ∧
    Global57 (fun i => (ls.val[i.val]'(by simp)).tree.root) G ∧
    (∀ i : Fin 8, laneSeq.val[i.val]'(by simp) = (ls.val[i.val]'(by simp)).tree.next_leaf_index) ∧
    U64.checked_add mv.next_checkpoint_sequence 1#u64 = some nx ∧
    (solana_pubkey.Pubkey.to_bytes (raw 0).key = .ok mv.identity.pool →
     mv.identity.asset_mint = mint → mv.identity.token_program = tokenBytes → mv.identity.asset_id = 1#u32 →
     mv.verifier_policy = ⟨0#u8,registry,authority,binding⟩ → mv.initialized_lane_mask = 255#u8 →
     mv.next_checkpoint_sequence.val ≤ 1048576 → (∀ n ∈ laneSeq.val, n.val ≤ 1048576) → CanonicalWords11 G →
     (∀ b ∈ [programBytes, mv.identity.pool, mint, tokenBytes, mv.identity.deployment_domain, registry, authority, binding,
        checkpointBytes, destination, profile, release], NonzeroBytes18 b) →
     ∃ (wire : Slice U8) (requestImage : Array U8 320#usize) (masterImage : Array U8 384#usize)
       (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize) (inputs : pair_forest.TerminalInputsV1),
     inputs.master = { mv with has_checkpoint := true, next_checkpoint_sequence := nx, last_checkpoint_lane_sequences := laneSeq } ∧
     inputs.checkpoint = Stored59 G mv.identity.pool mv.identity.deployment_domain bump mv.next_checkpoint_sequence laneSeq ∧
     masterImage = planned.next_master_image ∧ checkpointImage = planned.checkpoint_image ∧
     inputs.checkpoint.global_root = G ∧
     solana_pubkey.Pubkey.create_program_address
       (CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump) pool = .ok (.Ok (raw 1).key) ∧
     ∀ g r, ObsLoad19 pool (Accounts19 pool token loader system raw) programBytes checkpointBytes inputs masterImage checkpointImage laneImage g r →
       pair_forest.load_terminal_inputs_v1 pool (Entry18 (Accounts19 pool token loader system raw)) wire = .ok (.Ok inputs)) := by
  exact joint_load60 eachRef mapRow fixed master_codec64 inst pool accounts data rent r0 out h
    token loader system raw hraw0 hraw1 nul chg nulC chgC mint tokenBytes registry authority binding
    destination profile release programBytes checkpointBytes laneBump hints empty tree emptyOk indexTwo
    canonical nodes shape

#print axioms joint_load64
end AspisRefine.BorrowFix64
end
