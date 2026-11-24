import AspisCheckpointRunStored60
import AspisCheckpointReadWrite59
import AspisWithdrawLoad60
import AspisWithdrawCoherentWitness25

/-! Round 60, item 2. The joint read/write check at the load stage of the withdrawal.

Scope. `joint_load60` takes a successful run of the emitted checkpoint instruction (`process_pair_forest_checkpoint_with_runtime_v1 .. = .ok (.Ok (), out)`) and the withdrawal's accounts `raw` with
`raw 0` the master account and `raw 1` the checkpoint account the run was given. Through `checkpoint_run_stored60` (the writer) and `load_relative60` (the reader, with the master and checkpoint values as parameters) it proves:
the master value the withdrawal reads is `{ mv with has_checkpoint := true, next_checkpoint_sequence := nx, last_checkpoint_lane_sequences := laneSeq }` and its image is `planned.next_master_image`, the image the checkpoint wrote;
the checkpoint value it reads is `Stored59 G pool deployment bump seq laneSeq` and its image is `planned.checkpoint_image`; its anchor root is `G` (the `hg : ckr = anr` of the tower is instantiated at `G = G`);
the PDA observation of the checkpoint account (`CheckpointSeeds19` of the stored master bytes, sequence and bump) holds for the key of the checkpoint account; and `load_terminal_inputs_v1` succeeds under the load observations `ObsLoad19`.
It does not say that a real run satisfies the premises listed in the statement (decode of the lanes, the observations of the run, the withdrawal's lane and request), nor anything about the stages after the load. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix60
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash57 AspisRefine.PoolHash59 AspisRefine.PoolHash60
attribute [local instance] Classical.propDecidable

theorem master_eq60 (mv : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (mint tokenBytes registry authority binding : Array U8 32#usize)
    (hmint : mv.identity.asset_mint = mint) (htok : mv.identity.token_program = tokenBytes)
    (hasset : mv.identity.asset_id = 1#u32)
    (hpol : mv.verifier_policy = ⟨0#u8,registry,authority,binding⟩) (hmask : mv.initialized_lane_mask = 255#u8)
    (nx : U64) (laneSeq : Array U64 8#usize) :
    ({ mv with has_checkpoint := true, next_checkpoint_sequence := nx, last_checkpoint_lane_sequences := laneSeq } :
      aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1) =
    MasterValue60 mv.identity.pool mint tokenBytes mv.identity.deployment_domain registry authority binding 1#u32 mv.bump nx laneSeq := by
  obtain ⟨b, ⟨p, m, t, a, d⟩, ⟨mo, r, au, bi⟩, mk, hc, n0, ls⟩ := mv
  simp only at hmint htok hasset hpol hmask ⊢
  subst hmint htok hasset hmask
  injection hpol with h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem nx_nonzero60 (a nx : U64) (h : U64.checked_add a 1#u64 = some nx) : nx ≠ 0#u64 := by
  have := U64.checked_add_bv_spec a 1#u64
  rw [h] at this
  intro hz
  subst hz
  have h1 := this.2.1
  simp at h1

theorem joint_load60 (eachRef : AspisContracts.CoreArraySliceOps.arrayEachRef59)
    (mapRow : AspisContracts.CoreArraySliceOps.arrayMapPool59) (fixed : Fixed10) (masterCodec : MasterCodecGoal60)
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
  obtain ⟨ai, ai1, lanes, planned, len, mv, ls, G, addr, bump, laneSeq, nx, hai, hai1, key, hmk, hck', hwrite, hm, hl, glob,
    haddr, hck, hlane, hnx, hnm⟩ := checkpoint_run_stored60 eachRef mapRow fixed.1 inst pool accounts data rent r0 out h
  have e0 : ai = raw 0 := by rw [hai] at hraw0; exact Result.ok_injective hraw0
  have e1 : ai1 = raw 1 := by rw [hai1] at hraw1; exact Result.ok_injective hraw1
  subst e0 e1
  refine ⟨planned, len, lanes, mv, ls, G, addr, bump, laneSeq, nx, key, hm, hl, hwrite, glob, hlane, hnx, ?_⟩
  intro hmb hmint htok hasset hpol hmask hseqB hlseqB hGc hnz
  have nxNZ := nx_nonzero60 _ _ hnx
  obtain ⟨wire, requestImage, masterImage, checkpointImage, laneImage, inputs, _, hmaster, hcheck, mEnc, _, _, _, _, _, _, _, _, _, _, _, _,
    cEnc, hload⟩ := load_relative60 mv.next_checkpoint_sequence laneSeq nx laneSeq hseqB hlseqB nxNZ hlseqB masterCodec
      G nul chg G rfl hGc nulC chgC hGc pool token loader system raw programBytes mv.identity.pool mint tokenBytes
      mv.identity.deployment_domain registry authority binding checkpointBytes destination profile release mv.bump bump laneBump hints empty tree
      emptyOk indexTwo canonical nodes shape fixed (AspisRefine.BorrowFix25.closed_groups25.1) hnz
  have hmEq := master_eq60 mv mint tokenBytes registry authority binding hmint htok hasset hpol hmask nx laneSeq
  have hstored : inputs.checkpoint = Stored59 G mv.identity.pool mv.identity.deployment_domain bump mv.next_checkpoint_sequence laneSeq := by
    rw [hcheck]; rfl
  refine ⟨wire, requestImage, masterImage, checkpointImage, laneImage, inputs, ?_, hstored, ?_, ?_, ?_, ?_, hload⟩
  · rw [hmaster, ← hmEq]
  · rw [← hmEq] at mEnc
    have := hnm.symm.trans mEnc
    have := Result.ok_injective this
    injection this with this
    exact this.symm
  · rw [hstored] at cEnc
    have := hck.symm.trans cEnc
    have := Result.ok_injective this
    injection this with this
    exact this.symm
  · rw [hstored]; rfl
  · rw [hstored]
    have := same_account59 fixed.2.2.2.2.2.2.2.2.2.1 fixed.2.2.2.2.2.2.2.2.1 pool (raw 0).key mv.identity.pool hmb
      mv.next_checkpoint_sequence addr bump haddr
    rw [key]
    exact this

#print axioms master_eq60
#print axioms nx_nonzero60
#print axioms joint_load60
end AspisRefine.BorrowFix60
end
