import AspisBlitzRustNV4Scan
import AspisBlitzRustNV4Recon

/-! Part 3 (JOB nv4b): Splits `r1_pool_adapter.owned.validate_asq8` into its
call sequence (`authenticate_invariant_release_registry`,
`authenticate_asq8_accounts`, `validate_asq8`) on abstract `d : HonestSpend.Data`,
taking the `nv4a` account/registry/statement checks as hypotheses in the exact
shape of `AspisBlitzRustNV3Final.draft.lean:554-829`. -/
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

/-! ### Local byte-array, pubkey, and request-size helpers -/

private theorem spec_res_asq8 {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ a, m = .ok a ∧ p a := by
  cases hm : m with
  | ret a => exact ⟨a, rfl, by simpa [hm] using h⟩
  | vis e k => simp [hm] at h
  | div => simp [hm] at h

private theorem byte_slice_eq_asq8 (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = .ok (decide (a = b)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b (by
    intro x y; simp)
  obtain ⟨out, he, hp⟩ := spec_res_asq8 hs
  rw [he]
  cases out <;> simp_all

private theorem byte_array_eq_asq8 {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      .ok (decide (a.val = b.val)) := by
  have hs := byte_slice_eq_asq8 (Array.to_slice a) (Array.to_slice b)
  simpa only [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
    Array.to_slice, Slice.eq_iff, Slice.length, Array.length, Slice.from, Slice.val,
    Data.ListN.ListN.from_to_inverse] using hs

private theorem byte_array_ne_self_asq8 {n : Usize} (a : Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a = .ok false := by
  simp [core.array.equality.PartialEqArray.ne, byte_array_eq_asq8, bind_tc_eq]

private theorem pubkey_ne_of_eq_true_asq8 (a b : solana_pubkey.Pubkey)
    (heq : solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b = .ok true) :
    core.cmp.impls.PartialEqShared.ne solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a b =
      .ok false := by
  simp [core.cmp.impls.PartialEqShared.ne, solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, heq, bind_tc_eq]

private theorem pubkey_ne_direct_of_eq_true_asq8 (a b : solana_pubkey.Pubkey)
    (heq : solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b = .ok true) :
    solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.ne a b = .ok false := by
  simp [core.cmp.PartialEq.ne.default, heq, bind_tc_eq]

private theorem pubkey_ne_trait_of_eq_true_asq8 (a b : solana_pubkey.Pubkey)
    (heq : solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b = .ok true) :
    core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a b =
      .ok false := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey, heq, bind_tc_eq]

private theorem usize_mul_res_asq8 (x y z : Usize) (h : x.val * y.val = z.val) :
    (x * y : Result Usize) = .ok z := by
  change UScalar.mul x y = _
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt
  rw [h]
  have hz : z.val < 2 ^ System.Platform.numBits := UScalar.hBounds z
  simp [hz, Result.ofOption]
  congr 1

private theorem nv_request_bytes_asq8 :
    POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES = .ok 388#usize := by
  rw [POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES]
  rw [usize_mul_res_asq8 3#usize 32#usize 96#usize (by decide)]
  simp only [bind_ok]
  rw [Parser.usize_add_result 8#usize 96#usize 104#usize (by decide)]
  simp only [bind_ok, POOL_V1_PAYMENT_STATEMENT_BYTES]
  exact Parser.usize_add_result 104#usize 284#usize 388#usize (by decide)

/-! ### Piece 1: `authenticate_invariant_release_registry` from parts -/

theorem nv_authenticate_invariant_release_registry_of_parts
    (d : HonestSpend.Data)
    (ckpt lane : Array U8 32#usize)
    (verifier_program pool_program registry_program asset_mint : solana_pubkey.Pubkey)
    (poolId regId : Array U8 32#usize)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (bMaster : U8)
    (masterVec regVec entryVec : alloc.vec.Vec U8)
    (hIds : ProgramIdsPositive poolId regId)
    (hBytes : PubkeyBytesPositiveOf d ckpt lane verifier_program pool_program registry_program asset_mint
      poolId regId keys)
    (hro4 : r1_pool_adapter.owned.require_readonly_account
      (nvOwnedAccount (keys 4) registry_program (alloc.vec.Vec.len regVec) regVec)
      registry_program = .ok (.Ok ()))
    (hAuthRegV1 : r1_pool_adapter.owned.authenticate_release_registry_v1 verifier_program
      (nvOwnedAccount (keys 1) pool_program (alloc.vec.Vec.len masterVec) masterVec)
      (nvMasterOf d regId bMaster)
      (nvOwnedAccount (keys 4) registry_program (alloc.vec.Vec.len regVec) regVec)
      (nvOwnedAccount (keys 5) registry_program (alloc.vec.Vec.len entryVec) entryVec)
      0#u64 registry_program = .ok (.Ok ())) :
    r1_pool_adapter.owned.authenticate_invariant_release_registry
      verifier_program pool_program
      (nvOwnedAccount (keys 1) pool_program (alloc.vec.Vec.len masterVec) masterVec)
      (nvMasterOf d regId bMaster)
      (nvOwnedAccount (keys 4) registry_program (alloc.vec.Vec.len regVec) regVec)
      (nvOwnedAccount (keys 5) registry_program (alloc.vec.Vec.len entryVec) entryVec)
      0#u64 = .ok (.Ok ()) := by
  have hpol : validate_verifier_policy_v1 (nvMasterOf d regId bMaster).verifier_policy =
      .ok (.Ok ()) :=
    nv_validate_verifier_policy_gen regId r1_pool_adapter.AUDIT_POLICY_BINDING
      hIds.2.2 nv_audit_policy_binding_nonzero
  have hflags : (nvMasterOf d regId bMaster).verifier_policy.flags = 1#u8 := rfl
  have hregp : (nvMasterOf d regId bMaster).verifier_policy.registry_program = regId := rfl
  have hrega : (nvMasterOf d regId bMaster).verifier_policy.registry_authority =
      Array.repeat 32#usize 0#u8 := rfl
  have hpolb : (nvMasterOf d regId bMaster).verifier_policy.policy_binding =
      r1_pool_adapter.AUDIT_POLICY_BINDING := rfl
  have hand1 : (1#u8 &&& 1#u8) = 1#u8 := by decide
  have hand2 : (1#u8 &&& 2#u8) = 0#u8 := by decide
  have h1ne0 : ¬ (1#u8 = 0#u8) := by decide
  have h1beq0 : (1#u8 == 0#u8) = false := by decide
  have h0bne0 : (0#u8 != 0#u8) = false := by decide
  unfold r1_pool_adapter.owned.authenticate_invariant_release_registry
  simp! only [hIds.1, hIds.2.1, hBytes.2.1, hBytes.2.2.2.2.1,
    nv_policy_registry_flag, nv_policy_deployment_flag,
    hpol, hflags, hregp, hrega, hpolb, hand1, hand2, h1ne0, h1beq0, h0bne0,
    hro4, hAuthRegV1,
    byte_array_ne_self_asq8,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, lift,
    bne_self_eq_false, Bool.false_eq_true, Bool.not_true, Bool.not_false,
    Bool.false_or, Bool.or_false, ite_false, ite_true, eq_self_iff_true, ↓reduceIte]

/-! ### Piece 2: `authenticate_asq8_accounts` from parts -/

theorem nv_authenticate_asq8_accounts_of_parts
    (d : HonestSpend.Data)
    (ckpt lane : Array U8 32#usize)
    (verifier_program pool_program registry_program asset_mint : solana_pubkey.Pubkey)
    (poolId regId : Array U8 32#usize)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (bMaster bReg bEntry bCkpt bLane : U8)
    (afterstateArr : Array U8 688#usize)
    (masterVec ckptVec laneVec regVec entryVec verifierCkptVec : alloc.vec.Vec U8)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
    (hEq : PubkeyEqPositive verifier_program pool_program registry_program keys)
    (hBytes : PubkeyBytesPositiveOf d ckpt lane verifier_program pool_program registry_program asset_mint
      poolId regId keys)
    (hPda : PubkeyPdaPositiveOf d pool_program registry_program keys bMaster bReg bEntry bCkpt bLane)
    (hro0 : r1_pool_adapter.owned.require_readonly_buffer
      (nvOwnedAccount (keys 0) verifier_program 56503#usize
        (nvAcc0VecOf d afterstateArr n0 n1 n2)) = .ok (.Ok ()))
    (hvc6 : r1_pool_adapter.owned.require_verifier_checkpoint
      (nvOwnedAccount (keys 6) verifier_program 1768#usize verifierCkptVec)
      verifier_program false = .ok (.Ok ()))
    (hro1 : r1_pool_adapter.owned.require_readonly_account
      (nvOwnedAccount (keys 1) pool_program (alloc.vec.Vec.len masterVec) masterVec)
      pool_program = .ok (.Ok ()))
    (hro2 : r1_pool_adapter.owned.require_readonly_account
      (nvOwnedAccount (keys 2) pool_program (alloc.vec.Vec.len ckptVec) ckptVec)
      pool_program = .ok (.Ok ()))
    (hro3 : r1_pool_adapter.owned.require_readonly_account
      (nvOwnedAccount (keys 3) pool_program (alloc.vec.Vec.len laneVec) laneVec)
      pool_program = .ok (.Ok ()))
    (hdist : r1_pool_adapter.owned.require_distinct_seven
      (Array.make 7#usize [
        nvOwnedAccount (keys 0) verifier_program 56503#usize (nvAcc0VecOf d afterstateArr n0 n1 n2),
        nvOwnedAccount (keys 1) pool_program (alloc.vec.Vec.len masterVec) masterVec,
        nvOwnedAccount (keys 2) pool_program (alloc.vec.Vec.len ckptVec) ckptVec,
        nvOwnedAccount (keys 3) pool_program (alloc.vec.Vec.len laneVec) laneVec,
        nvOwnedAccount (keys 4) registry_program (alloc.vec.Vec.len regVec) regVec,
        nvOwnedAccount (keys 5) registry_program (alloc.vec.Vec.len entryVec) entryVec,
        nvOwnedAccount (keys 6) verifier_program 1768#usize verifierCkptVec]) = .ok (.Ok ()))
    (hDecMaster : r1_pool_adapter.decode_master_box (alloc.vec.Vec.deref masterVec) =
      .ok (.Ok (nvMasterOf d regId bMaster)))
    (hDecCkpt : r1_pool_adapter.decode_checkpoint_box (alloc.vec.Vec.deref ckptVec) =
      .ok (.Ok (nvCheckpointOf d bCkpt)))
    (hDecLane : r1_pool_adapter.decode_lane_from_pool_release (alloc.vec.Vec.deref laneVec) =
      .ok (.Ok (nvLaneOf d bLane)))
    (hAuthReg : r1_pool_adapter.owned.authenticate_invariant_release_registry
      verifier_program pool_program
      (nvOwnedAccount (keys 1) pool_program (alloc.vec.Vec.len masterVec) masterVec)
      (nvMasterOf d regId bMaster)
      (nvOwnedAccount (keys 4) registry_program (alloc.vec.Vec.len regVec) regVec)
      (nvOwnedAccount (keys 5) registry_program (alloc.vec.Vec.len entryVec) entryVec)
      0#u64 = .ok (.Ok ())) :
    r1_pool_adapter.owned.authenticate_asq8_accounts verifier_program
      (nvAccountsSliceOf d verifier_program pool_program registry_program keys
        afterstateArr masterVec ckptVec laneVec regVec entryVec verifierCkptVec n0 n1 n2)
      pool_program (nvOutputLane d) 0#u64 =
      .ok (.Ok {
        master_account := bytes32Of d.pool
        checkpoint_account := ckpt
        selected_lane_account := lane
        master := nvMasterOf d regId bMaster
        checkpoint := nvCheckpointOf d bCkpt
        selected_lane := nvLaneOf d bLane
        live_snapshot := nvLiveSnapshot d }) := by
  let accs := nvAccountsSliceOf d verifier_program pool_program registry_program keys
    afterstateArr masterVec ckptVec laneVec regVec entryVec verifierCkptVec n0 n1 n2
  have hlen7 : Slice.len accs = 7#usize := by
    apply UScalar.val_eq_imp; simp [accs, nvAccountsSliceOf, Slice.len]
  have ha0 : Slice.index_usize accs 0#usize =
      .ok (nvOwnedAccount (keys 0) verifier_program 56503#usize
        (nvAcc0VecOf d afterstateArr n0 n1 n2)) := by
    simp [accs, nvAccountsSliceOf, Slice.index_usize]
  have ha1 : Slice.index_usize accs 1#usize =
      .ok (nvOwnedAccount (keys 1) pool_program (alloc.vec.Vec.len masterVec) masterVec) := by
    simp [accs, nvAccountsSliceOf, Slice.index_usize]
  have ha2 : Slice.index_usize accs 2#usize =
      .ok (nvOwnedAccount (keys 2) pool_program (alloc.vec.Vec.len ckptVec) ckptVec) := by
    simp [accs, nvAccountsSliceOf, Slice.index_usize]
  have ha3 : Slice.index_usize accs 3#usize =
      .ok (nvOwnedAccount (keys 3) pool_program (alloc.vec.Vec.len laneVec) laneVec) := by
    simp [accs, nvAccountsSliceOf, Slice.index_usize]
  have ha4 : Slice.index_usize accs 4#usize =
      .ok (nvOwnedAccount (keys 4) registry_program (alloc.vec.Vec.len regVec) regVec) := by
    simp [accs, nvAccountsSliceOf, Slice.index_usize]
  have ha5 : Slice.index_usize accs 5#usize =
      .ok (nvOwnedAccount (keys 5) registry_program (alloc.vec.Vec.len entryVec) entryVec) := by
    simp [accs, nvAccountsSliceOf, Slice.index_usize]
  have ha6 : Slice.index_usize accs 6#usize =
      .ok (nvOwnedAccount (keys 6) verifier_program 1768#usize verifierCkptVec) := by
    simp [accs, nvAccountsSliceOf, Slice.index_usize]
  have hk1 := hEq.1 1 1; simp only [decide_true] at hk1
  have hk2 := hEq.1 2 2; simp only [decide_true] at hk2
  have hk3 := hEq.1 3 3; simp only [decide_true] at hk3
  have hk1ne := pubkey_ne_of_eq_true_asq8 _ _ hk1
  have hk1ne' := pubkey_ne_direct_of_eq_true_asq8 _ _ hk1
  have hk1ne'' := pubkey_ne_trait_of_eq_true_asq8 _ _ hk1
  have hk2ne := pubkey_ne_of_eq_true_asq8 _ _ hk2
  have hk2ne' := pubkey_ne_direct_of_eq_true_asq8 _ _ hk2
  have hk2ne'' := pubkey_ne_trait_of_eq_true_asq8 _ _ hk2
  have hk3ne := pubkey_ne_of_eq_true_asq8 _ _ hk3
  have hk3ne' := pubkey_ne_direct_of_eq_true_asq8 _ _ hk3
  have hk3ne'' := pubkey_ne_trait_of_eq_true_asq8 _ _ hk3
  have hmb : (nvMasterOf d regId bMaster).bump = bMaster := rfl
  have hmid_pool : (nvMasterOf d regId bMaster).identity.pool = bytes32Of d.pool := rfl
  have hmid_mint : (nvMasterOf d regId bMaster).identity.asset_mint = nvAssetMintBytes := rfl
  have hmid_dom : (nvMasterOf d regId bMaster).identity.deployment_domain = bytes32Of d.domain := rfl
  have hmask : (nvMasterOf d regId bMaster).initialized_lane_mask =
      POOL_V1_PAIR_FOREST_ALL_LANES_MASK := rfl
  have hhasckpt : (nvMasterOf d regId bMaster).has_checkpoint = true := rfl
  have hnextckpt : (nvMasterOf d regId bMaster).next_checkpoint_sequence = 1#u64 := rfl
  have hcb : (nvCheckpointOf d bCkpt).bump = bCkpt := rfl
  have hcm : (nvCheckpointOf d bCkpt).master = bytes32Of d.pool := rfl
  have hcd : (nvCheckpointOf d bCkpt).deployment_domain = bytes32Of d.domain := rfl
  have hcs : (nvCheckpointOf d bCkpt).checkpoint_sequence = 0#u64 := rfl
  have hlb : (nvLaneOf d bLane).bump = bLane := rfl
  have hlm : (nvLaneOf d bLane).master = bytes32Of d.pool := rfl
  have hli : (nvLaneOf d bLane).lane_id = nvOutputLane d := rfl
  have hlt_nli : (nvLaneOf d bLane).tree.next_leaf_index = 0#u64 := rfl
  have hlt_root : (nvLaneOf d bLane).tree.root = emptyRoot20Rust := rfl
  have hlt_front : (nvLaneOf d bLane).tree.frontier = emptyRootsRust := rfl
  have hoa_data : ∀ k o len v,
      r1_pool_adapter.owned.OwnedAccount.data (nvOwnedAccount k o len v) =
        .ok (.Ok (alloc.vec.Vec.deref v)) := fun _ _ _ _ => rfl
  have hoa_key : ∀ k o len v,
      r1_pool_adapter.owned.OwnedAccount.impl.key (nvOwnedAccount k o len v) =
        .ok k := fun _ _ _ _ => rfl
  change r1_pool_adapter.owned.authenticate_asq8_accounts verifier_program accs
    pool_program (nvOutputLane d) 0#u64 = _
  unfold r1_pool_adapter.owned.authenticate_asq8_accounts
  simp! only [hlen7, ha0, ha1, ha2, ha3, ha4, ha5, ha6,
    hro0, hvc6, hro1, hro2, hro3, hdist,
    hoa_data, hoa_key,
    hDecMaster, hDecCkpt, hDecLane,
    hAuthReg,
    hBytes.2.2.1, hBytes.2.2.2.2.2.1, hBytes.2.2.2.2.2.2.1, hBytes.2.2.2.2.2.2.2.1,
    hBytes.2.2.2.2.2.2.2.2.1, hBytes.2.2.2.2.2.2.2.2.2,
    hPda.1, hPda.2.2.2.1, hPda.2.2.2.2,
    hk1ne, hk1ne', hk1ne'', hk2ne, hk2ne', hk2ne'', hk3ne, hk3ne', hk3ne'',
    byte_array_ne_self_asq8,
    hmb, hmid_pool, hmid_mint, hmid_dom, hmask, hhasckpt, hnextckpt,
    hcb, hcm, hcd, hcs, hlb, hlm, hli, hlt_nli, hlt_root, hlt_front,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, lift,
    bne_self_eq_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    Bool.false_or, Bool.or_false, ite_false, ite_true, eq_self_iff_true, ↓reduceIte]
  rfl

/-! ### Piece 3: `validate_asq8` from parts -/

theorem nv_validate_asq8_of_parts
    (d : HonestSpend.Data)
    (ckpt lane : Array U8 32#usize)
    (verifier_program pool_program registry_program asset_mint : solana_pubkey.Pubkey)
    (poolId regId : Array U8 32#usize)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (bMaster bReg bEntry bCkpt bLane : U8)
    (reqTail : List U8) (htail : reqTail.length = 384)
    (afterstateArr : Array U8 688#usize)
    (masterVec ckptVec laneVec regVec entryVec verifierCkptVec : alloc.vec.Vec U8)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
    (hIds : ProgramIdsPositive poolId regId)
    (hEq : PubkeyEqPositive verifier_program pool_program registry_program keys)
    (hBytes : PubkeyBytesPositiveOf d ckpt lane verifier_program pool_program registry_program asset_mint
      poolId regId keys)
    (hPda : PubkeyPdaPositiveOf d pool_program registry_program keys bMaster bReg bEntry bCkpt bLane)
    (hDecReq : decode_pool_v1_pair_forest_terminal_request_v1 (nvReqData reqTail htail) =
      .ok (.Ok (nvRequestOf d poolId)))
    (hDecMaster : r1_pool_adapter.decode_master_box (alloc.vec.Vec.deref masterVec) =
      .ok (.Ok (nvMasterOf d regId bMaster)))
    (hDecCkpt : r1_pool_adapter.decode_checkpoint_box (alloc.vec.Vec.deref ckptVec) =
      .ok (.Ok (nvCheckpointOf d bCkpt)))
    (hDecLane : r1_pool_adapter.decode_lane_from_pool_release (alloc.vec.Vec.deref laneVec) =
      .ok (.Ok (nvLaneOf d bLane)))
    (hDecAfter : decode_pool_v1_pair_verified_afterstate_v1 (Array.to_slice afterstateArr) =
      .ok (.Ok (nvAfterstate d)))
    (hEncAfter : encode_pool_v1_pair_verified_afterstate_v1 (nvAfterstate d) =
      .ok (.Ok afterstateArr))
    (hValidStmt : validate_pool_v1_pair_forest_terminal_statement_v1 (nvStatementWith d ckpt lane) =
      .ok (.Ok ()))
    (hro0 : r1_pool_adapter.owned.require_readonly_buffer
      (nvOwnedAccount (keys 0) verifier_program 56503#usize
        (nvAcc0VecOf d afterstateArr n0 n1 n2)) = .ok (.Ok ()))
    (hvc6 : r1_pool_adapter.owned.require_verifier_checkpoint
      (nvOwnedAccount (keys 6) verifier_program 1768#usize verifierCkptVec)
      verifier_program false = .ok (.Ok ()))
    (hro1 : r1_pool_adapter.owned.require_readonly_account
      (nvOwnedAccount (keys 1) pool_program (alloc.vec.Vec.len masterVec) masterVec)
      pool_program = .ok (.Ok ()))
    (hro2 : r1_pool_adapter.owned.require_readonly_account
      (nvOwnedAccount (keys 2) pool_program (alloc.vec.Vec.len ckptVec) ckptVec)
      pool_program = .ok (.Ok ()))
    (hro3 : r1_pool_adapter.owned.require_readonly_account
      (nvOwnedAccount (keys 3) pool_program (alloc.vec.Vec.len laneVec) laneVec)
      pool_program = .ok (.Ok ()))
    (hro4 : r1_pool_adapter.owned.require_readonly_account
      (nvOwnedAccount (keys 4) registry_program (alloc.vec.Vec.len regVec) regVec)
      registry_program = .ok (.Ok ()))
    (hdist : r1_pool_adapter.owned.require_distinct_seven
      (Array.make 7#usize [
        nvOwnedAccount (keys 0) verifier_program 56503#usize (nvAcc0VecOf d afterstateArr n0 n1 n2),
        nvOwnedAccount (keys 1) pool_program (alloc.vec.Vec.len masterVec) masterVec,
        nvOwnedAccount (keys 2) pool_program (alloc.vec.Vec.len ckptVec) ckptVec,
        nvOwnedAccount (keys 3) pool_program (alloc.vec.Vec.len laneVec) laneVec,
        nvOwnedAccount (keys 4) registry_program (alloc.vec.Vec.len regVec) regVec,
        nvOwnedAccount (keys 5) registry_program (alloc.vec.Vec.len entryVec) entryVec,
        nvOwnedAccount (keys 6) verifier_program 1768#usize verifierCkptVec]) = .ok (.Ok ()))
    (hAuthRegV1 : r1_pool_adapter.owned.authenticate_release_registry_v1 verifier_program
      (nvOwnedAccount (keys 1) pool_program (alloc.vec.Vec.len masterVec) masterVec)
      (nvMasterOf d regId bMaster)
      (nvOwnedAccount (keys 4) registry_program (alloc.vec.Vec.len regVec) regVec)
      (nvOwnedAccount (keys 5) registry_program (alloc.vec.Vec.len entryVec) entryVec)
      0#u64 registry_program = .ok (.Ok ())) :
    let c := nvCtxOf d verifier_program pool_program registry_program keys
      reqTail htail afterstateArr masterVec ckptVec laneVec regVec entryVec verifierCkptVec n0 n1 n2
    r1_pool_adapter.owned.validate_asq8 c.program_id c.accounts c.data c.current_slot =
      .ok (.Ok { statement := nvStatementWith d ckpt lane, proof_length := 55815#usize }) := by
  dsimp only [nvCtxOf]
  have hScan := nv_scan_proof_buffer d afterstateArr n0 n1 n2 hDecAfter hEncAfter
  have hRecon := nv_reconstruct_statement d ckpt lane poolId regId bMaster bCkpt bLane hValidStmt
  have hAuthReg := nv_authenticate_invariant_release_registry_of_parts d ckpt lane
    verifier_program pool_program registry_program asset_mint poolId regId keys bMaster
    masterVec regVec entryVec hIds hBytes hro4 hAuthRegV1
  have hAuth := nv_authenticate_asq8_accounts_of_parts d ckpt lane
    verifier_program pool_program registry_program asset_mint poolId regId keys
    bMaster bReg bEntry bCkpt bLane afterstateArr masterVec ckptVec laneVec regVec entryVec
    verifierCkptVec n0 n1 n2 hEq hBytes hPda hro0 hvc6 hro1 hro2 hro3 hdist
    hDecMaster hDecCkpt hDecLane hAuthReg
  have hOutLane := nv_output_lane_ok d
  have hReqLen : Slice.len (nvReqData reqTail htail) = 388#usize := by
    apply UScalar.val_eq_imp
    simp only [Slice.len, nvReqData, Slice.from_val, List.length_append,
      POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC.property, htail]
    scalar_tac
  have hreq_vp : (nvRequestOf d poolId).verifier_profile = r1_pool_adapter.PROFILE_BINDING := rfl
  have hreq_vr : (nvRequestOf d poolId).verifier_release = r1_pool_adapter.RELEASE_BINDING := rfl
  have hreq_pp : (nvRequestOf d poolId).pool_program = poolId := rfl
  have hreq_pub : (nvRequestOf d poolId).«public» = .Withdrawal (nvWithdrawalPub d) := rfl
  have hAccLen7 : Slice.len (nvAccountsSliceOf d verifier_program pool_program registry_program keys
      afterstateArr masterVec ckptVec laneVec regVec entryVec verifierCkptVec n0 n1 n2) = 7#usize := by
    apply UScalar.val_eq_imp; rfl
  have hAcc0Idx : Slice.index_usize (nvAccountsSliceOf d verifier_program pool_program registry_program keys
      afterstateArr masterVec ckptVec laneVec regVec entryVec verifierCkptVec n0 n1 n2) 0#usize =
      .ok (nvOwnedAccount (keys 0) verifier_program 56503#usize
        (nvAcc0VecOf d afterstateArr n0 n1 n2)) := by
    simp [nvAccountsSliceOf, Slice.index_usize, Slice.getElem?_Usize_eq]
  have h7ne0 : ¬ (7#usize = 0#usize) := by decide
  unfold r1_pool_adapter.owned.validate_asq8
  rw [nv_request_bytes_asq8]
  simp! only [hReqLen, hDecReq, hreq_vp, hreq_vr, hreq_pp, hreq_pub,
    hIds.1, hBytes.1,
    PoolV1PairForestTerminalPaymentV1.nullifier, nvWithdrawalPub,
    hOutLane,
    hAuth, hAccLen7, h7ne0, hAcc0Idx,
    r1_pool_adapter.owned.OwnedAccount.data, nvOwnedAccount,
    hScan, hRecon,
    byte_array_ne_self_asq8,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, lift,
    bne_self_eq_false, Bool.false_eq_true, Bool.not_true, Bool.false_or, Bool.or_false,
    ite_false, ite_true, eq_self_iff_true, ↓reduceIte]

#check @nv_authenticate_invariant_release_registry_of_parts
#check @nv_authenticate_asq8_accounts_of_parts
#check @nv_validate_asq8_of_parts
#print axioms nv_authenticate_invariant_release_registry_of_parts
#print axioms nv_authenticate_asq8_accounts_of_parts
#print axioms nv_validate_asq8_of_parts
end AspisBlitzRustNV
end
