import AspisBlitzRustNV5Asq8

/-! Step 2 of JOB nv5: `nv_callerInputs`, `nv_entryImage` (via
`AspisBlitzRustClean.entryImage_of_positive_contracts` with `nv_validate_asq8` proved),
and `nv_entryTransitionConsistent`, all on abstract `d : HonestSpend.Data`.
All tactic proofs operate on abstract parameters (`c`, `reqTail`, `afterstateArr`, `a0..a6`)
so no concrete wire vector is ever unfolded by `simp!`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Join AspisRefine.Semantic
open AspisBlitzRustConv AspisBlitzRustConvW5 AspisBlitzRustConvW14 AspisBlitzRustConvW15 AspisBlitzRustClean
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_forest_terminal
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_terminal
open aspis_statement.pool_v1.verifier_registry
open aspis_statement.pool_v1.format
open aspis_statement.pool_v1.incremental_merkle
attribute [local instance] Classical.propDecidable

private theorem slice7_val_len {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α)
    (h : [a0, a1, a2, a3, a4, a5, a6].length ≤ Usize.max) :
    (Slice.from [a0, a1, a2, a3, a4, a5, a6] h).val.length = 7 := rfl

private theorem slice7_index0 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α)
    (h : [a0, a1, a2, a3, a4, a5, a6].length ≤ Usize.max) :
    Slice.index_usize (Slice.from [a0, a1, a2, a3, a4, a5, a6] h) 0#usize = .ok a0 := by
  simp [Slice.index_usize]

private theorem slice7_index6 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α)
    (h : [a0, a1, a2, a3, a4, a5, a6].length ≤ Usize.max) :
    Slice.index_usize (Slice.from [a0, a1, a2, a3, a4, a5, a6] h) 6#usize = .ok a6 := by
  simp [Slice.index_usize]

private theorem nv_req_len_gen (reqTail : List U8) (htail : reqTail.length = 384) :
    (nvReqData reqTail htail).val.length = 388 := by
  simp only [nvReqData, Slice.from_val, List.length_append,
    POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC.property, htail]
  scalar_tac

private theorem nv_req_magic_gen (reqTail : List U8) (htail : reqTail.length = 384) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (nvReqData reqTail htail) { «end» := 4#usize } =
      .ok (some (Array.to_slice POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC)) := by
  simp only [core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get, Slice.subslice, Slice.length,
    nv_req_len_gen]
  split_ifs with hcond
  · congr 2
    apply (Slice.eq_iff _ _).mpr
    simp only [Slice.from_val, Array.to_slice, nvReqData, List.slice, List.drop_zero]
    have h4 : (4#usize).val = 4 := by scalar_tac
    rw [h4, List.take_left' (by rw [POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC.property]; scalar_tac)]
  · exfalso; apply hcond; scalar_tac

private theorem nv_acc0_len_gen (d : HonestSpend.Data) (afterstateArr : Array U8 688#usize)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    (alloc.vec.Vec.deref (nvAcc0VecOf d afterstateArr n0 n1 n2)).val.length = 56503 := by
  rw [vec_deref_val_nv, nvAcc0VecOf, alloc.vec.Vec.from_val, List.length_append,
    afterstateArr.property, nv_proofSlice_len]
  scalar_tac

private theorem nv_acc0_proof_slice_gen (d : HonestSpend.Data) (afterstateArr : Array U8 688#usize)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (alloc.vec.Vec.deref (nvAcc0VecOf d afterstateArr n0 n1 n2))
      { start := 688#usize, «end» := 56503#usize } = .ok (nvProofSlice d n0 n1 n2) := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    Slice.length, nv_acc0_len_gen]
  split_ifs with hcond
  · congr 1
    apply (Slice.eq_iff _ _).mpr
    simp only [Slice.from_val, vec_deref_val_nv, nvAcc0VecOf, alloc.vec.Vec.from_val, List.slice]
    have h688 : (688#usize).val = 688 := by scalar_tac
    have h56503 : (56503#usize).val = 56503 := by scalar_tac
    have ha : afterstateArr.val.length = 688 := by rw [afterstateArr.property]; scalar_tac
    rw [h688, h56503, List.drop_left' ha]
    exact List.take_of_length_le (by rw [nv_proofSlice_len])
  · exfalso; apply hcond; scalar_tac

private theorem callerInputs_of_positive_contracts
    (c : EntryContext) (val : r1_pool_adapter.ValidatedAsqa)
    (pub : Join.Public) (proof : Slice U8)
    (oa0 oa6 : r1_pool_adapter.owned.OwnedAccount) (acc0Data acc6Data : Slice U8)
    (hOptEq : OptionSliceU8EqPositive)
    (hValAsq8 : ValidateAsq8Positive c val)
    (hAccLen : c.accounts.val.length = 7)
    (hMagic : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) c.data
      { «end» := 4#usize } = .ok (some (Array.to_slice
        POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC)))
    (hAcc0 : Slice.index_usize c.accounts 0#usize = .ok oa0)
    (hAcc0Data : r1_pool_adapter.owned.OwnedAccount.data oa0 = .ok (.Ok acc0Data))
    (hAcc6 : Slice.index_usize c.accounts 6#usize = .ok oa6)
    (hAcc6Data : r1_pool_adapter.owned.OwnedAccount.data oa6 = .ok (.Ok acc6Data))
    (hProofLen : val.proof_length = 55815#usize)
    (hAcc0Len : acc0Data.val.length = 56503)
    (hProofSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      acc0Data { start := 688#usize, «end» := 56503#usize } = .ok proof)
    (hValidStmt : validate_pool_v1_pair_forest_terminal_statement_v1 val.statement = .ok (.Ok ()))
    (hSemPub : PoolV1PairForestTerminalStatementV1.semantic_public val.statement = .ok pub) :
    callerInputs c = .ok (.Ok (val.statement, pub, proof)) := by
  unfold ValidateAsq8Positive at hValAsq8
  change entry (fun s pub proof => .ok (.Ok (s, pub, proof)))
    c.program_id c.accounts c.data c.current_slot = .ok (.Ok (val.statement, pub, proof))
  unfold entry
  dsimp only
  have hlen7 : Slice.len c.accounts = 7#usize := by
    apply UScalar.val_eq_imp
    simpa [Slice.len] using hAccLen
  have hidx_magic : core.array.Array.index
      (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC () =
      .ok (Array.to_slice POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC) := by
    simp! only [core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice,
      core.slice.index.SliceIndexRangeFullSlice.index]
  have hne_magic : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption
        (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)))
      (some (Array.to_slice POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC))
      (some (Array.to_slice POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC)) = .ok false := by
    change (do let b ← core.option.Option.Insts.CoreCmpPartialEqOption.eq
                 (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8))
                 (some (Array.to_slice POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC))
                 (some (Array.to_slice POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC))
               Result.ok (!b)) = .ok false
    rw [hOptEq]; simp only [bind_tc_eq, bind_ok]; rfl
  have hadd : Usize.checked_add 688#usize 55815#usize = some 56503#usize :=
    AspisRefine.Messages.checked_add_small 688#usize 55815#usize (by scalar_tac)
  have hlen0 : Slice.len acc0Data = 56503#usize := by
    apply UScalar.val_eq_imp
    simpa [Slice.len] using hAcc0Len
  simp! only [hlen7, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hMagic, bind_tc_eq, pure_tc_eq, bind_ok, hidx_magic, hne_magic, hValAsq8,
    core.result.Result.Insts.CoreOpsTry.branch,
    hAcc0, hAcc0Data, hAcc6, hAcc6Data,
    nv_afterstate_bytes_eq, hProofLen, hadd, lift,
    hlen0, hValidStmt, core.result.Result.map_err,
    Parser.packed_proof_bytes, hSemPub, hProofSlice]

theorem nv_callerInputs
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (d : HonestSpend.Data)
    (ckpt lane : Array U8 32#usize)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8)
    (hdom : (bytes32Of d.domain).val ≠ List.replicate 32 0#u8)
    (hdest : (bytes32Of d.destination).val ≠ List.replicate 32 0#u8)
    (hckpt : ckpt.val ≠ List.replicate 32 0#u8)
    (hlane : lane.val ≠ List.replicate 32 0#u8)
    (verifier_program pool_program registry_program asset_mint : solana_pubkey.Pubkey)
    (poolId regId : Array U8 32#usize)
    (hpoolId : poolId.val ≠ List.replicate 32 0#u8)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (bMaster bReg bEntry bCkpt bLane : U8)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
    (hOptEq : OptionSliceU8EqPositive)
    (hIds : ProgramIdsPositive poolId regId)
    (hEq : PubkeyEqPositive verifier_program pool_program registry_program keys)
    (hBytes : PubkeyBytesPositiveOf d ckpt lane verifier_program pool_program registry_program asset_mint
      poolId regId keys)
    (hPda : PubkeyPdaPositiveOf d pool_program registry_program keys bMaster bReg bEntry bCkpt bLane)
    (hStd : EntryStdOpaquePositive
      (nvWireAccountsOf d verifier_program pool_program registry_program regId keys
        bMaster bReg bEntry bCkpt bLane n0 n1 n2)
      (nvOwnedAccount (keys 0) verifier_program 56503#usize
        (nvAcc0VecOf d (nvAfterstateWireOf d) n0 n1 n2))) :
    callerInputs
      (nvWireCtxOf d verifier_program pool_program registry_program poolId regId keys
        bMaster bReg bEntry bCkpt bLane n0 n1 n2) =
      .ok (.Ok (nvStatementWith d ckpt lane, nvEmittedPub d, nvProofSlice d n0 n1 n2)) :=
  callerInputs_of_positive_contracts
    (nvWireCtxOf d verifier_program pool_program registry_program poolId regId keys
      bMaster bReg bEntry bCkpt bLane n0 n1 n2)
    { statement := nvStatementWith d ckpt lane, proof_length := 55815#usize }
    (nvEmittedPub d) (nvProofSlice d n0 n1 n2)
    (nvOwnedAccount (keys 0) verifier_program 56503#usize
      (nvAcc0VecOf d (nvAfterstateWireOf d) n0 n1 n2))
    (nvOwnedAccount (keys 6) verifier_program 1768#usize nvVerifierCkptVec)
    (alloc.vec.Vec.deref (nvAcc0VecOf d (nvAfterstateWireOf d) n0 n1 n2))
    (alloc.vec.Vec.deref nvVerifierCkptVec)
    hOptEq
    (nv_validate_asq8 ContractNe d ckpt lane hpool hdom hdest hckpt hlane
      verifier_program pool_program registry_program asset_mint poolId regId hpoolId keys
      bMaster bReg bEntry bCkpt bLane n0 n1 n2 hIds hEq hBytes hPda hStd)
    (slice7_val_len _ _ _ _ _ _ _ _)
    (nv_req_magic_gen (nvReqTailOf d poolId)
      (nvRequestTail_len d r1_pool_adapter.PROFILE_BINDING r1_pool_adapter.RELEASE_BINDING poolId))
    (slice7_index0 _ _ _ _ _ _ _ _)
    rfl
    (slice7_index6 _ _ _ _ _ _ _ _)
    rfl
    rfl
    (nv_acc0_len_gen d (nvAfterstateWireOf d) n0 n1 n2)
    (nv_acc0_proof_slice_gen d (nvAfterstateWireOf d) n0 n1 n2)
    (nv_validate_statement d ckpt lane hpool hdom hdest hckpt hlane hStd.2.2)
    (nv_semantic_public_with d ckpt lane)

theorem nv_entryImage
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (d : HonestSpend.Data)
    (ckpt lane : Array U8 32#usize)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8)
    (hdom : (bytes32Of d.domain).val ≠ List.replicate 32 0#u8)
    (hdest : (bytes32Of d.destination).val ≠ List.replicate 32 0#u8)
    (hckpt : ckpt.val ≠ List.replicate 32 0#u8)
    (hlane : lane.val ≠ List.replicate 32 0#u8)
    (verifier_program pool_program registry_program asset_mint : solana_pubkey.Pubkey)
    (poolId regId : Array U8 32#usize)
    (hpoolId : poolId.val ≠ List.replicate 32 0#u8)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (bMaster bReg bEntry bCkpt bLane : U8)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
    (hOptEq : OptionSliceU8EqPositive)
    (hIds : ProgramIdsPositive poolId regId)
    (hEq : PubkeyEqPositive verifier_program pool_program registry_program keys)
    (hBytes : PubkeyBytesPositiveOf d ckpt lane verifier_program pool_program registry_program asset_mint
      poolId regId keys)
    (hPda : PubkeyPdaPositiveOf d pool_program registry_program keys bMaster bReg bEntry bCkpt bLane)
    (hStd : EntryStdOpaquePositive
      (nvWireAccountsOf d verifier_program pool_program registry_program regId keys
        bMaster bReg bEntry bCkpt bLane n0 n1 n2)
      (nvOwnedAccount (keys 0) verifier_program 56503#usize
        (nvAcc0VecOf d (nvAfterstateWireOf d) n0 n1 n2))) :
    EntryImage
      (nvWireCtxOf d verifier_program pool_program registry_program poolId regId keys
        bMaster bReg bEntry bCkpt bLane n0 n1 n2)
      (nvInput d n0 n1 n2) :=
  entryImage_of_positive_contracts
    (nvWireCtxOf d verifier_program pool_program registry_program poolId regId keys
      bMaster bReg bEntry bCkpt bLane n0 n1 n2)
    { statement := nvStatementWith d ckpt lane, proof_length := 55815#usize }
    (nvEmittedPub d) (nvProofSlice d n0 n1 n2) (nvInput d n0 n1 n2)
    (nvOwnedAccount (keys 0) verifier_program 56503#usize
      (nvAcc0VecOf d (nvAfterstateWireOf d) n0 n1 n2))
    (nvOwnedAccount (keys 6) verifier_program 1768#usize nvVerifierCkptVec)
    (alloc.vec.Vec.deref (nvAcc0VecOf d (nvAfterstateWireOf d) n0 n1 n2))
    (alloc.vec.Vec.deref nvVerifierCkptVec)
    hOptEq
    (nv_validate_asq8 ContractNe d ckpt lane hpool hdom hdest hckpt hlane
      verifier_program pool_program registry_program asset_mint poolId regId hpoolId keys
      bMaster bReg bEntry bCkpt bLane n0 n1 n2 hIds hEq hBytes hPda hStd)
    (slice7_val_len _ _ _ _ _ _ _ _)
    (nv_req_magic_gen (nvReqTailOf d poolId)
      (nvRequestTail_len d r1_pool_adapter.PROFILE_BINDING r1_pool_adapter.RELEASE_BINDING poolId))
    (slice7_index0 _ _ _ _ _ _ _ _)
    rfl
    (slice7_index6 _ _ _ _ _ _ _ _)
    rfl
    rfl
    (nv_acc0_len_gen d (nvAfterstateWireOf d) n0 n1 n2)
    (nv_acc0_proof_slice_gen d (nvAfterstateWireOf d) n0 n1 n2)
    (nv_validate_statement d ckpt lane hpool hdom hdest hckpt hlane hStd.2.2)
    (nv_semantic_public_with d ckpt lane)
    (nv_input_image d n0 n1 n2)

theorem nv_entryTransitionConsistent
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (d : HonestSpend.Data)
    (ckpt lane : Array U8 32#usize)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8)
    (hdom : (bytes32Of d.domain).val ≠ List.replicate 32 0#u8)
    (hdest : (bytes32Of d.destination).val ≠ List.replicate 32 0#u8)
    (hckpt : ckpt.val ≠ List.replicate 32 0#u8)
    (hlane : lane.val ≠ List.replicate 32 0#u8)
    (verifier_program pool_program registry_program asset_mint : solana_pubkey.Pubkey)
    (poolId regId : Array U8 32#usize)
    (hpoolId : poolId.val ≠ List.replicate 32 0#u8)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (bMaster bReg bEntry bCkpt bLane : U8)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
    (hOptEq : OptionSliceU8EqPositive)
    (hIds : ProgramIdsPositive poolId regId)
    (hEq : PubkeyEqPositive verifier_program pool_program registry_program keys)
    (hBytes : PubkeyBytesPositiveOf d ckpt lane verifier_program pool_program registry_program asset_mint
      poolId regId keys)
    (hPda : PubkeyPdaPositiveOf d pool_program registry_program keys bMaster bReg bEntry bCkpt bLane)
    (hStd : EntryStdOpaquePositive
      (nvWireAccountsOf d verifier_program pool_program registry_program regId keys
        bMaster bReg bEntry bCkpt bLane n0 n1 n2)
      (nvOwnedAccount (keys 0) verifier_program 56503#usize
        (nvAcc0VecOf d (nvAfterstateWireOf d) n0 n1 n2))) :
    EntryTransitionConsistent
      (nvWireCtxOf d verifier_program pool_program registry_program poolId regId keys
        bMaster bReg bEntry bCkpt bLane n0 n1 n2) := by
  have hci0 := nv_callerInputs ContractNe d ckpt lane hpool hdom hdest hckpt hlane
    verifier_program pool_program registry_program asset_mint poolId regId hpoolId keys
    bMaster bReg bEntry bCkpt bLane n0 n1 n2 hOptEq hIds hEq hBytes hPda hStd
  intro s pub proof sp hci hsp
  have heq := core.result.Result.Ok.inj (Result.ok_injective (hci.symm.trans hci0))
  have epub : pub = nvEmittedPub d := (Prod.mk.inj (Prod.mk.inj heq).2).1
  subst epub
  exact nv_transition_consistent ContractMap d sp hsp

#check @nv_callerInputs
#check @nv_entryImage
#check @nv_entryTransitionConsistent
#print axioms nv_entryImage
#print axioms nv_entryTransitionConsistent
end AspisBlitzRustNV
end
