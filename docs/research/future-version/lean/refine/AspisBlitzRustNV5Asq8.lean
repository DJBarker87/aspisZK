import AspisBlitzRustNV4Asq8
import AspisBlitzRustNV4Stmt
import AspisBlitzRustNV4Acct1
import AspisBlitzRustNV4Acct2
import AspisBlitzRustNV4Registry
import AspisBlitzRustNV3Codec4Req
import AspisBlitzRustNV3Codec5After

/-! Step 1 of JOB nv5: wire all proved codecs, account checks, statement validation,
and registry authentication into `nv_validate_asq8` on abstract `d : HonestSpend.Data`. -/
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
open aspis_statement.pool_v1.verifier_registry
open aspis_statement.pool_v1.format
open aspis_statement.pool_v1.incremental_merkle
attribute [local instance] Classical.propDecidable

def nvVerifierCkptVec : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from (List.replicate 1768 0#u8) (by rw [List.length_replicate]; scalar_tac)

abbrev nvReqTailOf (d : HonestSpend.Data) (poolId : Array U8 32#usize) : List U8 :=
  nvRequestTail d r1_pool_adapter.PROFILE_BINDING r1_pool_adapter.RELEASE_BINDING poolId

abbrev nvAfterstateWireOf (d : HonestSpend.Data) : Array U8 688#usize :=
  nvAfterstateWire (nvAfterstate d)

abbrev nvMasterVecOf (d : HonestSpend.Data) (regId : Array U8 32#usize) (bMaster : U8) :
    alloc.vec.Vec U8 :=
  nvMasterVec (nvMasterIdentityOf d) regId r1_pool_adapter.AUDIT_POLICY_BINDING bMaster

abbrev nvCkptVecOf (d : HonestSpend.Data) (bCkpt : U8) : alloc.vec.Vec U8 :=
  nvCheckpointVec (bytes32Of d.pool) (bytes32Of d.domain)
    (digestOf (HonestSpend.statement d).anchor) bCkpt

abbrev nvLaneVecOf (d : HonestSpend.Data) (bLane : U8) : alloc.vec.Vec U8 :=
  nvLaneVec (bytes32Of d.pool) (nvOutputLane d) bLane

abbrev nvRegVecOf (d : HonestSpend.Data) (bReg : U8) : alloc.vec.Vec U8 :=
  nvRegistryVec (bytes32Of d.pool) r1_pool_adapter.AUDIT_POLICY_BINDING bReg

abbrev nvEntryVecOf (d : HonestSpend.Data) (bEntry : U8) : alloc.vec.Vec U8 :=
  nvRegistryEntryVec (bytes32Of d.pool) nvVerifierProgramBytes
    r1_pool_adapter.PROFILE_BINDING r1_pool_adapter.RELEASE_BINDING
    r1_pool_adapter.AUDIT_POLICY_BINDING bEntry

abbrev nvWireAccountsOf (d : HonestSpend.Data)
    (verifier_program pool_program registry_program : solana_pubkey.Pubkey)
    (regId : Array U8 32#usize) (keys : Fin 7 → solana_pubkey.Pubkey)
    (bMaster bReg bEntry bCkpt bLane : U8)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    Slice r1_pool_adapter.owned.OwnedAccount :=
  nvAccountsSliceOf d verifier_program pool_program registry_program keys
    (nvAfterstateWireOf d) (nvMasterVecOf d regId bMaster) (nvCkptVecOf d bCkpt)
    (nvLaneVecOf d bLane) (nvRegVecOf d bReg) (nvEntryVecOf d bEntry)
    nvVerifierCkptVec n0 n1 n2

abbrev nvWireCtxOf (d : HonestSpend.Data)
    (verifier_program pool_program registry_program : solana_pubkey.Pubkey)
    (poolId regId : Array U8 32#usize) (keys : Fin 7 → solana_pubkey.Pubkey)
    (bMaster bReg bEntry bCkpt bLane : U8)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    EntryContext :=
  nvCtxOf d verifier_program pool_program registry_program keys
    (nvReqTailOf d poolId)
    (nvRequestTail_len d r1_pool_adapter.PROFILE_BINDING r1_pool_adapter.RELEASE_BINDING poolId)
    (nvAfterstateWireOf d) (nvMasterVecOf d regId bMaster) (nvCkptVecOf d bCkpt)
    (nvLaneVecOf d bLane) (nvRegVecOf d bReg) (nvEntryVecOf d bEntry)
    nvVerifierCkptVec n0 n1 n2

theorem nv_validate_asq8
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
    let c := nvWireCtxOf d verifier_program pool_program registry_program poolId regId keys
      bMaster bReg bEntry bCkpt bLane n0 n1 n2
    r1_pool_adapter.owned.validate_asq8 c.program_id c.accounts c.data c.current_slot =
      .ok (.Ok { statement := nvStatementWith d ckpt lane, proof_length := 55815#usize }) :=
  nv_validate_asq8_of_parts d ckpt lane verifier_program pool_program registry_program asset_mint
    poolId regId keys bMaster bReg bEntry bCkpt bLane
    (nvReqTailOf d poolId)
    (nvRequestTail_len d r1_pool_adapter.PROFILE_BINDING r1_pool_adapter.RELEASE_BINDING poolId)
    (nvAfterstateWireOf d) (nvMasterVecOf d regId bMaster) (nvCkptVecOf d bCkpt)
    (nvLaneVecOf d bLane) (nvRegVecOf d bReg) (nvEntryVecOf d bEntry)
    nvVerifierCkptVec n0 n1 n2
    hIds hEq hBytes hPda hStd
    (nv_decode_request_v1 ContractNe d
      r1_pool_adapter.PROFILE_BINDING r1_pool_adapter.RELEASE_BINDING poolId
      hpool hdom hdest nv_profile_binding_nonzero nv_release_binding_nonzero hpoolId)
    (nv_decode_master_box ContractNe d regId bMaster hpool hdom hIds.2.2)
    (nv_decode_checkpoint_box ContractNe d bCkpt hpool hdom)
    (nv_decode_lane_from_pool_release ContractNe d bLane hpool)
    (nv_decode_afterstate d)
    (nv_encode_afterstate d)
    (nv_validate_statement d ckpt lane hpool hdom hdest hckpt hlane hStd.2.2)
    (nv_require_readonly_buffer (keys 0) verifier_program 56503#usize
      (nvAcc0VecOf d (nvAfterstateWireOf d) n0 n1 n2))
    (nv_require_verifier_checkpoint (keys 6) verifier_program nvVerifierCkptVec hEq.2.1 hStd.2.1)
    (nv_require_readonly_account (keys 1) pool_program
      (alloc.vec.Vec.len (nvMasterVecOf d regId bMaster)) (nvMasterVecOf d regId bMaster) hEq.2.2.1)
    (nv_require_readonly_account (keys 2) pool_program
      (alloc.vec.Vec.len (nvCkptVecOf d bCkpt)) (nvCkptVecOf d bCkpt) hEq.2.2.1)
    (nv_require_readonly_account (keys 3) pool_program
      (alloc.vec.Vec.len (nvLaneVecOf d bLane)) (nvLaneVecOf d bLane) hEq.2.2.1)
    (nv_require_readonly_account (keys 4) registry_program
      (alloc.vec.Vec.len (nvRegVecOf d bReg)) (nvRegVecOf d bReg) hEq.2.2.2)
    (nv_require_distinct_seven _ _ _ _ _ _ _ keys rfl rfl rfl rfl rfl rfl rfl hEq.1)
    (nv_authenticate_registry_v1 ContractNe d ckpt lane hpool verifier_program pool_program
      registry_program asset_mint poolId regId keys bMaster bReg bEntry
      (nvMasterVecOf d regId bMaster) hEq hBytes hPda.2.1 hPda.2.2.1)

#check @nv_validate_asq8
#print axioms nv_validate_asq8
end AspisBlitzRustNV
end
