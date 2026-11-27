import AspisWithdrawLoadRoot20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def PageSeeds20 (laneBytes : Array U8 32#usize) (bump : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
    Array.to_slice laneBytes,Array.to_slice (core.num.U64.to_le_bytes (0#u64)),
    Array.to_slice (Array.make 1#usize [bump])])

def Page20 (laneBytes : Array U8 32#usize) (lane : Lane12) : Array U8 8256#usize :=
  PageImage13 laneBytes (digestEncoderBytes ZeroDigest11) (digestEncoderBytes lane.tree.root)

def ObsPage20 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (laneBytes : Array U8 32#usize) (pageImage : Array U8 8256#usize) (bump : U8)
    (g : Guard14) (r : Release14) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 3) = .ok (.Ok g,r) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok (Array.to_slice pageImage) ∧
  solana_pubkey.Pubkey.to_bytes (a 2).key = .ok laneBytes ∧
  solana_pubkey.Pubkey.create_program_address (PageSeeds20 laneBytes bump) pool = .ok (.Ok (a 3).key)

/-- The terminal page uses the existing symbolic page codec and the exact
stored-hint CREATE. The opaque observations are primitive SDK calls only. -/
theorem page_boundary20 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (lane : Lane12)
    (laneBytes : Array U8 32#usize) (bump : U8) (g : Guard14) (r : Release14)
    (owner : (a 3).owner = pool) (writable : (a 3).is_writable = true)
    (signer : (a 3).is_signer = false) (executable : (a 3).executable = false)
    (indexOne : lane.tree.next_leaf_index = 1#u64) (canonical : CanonicalWords11 lane.tree.root)
    (obs : ObsPage20 pool a laneBytes (Page20 laneBytes lane) bump g r) :
    pair_forest.validate_lane_current_page pool (a 2) (a 3) lane true (some bump) =
      .ok (.Ok ⟨(a 2).key,0#u64,0#u64,2#u16⟩) := by
  obtain ⟨borrow,read,bytes,pda⟩ := obs
  have ctor := fixed.2.1.1 (a 2).key laneBytes bytes
  obtain ⟨decoded,retained⟩ := page_image_decodes3 fixed.2.2.2.2.1 fixed.2.2.2.2.2.2.2.1 fixed.1
    (a 2).key laneBytes ZeroDigest11 lane.tree.root _ _ zero_canonical11 canonical ctor
    (digest_encoder_returns _) (digest_encoder_returns _)
  have asRef := fixed.2.2.2.2.2.2.2.2.1 (a 2).key laneBytes bytes
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have combinator := fixed.2.2.2.2.2.1
  unfold AspisContracts.CoreOptionResultCombinators.poolIsOkAnd at combinator
  simp only [PageSeeds20] at pda
  have address : history.require_root_page_address_with_bump pool (a 2).key (0#u64) bump (a 3) =
      .ok (.Ok ()) := by
    simp [history.require_root_page_address_with_bump,registry.stored_bump_address_matches,asRef,
      pda,combinator,
      registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool,
      registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once,
      eqRow,lift,bind_tc_eq]
  simp [pair_forest.validate_lane_current_page,indexOne,locations_one_two19.1,
    history.require_program_account,owner,writable,signer,executable,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,eqRow,
    address,borrow,read,Page20,decoded,retained,
    core.array.equality.PartialEqArray.ne,core.array.equality.PartialEqArray.eq,
    core.slice.cmp.PartialEqSlice.eq,aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,word_zip_self13,U16.size,U16.numBits,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms page_boundary20
end AspisRefine.BorrowFix20
end
