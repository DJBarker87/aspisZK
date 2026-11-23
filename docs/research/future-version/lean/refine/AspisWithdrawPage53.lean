import AspisWithdrawBase53
import AspisWithdrawPageThree52
import AspisWithdrawLayout47
import AspisWithdrawPage20

/-! Round 53, part 1b. The terminal page boundary of the withdrawal at the two-leaf lane.

`Page53 z laneBytes prev lane` is the root-history page of a lane whose current root is `lane.tree.root` and whose index is 2:
three retained roots (`z`, `prev`, the lane's root), `filled = 3`. `page_boundary53` is `page_boundary20`
(AspisWithdrawPage20.lean:32) for that page: the emitted `validate_lane_current_page` accepts it with header `filled = 3` at the
SamePage branch (location of leaf 2 is page 0, slot 2: `locations_two_three47`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix53
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.BorrowFix47
open AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash52
attribute [local instance] Classical.propDecidable

def Page53 (z : Digest12) (laneBytes : Array U8 32#usize) (prev : Digest12) (lane : Lane12) : Array U8 8256#usize :=
  PageImage52 laneBytes (digestEncoderBytes z) (digestEncoderBytes prev) (digestEncoderBytes lane.tree.root)

theorem page_boundary53 (z : Digest12) (zc : CanonicalWords11 z) (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (lane : Lane12) (prev : Digest12)
    (laneBytes : Array U8 32#usize) (bump : U8) (g : Guard14) (r : Release14)
    (owner : (a 3).owner = pool) (writable : (a 3).is_writable = true)
    (signer : (a 3).is_signer = false) (executable : (a 3).executable = false)
    (indexTwo : lane.tree.next_leaf_index = 2#u64) (prevCanonical : CanonicalWords11 prev)
    (canonical : CanonicalWords11 lane.tree.root)
    (obs : ObsPage20 pool a laneBytes (Page53 z laneBytes prev lane) bump g r) :
    pair_forest.validate_lane_current_page pool (a 2) (a 3) lane true (some bump) =
      .ok (.Ok ⟨(a 2).key,0#u64,0#u64,3#u16⟩) := by
  obtain ⟨borrow,read,bytes,pda⟩ := obs
  have ctor := fixed.2.1.1 (a 2).key laneBytes bytes
  obtain ⟨decoded,retained⟩ := page_image_decodes52 fixed.2.2.2.2.1 fixed.2.2.2.2.2.2.2.1 fixed.1
    (a 2).key laneBytes z prev lane.tree.root _ _ _ zc prevCanonical canonical ctor
    (digest_encoder_returns _) (digest_encoder_returns _) (digest_encoder_returns _)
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
  simp [pair_forest.validate_lane_current_page,indexTwo,locations_two_three47.1,
    history.require_program_account,owner,writable,signer,executable,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,eqRow,
    address,borrow,read,Page53,decoded,retained,
    core.array.equality.PartialEqArray.ne,core.array.equality.PartialEqArray.eq,
    core.slice.cmp.PartialEqSlice.eq,aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,word_zip_self13,U16.size,U16.numBits,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms page_boundary53
end AspisRefine.BorrowFix53
end
