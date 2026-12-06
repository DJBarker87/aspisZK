import AspisDepositWriteEnvironment12
import AspisPoolDigestRoundtrip

/-! Relative source composition. All digest-dependent values are obtained
from the named round-12 computation targets. No hash is evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix13
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
attribute [local instance] Classical.propDecidable

/-- Metadata of the selected execution; supplied keys and opaque handles
are retained. -/
def Accounts13 (pool token loader : solana_pubkey.Pubkey)
    (raw : Fin 8 → solana_account_info.AccountInfo) (i : Fin 8) : solana_account_info.AccountInfo :=
  { raw i with
    owner := if i.val < 3 then pool else if i.val = 7 then loader else if i.val = 5 then (raw i).owner else token
    is_signer := i.val = 5
    is_writable := i.val = 1 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6
    executable := i.val = 7 }

def LaneSeeds13 (master : Array U8 32#usize) (lane bump : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,
    Array.to_slice master,Array.to_slice (Array.make 1#usize [lane]),
    Array.to_slice (Array.make 1#usize [bump])])

/-- Decoder provenance supplies the stored-bump byte; it is not a new SDK
observation or an extra codec assumption. -/
theorem decoded_lane_bump13 (bytes : Array U8 768#usize) (empty : EmptyRoots12)
    (lane : Lane12)
    (decoded : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
      (Array.to_slice bytes) empty = .ok (.Ok lane)) :
    Slice.index_usize (Array.to_slice bytes) 72#usize = .ok lane.bump := by
  unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1 at decoded
  accepted_steps decoded
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective decoded)
    cases same
    assumption

/-- The same lane guard is used at both reads, with the bump extracted
from that same image's decoder. -/
theorem lane_boundary13 (pool master : solana_pubkey.Pubkey)
    (info : solana_account_info.AccountInfo) (masterBytes : Array U8 32#usize)
    (laneId bump : U8) (tree : Tree12) (empty : EmptyRoots12)
    (bytes : Array U8 768#usize) (fixed : Fixed10)
    (sliceComparisonTotality13 : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pubkeyEqTotality13 : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (isOkAndTotality13 : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (optionResultTotality13 : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    (asRefTotality13 : AspisContracts.SdkTypeModels.poolAsRef10) (laneRange : laneId.val < 8)
    (owner : info.owner = pool) (writable : info.is_writable = true)
    (signer : info.is_signer = false) (executable : info.executable = false)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice bytes))
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (decoded : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
      (Array.to_slice bytes) empty = .ok (.Ok ⟨bump,masterBytes,laneId,tree⟩))
    (keyBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (pda : solana_pubkey.Pubkey.create_program_address (LaneSeeds13 masterBytes laneId bump) pool = .ok (.Ok info.key)) :
    pair_forest.decode_deposit_lane_box_v1 pool master laneId info =
      .ok (.Ok ⟨bump,masterBytes,laneId,tree⟩) := by
  have eqRow := pubkeyEqTotality13
  have asRef := asRefTotality13 master masterBytes keyBytes
  have combinator := isOkAndTotality13
  have optionRow := optionResultTotality13.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold AspisContracts.CoreOptionResultCombinators.poolIsOkAnd at combinator
  have stored := decoded_lane_bump13 bytes empty _ decoded
  have range : ¬ core.convert.num.FromUsizeU8.from laneId ≥
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT := by
    simp only [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT]
    change ¬ (core.convert.num.FromUsizeU8.from laneId).val ≥ 8
    simpa only [core.convert.num.FromUsizeU8.from_val_eq] using Nat.not_le.mpr laneRange
  have rangeNat : ¬ 8 ≤ laneId.val := by omega
  simp only [LaneSeeds13] at pda
  simp [pair_forest.decode_deposit_lane_box_v1,pair_forest.decode_lane_account,
    history.require_program_account,core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,owner,writable,signer,executable,eqRow,
    pair_forest.stored_lane_bump,borrow,read,array_len12,lane_size12,stored,
    pair_forest.lane_address_matches,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT,rangeNat,asRef,registry.stored_bump_address_matches,
    pda,combinator,optionRow,emptyOk,decoded,keyBytes,
    registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool,
    registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    core.array.equality.PartialEqArray.ne,core.array.equality.PartialEqArray.eq,
    core.slice.cmp.PartialEqSlice.eq,byte_zip_self12,lift,bind_tc_eq]

/-- Only fixed wire bytes are reduced here; no field/hash computation. -/
theorem request_wire13 : RequestBytes12 ZeroDigest11 ZeroDigest11 (1#u32) = .ok OneData10 := by
  rw [RequestBytes12,AspisRefine.Pool.digest_encoder_returns]
  have bytes : AspisRefine.Pool.digestEncoderBytes ZeroDigest11 = Array.repeat 32#usize (0#u8) := by
    apply Aeneas.Std.Array.ext
    simp only [AspisRefine.Pool.digestEncoderBytes,AspisRefine.Pool.digestPut,Array.from_val]
    simp [AspisRefine.Pool.digestAt,ZeroDigest11,Array.repeat,
      core.num.U32.to_le_bytes,BitVec.toLEBytes,List.setSlice!]
    decide
  have amount : core.num.U32.to_le_bytes (1#u32) = RequestAmount10 := by
    apply Aeneas.Std.Array.ext
    simp [core.num.U32.to_le_bytes,RequestAmount10,BitVec.toLEBytes]
    decide
  have bound : 80 ≤ Usize.max := by scalar_tac
  simp [bytes,amount,Array.repeat,Array.to_slice,OneData10,RequestAmount10,Array.make,bound]

/-- Finite eight-lane mask check, independent of the commitment value. -/
theorem initialized13 (lane : U8) (range : lane.val < 8) :
    (255#u8 &&& U8.wrapping_shl (1#u8) (core.convert.num.FromU32U8.from lane)) ≠ 0#u8 := by
  interval_cases h : lane.val
  · have e : lane = 0#u8 := by apply UScalar.eq_of_val_eq; exact h
    subst lane
    decide
  · have e : lane = 1#u8 := by apply UScalar.eq_of_val_eq; exact h
    subst lane
    decide
  · have e : lane = 2#u8 := by apply UScalar.eq_of_val_eq; exact h
    subst lane
    decide
  · have e : lane = 3#u8 := by apply UScalar.eq_of_val_eq; exact h
    subst lane
    decide
  · have e : lane = 4#u8 := by apply UScalar.eq_of_val_eq; exact h
    subst lane
    decide
  · have e : lane = 5#u8 := by apply UScalar.eq_of_val_eq; exact h
    subst lane
    decide
  · have e : lane = 6#u8 := by apply UScalar.eq_of_val_eq; exact h
    subst lane
    decide
  · have e : lane = 7#u8 := by apply UScalar.eq_of_val_eq; exact h
    subst lane
    decide

#print axioms decoded_lane_bump13
#print axioms lane_boundary13
#print axioms request_wire13
#print axioms initialized13
end AspisRefine.BorrowFix13
end
