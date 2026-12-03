import AspisFeeSettle32
import AspisWithdrawLayout20
import AspisWithdrawUnique20
import AspisWithdrawMarkerReady21

/-! Round 10, step 3 (part). The prepare stage of a fee withdrawal, forward direction, on `Entry19`.

`unique_nineteen32` is `unique_seventeen20` for nineteen keys padded by one zero key (the scan array
has twenty entries). `layout_fee32` is `layout_from_page20` for the 19-account fee layout
(`Layout19`: fee payout 16, verifier checkpoint 17, delivery sysvar 18; has_fee true).
`prepare_fee_from_plans32` is `prepare_from_plan21` with a fee: the withdrawal plan, the fee plan
`plan_terminal_fee_v1` returns, and the two checked subtractions of prepare, which the two-unit
vault satisfies (2 - 1 = 1, 1 - 1 = 0), so prepare returns the program-owned zeroed marker, no
creation, the withdrawal plan and the reduced fee plan `FPlan32`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.Fee27 AspisRefine.Fee28 AspisRefine.FeeL1
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Nineteen account keys, then one zero pad. -/
def UniqueKeys32 (a : Fin 19 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey) :
    Array solana_pubkey.Pubkey 20#usize :=
  Array.make 20#usize ((List.ofFn fun i : Fin 19 => (a i).key) ++ [zero]) (by simp)

theorem unique_nineteen32 (a : Fin 19 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    processor.require_unique_accounts (Entry19 a) = .ok (.Ok ()) := by
  obtain ⟨zero,ctor,_⟩ := bytesRow.2 (Array.repeat 32#usize (0#u8))
  have scan : processor.keys_repeat (UniqueKeys32 a zero) 19#usize = .ok false := by
    unfold processor.keys_repeat
    refine keys_repeat_loop_false20 eqRow (UniqueKeys32 a zero) 19#usize (by simp) ?_ _ 0#usize 1#usize rfl
      (by simp) (by simp) (by simp)
    intro i j p q hij hj hp hq
    have hi19 : i.val < 19 := by simp at hj; omega
    have hj19 : j.val < 19 := by simpa using hj
    have get : ∀ (k : Usize) (hk : k.val < 19) (r : solana_pubkey.Pubkey),
        Array.index_usize (UniqueKeys32 a zero) k = .ok r → r = (a ⟨k.val,hk⟩).key := by
      intro k hk r hr
      unfold Array.index_usize UniqueKeys32 at hr
      simp only [Array.make_val, Array.getElem?_Usize_eq] at hr
      have hk' : k.val < 19 := hk
      have e : ((List.ofFn fun i : Fin 19 => (a i).key) ++ [zero])[k.val]? = some (a ⟨k.val,hk⟩).key := by
        rw [List.getElem?_append_left (by simpa using hk'), List.getElem?_ofFn]
        simp [hk']
      rw [e] at hr
      exact (Result.ok_injective hr).symm
    rw [get i hi19 p hp, get j hj19 q hq]
    intro same
    have := unique same
    simp [Fin.ext_iff] at this
    omega
  have count : Slice.len (Entry19 a) = 19#usize := by
    apply UScalar.eq_of_val_eq; simp [Entry19,Slice.len]
  unfold processor.require_unique_accounts
  rw [count]
  have eqA : UniqueKeys32 a zero = Array.make 20#usize [(a 0).key,(a 1).key,(a 2).key,(a 3).key,(a 4).key,(a 5).key,(a 6).key,(a 7).key,(a 8).key,(a 9).key,(a 10).key,(a 11).key,(a 12).key,(a 13).key,(a 14).key,(a 15).key,(a 16).key,(a 17).key,(a 18).key,zero] := by
    unfold UniqueKeys32; congr 1
  rw [eqA] at scan
  unfold processor.keys_repeat at scan
  simp [processor.keys_repeat,processor.UNIQUE_ACCOUNTS_MAX,
    processor.account_key_or_zero,Entry19,Slice.len,Slice.index_usize,ctor,scan]

def ObsThen32 : Prop := core.bool.Bool.then_some true (17#usize) = .ok (some (17#usize))

/-- The emitted fee layout from the validated current page. -/
theorem layout_fee32 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (lane : Lane12)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (header : history.RootPageHeaderV1)
    (unique : Function.Injective (fun i => (a i).key))
    (indexOne : lane.tree.next_leaf_index = 1#u64) (nextZero : hints.next_page = 0#u8)
    (thenSome : ObsThen32)
    (page : pair_forest.validate_lane_current_page pool (a 2) (a 3) lane true (some hints.current_page) =
      .ok (.Ok header)) :
    pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry19 a) lane true true false hints =
      .ok (.Ok (Layout19 header)) := by
  have at2 : Slice.index_usize (Entry19 a) 2#usize = .ok (a 2) := by simp [Entry19,Slice.index_usize]
  have at3 : Slice.index_usize (Entry19 a) 3#usize = .ok (a 3) := by simp [Entry19,Slice.index_usize]
  have width : Slice.len (Entry19 a) = 19#usize := by apply UScalar.eq_of_val_eq; simp [Entry19,Slice.len]
  have oneTwo : U64.wrapping_add (1#u64) (1#u64) = 2#u64 := by decide
  have w4_1 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize := usize_add_eq _ _ _ (by decide)
  have w4_2 : Usize.wrapping_add (4#usize) (2#usize) = 6#usize := usize_add_eq _ _ _ (by decide)
  have w4_3 : Usize.wrapping_add (4#usize) (3#usize) = 7#usize := usize_add_eq _ _ _ (by decide)
  have w4_5 : Usize.wrapping_add (4#usize) (5#usize) = 9#usize := usize_add_eq _ _ _ (by decide)
  have w4_6 : Usize.wrapping_add (4#usize) (6#usize) = 10#usize := usize_add_eq _ _ _ (by decide)
  have w4_7 : Usize.wrapping_add (4#usize) (7#usize) = 11#usize := usize_add_eq _ _ _ (by decide)
  have w16_1 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize := usize_add_eq _ _ _ (by decide)
  have w16_0 : Usize.wrapping_add (16#usize) (0#usize) = 16#usize := usize_add_eq _ _ _ (by decide)
  have w17_1 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize := usize_add_eq _ _ _ (by decide)
  have w18_1 : Usize.wrapping_add (18#usize) (1#usize) = 19#usize := usize_add_eq _ _ _ (by decide)
  have w11_1 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize := usize_add_eq _ _ _ (by decide)
  have w5_1 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize := usize_add_eq _ _ _ (by decide)
  have checked : Usize.checked_add (11#usize) (6#usize) = some (17#usize) :=
    checked_add_small2 _ _ _ (by decide)
  have uniqueOk := unique_nineteen32 a unique fixed.1 fixed.2.1
  have exactCount : pair_forest.require_exact_account_count (Entry19 a) (19#usize) = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count,width]
  unfold ObsThen32 at thenSome
  unfold pair_forest.plan_pair_forest_spend_layout_v1 pair_forest.spend_layout_custody_count_v1
  simp only [pair_capacity_value3,indexOne,width,at2,at3,oneTwo,locations_one_two19.1,locations_one_two19.2,
    lift,bind_ok]
  norm_num only [ge_iff_le,UScalar.le_equiv,UScalar.ofNatCore_val_eq,Nat.reduceLT,ite_false,ite_true]
  simp [page,nextZero,w4_1,w4_2,w4_3,w4_5,w4_6,w4_7,w5_1,w16_1,w16_0,w17_1,w18_1,w11_1,checked,thenSome,
    core.option.Option.is_some,core.convert.num.FromUsizeBool.from,
    exactCount,uniqueOk,Layout19,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

/-- Source-order prepare adapter for a fee withdrawal: layout, payer, carrier, marker, withdrawal plan,
fee plan, the two checked subtractions, the already-allocated marker. -/
theorem prepare_fee_from_plans32 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (pub : WithdrawalPublic18) (header : history.RootPageHeaderV1)
    (image : Array U8 208#usize) (seed : Array U8 32#usize)
    (plan fraw : vault.LegacyWithdrawalTransferPlanV1) (v v1 : U64)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (masterBytes : Array U8 32#usize)
    (request : inputs.request.public = .Withdrawal pub)
    (bytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (notNative : vault.is_native_sol_identity_v1 inputs.master.identity = .ok false)
    (layout : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry19 a) inputs.lane inputs.withdrawal inputs.has_fee false inputs.hints =
      .ok (.Ok (Layout19 header)))
    (payer : processor.require_payer_and_system_program (a 5) (a 6) = .ok (.Ok ()))
    (marker : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
      (MarkerValue20 masterBytes inputs pub) = .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,image⟩))
    (planned : pair_forest.plan_terminal_withdrawal_v1 pool (Entry19 a) (a 0) inputs.master inputs.request
      11#usize inputs.hints false rent = .ok (.Ok (some (.Spl plan))))
    (fplanned : pair_forest.plan_terminal_fee_v1 pool (Entry19 a) (a 0) inputs.master inputs.request
      11#usize inputs.hints inputs.withdrawal false rent = .ok (.Ok (.Spl fraw)))
    (sub1 : U64.checked_sub fraw.vault_before plan.amount = some v)
    (sub2 : U64.checked_sub v fraw.amount = some v1)
    (g : Guard14) (r : Release14) (lamports : U64)
    (owner : (a 4).owner = pool) (signer : (a 4).is_signer = false)
    (writable : (a 4).is_writable = true) (executable : (a 4).executable = false)
    (borrow : solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok g,r))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok (Array.to_slice (zeroBytes3 (208#usize))))
    (balance : solana_account_info.AccountInfo.impl.lamports (a 4) = .ok lamports)
    (exempt : solana_rent.Rent.is_exempt rent lamports 208#usize = .ok true)
    (hasFee : inputs.has_fee = true)
    (carrier : pair_forest.require_delivery_carrier_v1 pool (a 18) inputs.request = .ok (.Ok ())) :
    pair_forest.prepare_terminal_marker_v1 solana pool (Entry19 a) inputs rent runtime =
      .ok (.Ok (Layout19 header,⟨.PopulateProgramOwnedZeroed,seed,image⟩,some (.Spl plan),
        some (.Spl {fraw with vault_before := v, vault_after := v1}),none),runtime) := by
  have ready : processor.create_pair_forest_nullifier_marker_if_needed_v1 solana runtime pool (a 0)
      (MasterSeeds12 inputs.master.identity.asset_mint inputs.master.bump)
      (a 4) (a 5) (a 6) ⟨.PopulateProgramOwnedZeroed,seed,image⟩ rent =
      .ok (.Ok (⟨.PopulateProgramOwnedZeroed,seed,image⟩,none),runtime) :=
    marker_ready21 fixed pool (V19 a) image seed
      (MasterSeeds12 inputs.master.identity.asset_mint inputs.master.bump) rent runtime lamports g r
      owner signer writable executable borrow read balance exempt
  have at0 : Slice.index_usize (Entry19 a) 0#usize = .ok (a 0) := by simp [Entry19,Slice.index_usize]
  have at4 : Slice.index_usize (Entry19 a) 4#usize = .ok (a 4) := by simp [Entry19,Slice.index_usize]
  have at5 : Slice.index_usize (Entry19 a) 5#usize = .ok (a 5) := by simp [Entry19,Slice.index_usize]
  have at6 : Slice.index_usize (Entry19 a) 6#usize = .ok (a 6) := by simp [Entry19,Slice.index_usize]
  have at18 : Slice.index_usize (Entry19 a) 18#usize = .ok (a 18) := by simp [Entry19,Slice.index_usize]
  simp only [MasterSeeds12] at ready
  simp only [MarkerValue20] at marker
  rw [hasFee] at layout
  simp [pair_forest.prepare_terminal_marker_v1,pair_forest.plan_terminal_fee_after_withdrawal_v1,
    at0,notNative,layout,Layout19,at4,at5,at6,at18,carrier,hasFee,payer,request,bytes,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.transition_kind,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier,
    marker,planned,fplanned,sub1,sub2,ready,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms prepare_fee_from_plans32

#print axioms unique_nineteen32
#print axioms layout_fee32
end AspisRefine.Fee32
end
