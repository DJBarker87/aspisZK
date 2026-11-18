import AspisStateRawTargetStages7

noncomputable section
namespace AspisRefine.State.RawTargets7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
open aspis_statement.pool_v1.pair_forest_accounts

variable (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before)
include eqRow borrow owners

theorem deposit_targets7 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : depositTrace inst pool accounts data rent r [] = .ok ((.Ok (),s),out)) :
    ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out → Safe7 pool before a := by
  unfold depositTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals
    have he := Result.ok_injective h
    cases he
    try casesm* Unit
    simp only [Result.ok.injEq] at *
    name_deposit_stage6 writtenIndex createdLength selectedMode loadedInputs initialWrites finalWrites
    obtain ⟨la,pi,pw,pe,pa,ll,pl,hla,hpage,hpa,hll,hpl,facts⟩ :=
      deposit_log_ranges accounts writtenIndex createdLength selectedMode loadedInputs initialWrites finalWrites (by assumption)
    obtain ⟨laneInput,lanePosition,laneSafe⟩ := deposit_lane_safe7 before borrow pool accounts writtenIndex createdLength
      selectedMode loadedInputs initialWrites finalWrites (by assumption)
    have laneEq := Result.ok_injective (lanePosition.symm.trans hla)
    have laneSafe' : Safe7 pool before la := by rw [← laneEq]; exact laneSafe
    obtain ⟨pageInput,pagePosition,pageSafe⟩ := deposit_page_safe7 eqRow before borrow pool accounts owners
      _ _ loadedInputs.lane loadedInputs.append.root_sequence selectedMode _ _ (by assumption) (by assumption)
    unfold prepare_deposit_writable_page_v1Trace settle_deposit_transfer_v1Trace at *
    obtain ⟨pre,prepareSource,preEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    obtain ⟨post,settleSource,postEq⟩ := collect_inv _ Entry.pool _ initialWrites _ _ (by assumption)
    have preparedIndex := prepared_deposit_page_index (logged inst) pool accounts _ _ selectedMode rent
      _ _ writtenIndex createdLength prepareSource
    have selected : pi = selected_deposit_page selectedMode :=
      (deposit_page_write_index selectedMode writtenIndex la.key loadedInputs pi pw pe hpage).trans preparedIndex
    have pagePosition' : Slice.index_usize accounts pi = .ok pageInput := by rw [selected]; exact pagePosition
    have pageEq : pageInput = pa := Result.ok_injective (pagePosition'.symm.trans hpa)
    have pageSafe' : Safe7 pool before pa := by rw [← pageEq]; exact pageSafe
    have logPrefixEq : initialWrites = (pre ++ post).map Entry.pool := by
      rw [postEq,preEq]
      simp only [List.nil_append,List.map_append]
    intro a start stop bytes answer member
    rcases facts a start stop bytes answer member with old | good
    · rw [logPrefixEq] at old
      obtain ⟨call,_,bad⟩ := List.mem_map.mp old
      cases bad
    · rcases good.1 with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact laneSafe'
      · exact pageSafe'

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @deposit_targets7
#print axioms deposit_targets7
end AspisRefine.State.RawTargets7
end
