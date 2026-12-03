import AspisPoolLayoutChecks
import AspisPoolRangeAccountKeys

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Every prefix account (including lane, writable page, marker and payer)
is disjoint from each of the two token positions selected for settlement. -/
theorem layout_prefix_token_disjoint
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts tokens : Slice solana_account_info.AccountInfo)
    (start stop : Usize) (v d : solana_account_info.AccountInfo)
    (unique : processor.require_unique_accounts accounts = .ok (.Ok ()))
    (range : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      solana_account_info.AccountInfo) accounts {start := start, «end» := stop} = .ok tokens)
    (hv : Slice.index_usize tokens 1#usize = .ok v)
    (hd : Slice.index_usize tokens 2#usize = .ok d) :
    ∀ i a, i.val < start.val → Slice.index_usize accounts i = .ok a →
      a.key ≠ v.key ∧ a.key ≠ d.key := by
  obtain ⟨hvi,hv⟩ := range_account_index accounts tokens start stop 1#usize v range hv
  obtain ⟨hdi,hd⟩ := range_account_index accounts tokens start stop 2#usize d range hd
  intro i a hpref ha
  constructor
  · exact unique_accounts_disjoint eqContract accounts unique i (Usize.wrapping_add start 1#usize)
      a v (fun he => by have he := congrArg UScalar.val he; simp only [hvi] at he; scalar_tac) ha hv
  · exact unique_accounts_disjoint eqContract accounts unique i (Usize.wrapping_add start 2#usize)
      a d (fun he => by have he := congrArg UScalar.val he; simp only [hdi] at he; scalar_tac) ha hd

/-- Writable page indices really are 3 (genesis/same-page) or 4 (rollover),
as fixed by the successful source layout. -/
theorem terminal_page_index_source
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (withdrawal hasFee is_native : Bool) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (hl : pair_forest.plan_pair_forest_spend_layout_v1 program accounts lane withdrawal hasFee is_native hints = .ok (.Ok layout))
    (key : solana_pubkey.Pubkey)
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (pageIndex : Usize) (pageWrite : pair_forest.RootPageWriteV1) (pageError : error.PoolV1ProgramError)
    (h : pair_forest.terminal_page_write_v1 layout.page key lane.tree.root afterstate =
      .ok (pageIndex,pageWrite,pageError)) :
    (pageIndex.val = 3 ∨ pageIndex.val = 4) ∧ pageIndex.val < layout.marker_index.val := by
  obtain ⟨_,hm,_,_,shape⟩ := spend_layout_checks program accounts lane withdrawal hasFee is_native hints layout hl
  cases he : layout.page with
  | Genesis =>
    simp only [pair_forest.terminal_page_write_v1,he] at h
    accepted_steps h
    have ep := congrArg Prod.fst (Result.ok_injective h)
    have ev := congrArg UScalar.val ep
    exact ⟨Or.inl (by simpa using ev.symm), by rw [← ev]; simp only [UScalar.ofNatCore_val_eq]; omega⟩
  | SamePage header =>
    simp only [pair_forest.terminal_page_write_v1,he] at h
    accepted_steps h
    have ep := congrArg Prod.fst (Result.ok_injective h)
    have ev := congrArg UScalar.val ep
    exact ⟨Or.inl (by simpa using ev.symm), by rw [← ev]; simp only [UScalar.ofNatCore_val_eq]; omega⟩
  | Rollover next number =>
    rw [he] at shape
    obtain ⟨en,hm5⟩ := shape
    subst next
    simp only [pair_forest.terminal_page_write_v1,he] at h
    accepted_steps h
    have ep := congrArg Prod.fst (Result.ok_injective h)
    have ev := congrArg UScalar.val ep
    exact ⟨Or.inr (by simpa using ev.symm),by rw [← ev,hm5]; simp⟩

#print axioms layout_prefix_token_disjoint
#print axioms terminal_page_index_source
end AspisRefine.Pool
