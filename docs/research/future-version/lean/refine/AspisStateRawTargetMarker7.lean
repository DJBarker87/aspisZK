import AspisStateRawTargetChecks7

noncomputable section
namespace AspisRefine.State.RawTargets7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

/-- Exact source address provenance; no off-curve or address-injectivity claim. -/
def Seeded7 (pool : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo) : Prop :=
  ∃ master encoding address seed text,
    nullifier.pool_v1_pair_forest_nullifier_marker_address pool master encoding = .ok (.Ok (address,seed)) ∧
    core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a.key address = .ok false ∧
    solana_pubkey.Pubkey.create_with_seed master text pool = .ok (.Ok address)

theorem planned_marker_safe_seeded7
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (owner : a.owner = (before a.key).copied_owner)
    (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (planned : nullifier.PlannedPairForestNullifierMarkerV1)
    (h : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool a payload = .ok (.Ok planned)) :
    Safe7 pool before a ∧ Seeded7 pool a := by
  obtain ⟨prep,hc⟩ := plan_has_classifier pool a payload planned h
  refine ⟨fun old => classifier_excludes_occupied eqRow before borrow pool a owner prep hc old.1,?_⟩
  unfold nullifier.plan_pair_forest_nullifier_marker_consumption_v1 at h
  trace_steps h
  all_goals
    obtain ⟨master,encoding,address,seed,ha,hn⟩ : ∃ master encoding address seed,
        nullifier.pool_v1_pair_forest_nullifier_marker_address pool master encoding = .ok (.Ok (address,seed)) ∧
        core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a.key address = .ok false := by
      exact ⟨_,_,_,_,by assumption,by assumption⟩
    obtain ⟨text,seeded⟩ := Fold9.marker_address_is_seeded9 pool master encoding seed address ha
    exact ⟨master,encoding,address,seed,text,ha,hn,seeded⟩

theorem prepare_marker_safe_seeded7 {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (inst : processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst pool accounts inputs rent runtime =
      .ok (.Ok (layout,marker,plan,created),runtimeOut)) :
    ∃ account, Slice.index_usize accounts layout.marker_index = .ok account ∧
      Safe7 pool before account ∧ Seeded7 pool account := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  obtain ⟨master,hm,h⟩ := bind_ok_inv _ _ _ h
  pool_try
  pool_take
  pool_take
  pool_try
  pool_take
  pool_take
  pool_take
  pool_take
  pool_try
  obtain ⟨res,hplan,h⟩ := bind_ok_inv _ _ _ h
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok planned =>
    simp only [Aeneas.Std.lift,bind_ok] at h
    obtain ⟨⟨made,runtime1⟩,hmake,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases made with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok ready =>
      rcases ready with ⟨ready,createdLen⟩
      simp only [bind_ok] at h
      have he := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective h))
      cases he
      refine ⟨_,by assumption,?_⟩
      exact planned_marker_safe_seeded7 eqRow before borrow pool _ (owners _ _ (by assumption)) _ _ (by assumption)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @planned_marker_safe_seeded7
#check @prepare_marker_safe_seeded7
#print axioms planned_marker_safe_seeded7
#print axioms prepare_marker_safe_seeded7
end AspisRefine.State.RawTargets7
end
