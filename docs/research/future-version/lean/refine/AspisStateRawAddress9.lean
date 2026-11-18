import AspisStateRawTargetMarker7
import AspisStateRawDesign1
import contracts.SdkTypeModels_poolPubkeyBytes

/-! F6 source address identity. The authenticated master account is the
actual index-zero account; deployment bytes remain in the actual preparation.
Address determinism needs only program, master and request nullifier. -/
noncomputable section
namespace AspisRefine.State.RawAdmission9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

/-- Successful emitted address computation, canonical request encoding and
seeded provenance. This is an output of preparation, never a runtime row. -/
def Address9 (pool master : solana_pubkey.Pubkey) (nf : RawDesign1.Nullifier1)
    (key : solana_pubkey.Pubkey) : Prop :=
  ∃ encoding seed text,
    aspis_statement.atomic_statement.encode_digest_canonical nf = .ok encoding ∧
    nullifier.pool_v1_pair_forest_nullifier_marker_address pool master encoding = .ok (.Ok (key,seed)) ∧
    solana_pubkey.Pubkey.create_with_seed master text pool = .ok (.Ok key)

theorem same_address9 (pool master : solana_pubkey.Pubkey)
    (nf : RawDesign1.Nullifier1) (first second : solana_pubkey.Pubkey)
    (a : Address9 pool master nf first) (b : Address9 pool master nf second) : first = second := by
  obtain ⟨e,s,t,encoded,address,seeded⟩ := a
  obtain ⟨e',s',t',encoded',address',seeded'⟩ := b
  have same := Result.ok_injective (encoded.symm.trans encoded')
  subst e'
  exact congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective (address.symm.trans address')))

theorem planned_address9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (planned : nullifier.PlannedPairForestNullifierMarkerV1)
    (h : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool account payload = .ok (.Ok planned)) :
    ∃ master, solana_pubkey.Pubkey.new_from_array payload.pool = .ok master ∧
      Address9 pool master payload.nullifier account.key := by
  unfold nullifier.plan_pair_forest_nullifier_marker_consumption_v1 at h
  trace_steps h
  all_goals
    obtain ⟨master,encoding,address,seed,hm,he,ha,hn⟩ :
        ∃ master encoding address seed,
          solana_pubkey.Pubkey.new_from_array payload.pool = .ok master ∧
          aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1.canonical_nullifier_encoding payload = .ok encoding ∧
          nullifier.pool_v1_pair_forest_nullifier_marker_address pool master encoding = .ok (.Ok (address,seed)) ∧
          core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey account.key address = .ok false := by
      exact ⟨_,_,_,_,by assumption,by assumption,by assumption,by assumption⟩
    have keyEq := key_eq_of_ne_false eqRow account.key address hn
    obtain ⟨text,seeded⟩ := Fold9.marker_address_is_seeded9 pool master encoding seed address ha
    exact ⟨master,hm,encoding,seed,text,he,keyEq ▸ ha,keyEq ▸ seeded⟩

theorem prepare_address9 {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (inst : processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst pool accounts inputs rent runtime =
      .ok (.Ok (layout,marker,plan,created),runtimeOut)) :
    ∃ master account nf,
      Slice.index_usize accounts 0#usize = .ok master ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier inputs.request.public = .ok nf ∧
      Address9 pool master.key nf account.key := by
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
      obtain ⟨base,hbase,address⟩ := planned_address9 eqRow pool _ _ _ (by assumption)
      have roundtrip := bytesRow.1 master.key _ (by assumption)
      have same := Result.ok_injective (hbase.symm.trans roundtrip)
      subst base
      exact ⟨master,_,_,hm,by assumption,by assumption,address⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @same_address9
#check @planned_address9
#check @prepare_address9
#print axioms same_address9
#print axioms planned_address9
#print axioms prepare_address9
end AspisRefine.State.RawAdmission9
end
