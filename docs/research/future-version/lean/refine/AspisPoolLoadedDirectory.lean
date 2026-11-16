import AspisPoolStepWorld
import AspisPoolSettlementPath

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_accounts

/-- The load stage returns exactly the master and request that it validated. -/
theorem terminal_load_calls
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (h : pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs)) :
    ∃ master checkpoint lane requestBytes,
      Slice.index_usize accounts 0#usize = .ok master ∧
      Slice.index_usize accounts 1#usize = .ok checkpoint ∧
      Slice.index_usize accounts 2#usize = .ok lane ∧
      pair_forest.decode_terminal_master_box_v1 program master = .ok (.Ok inputs.master) ∧
      pair_forest.decode_terminal_request_box_v1 requestBytes = .ok (.Ok inputs.request) ∧
      pair_forest.validate_pair_forest_request_accounts_v1 program master checkpoint lane
        inputs.master inputs.checkpoint inputs.lane inputs.request = .ok (.Ok ()) := by
  unfold pair_forest.load_terminal_inputs_v1 at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    have hu : ∀ u : Unit, u = () := fun u => by cases u; rfl
    simp only [hu] at *
    exact ⟨_,_,_,_,by assumption,by assumption,by assumption,by assumption,
      by assumption,by assumption⟩

/-- Directory contents are the decoded physical entry bytes, not a chosen plan.
Failed parses use an explicit default; successful loading excludes that branch. -/
noncomputable def masterDirectory (data : solana_pubkey.Pubkey → Slice U8)
    (fallback : PoolV1PairForestMasterV1) (key : solana_pubkey.Pubkey) :
    PoolV1PairForestMasterV1 := by
  classical
  exact if h : ∃ m, decode_pool_v1_pair_forest_master_v1 (data key) = .ok (.Ok m)
    then h.choose else fallback

theorem masterDirectory_parsed (data : solana_pubkey.Pubkey → Slice U8)
    (fallback m : PoolV1PairForestMasterV1) (key : solana_pubkey.Pubkey)
    (h : decode_pool_v1_pair_forest_master_v1 (data key) = .ok (.Ok m)) :
    masterDirectory data fallback key = m := by
  classical
  have he : ∃ t, decode_pool_v1_pair_forest_master_v1 (data key) = .ok (.Ok t) := ⟨m,h⟩
  have hm : he.choose = m :=
    core.result.Result.Ok.inj (Result.ok_injective (he.choose_spec.symm.trans h))
  simp only [masterDirectory,dite_eq_left he,hm]

/-- Successful loading authenticates the parsed master, its owning program,
and its source PDA check. Only SDK byte visibility and equality are rows. -/
theorem terminal_master_data
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (preData : solana_pubkey.Pubkey → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes preData)
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (m : PoolV1PairForestMasterV1)
    (h : pair_forest.decode_terminal_master_box_v1 program account = .ok (.Ok m)) :
    decode_pool_v1_pair_forest_master_v1 (preData account.key) = .ok (.Ok m) ∧
    account.owner = program ∧
    pair_forest.master_address_matches program m account.key = .ok true := by
  unfold pair_forest.decode_terminal_master_box_v1 at h
  obtain ⟨res,hdecode,h⟩ := bind_ok_inv _ _ _ h
  cases res with
  | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok loaded =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    unfold pair_forest.decode_master_account at hdecode
    accepted_steps hdecode
    have he := core.result.Result.Ok.inj (Result.ok_injective hdecode)
    cases he
    all_goals
      have howner : account.owner = program := by
        have hr : history.require_program_account account program false = .ok (.Ok ()) := by assumption
        unfold history.require_program_account at hr
        accepted_steps hr
        all_goals exact key_eq_of_ne_false eqContract _ _ (by assumption)
      have hb : ∃ bytes r,
          decode_pool_v1_pair_forest_master_v1 bytes = .ok r ∧
          core.result.Result.map_err
            pair_forest.decode_master_account.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1ProgramError
            r () = .ok (.Ok m) ∧ bytes = preData account.key := by
        refine ⟨_,_,by assumption,by assumption,?_⟩
        apply_rules [borrow]
      obtain ⟨bytes,r,hparse,hmap,hbytes⟩ := hb
      cases r with
      | Err e =>
        simp only [core.result.Result.map_err] at hmap
        obtain ⟨error,herror,hmap⟩ := bind_ok_inv _ _ _ hmap
        simp at hmap
      | Ok val =>
        simp only [core.result.Result.map_err] at hmap
        have he := core.result.Result.Ok.inj (Result.ok_injective hmap)
        cases he
        exact ⟨hbytes ▸ hparse,howner,by assumption⟩

#print axioms terminal_load_calls
#print axioms masterDirectory_parsed
#print axioms terminal_master_data
end AspisRefine.Pool
