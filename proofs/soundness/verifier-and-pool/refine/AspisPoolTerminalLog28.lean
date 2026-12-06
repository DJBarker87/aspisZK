import AspisPoolLoggedSeed28

namespace AspisRefine.Pool.Logged28
open Aeneas Aeneas.Std AspisX2

/-- Whole successful marker stage, including its zero-call branch. -/
def MarkerLog {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (master : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (marker payer system : solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (initial final : R × List (CallRecord R))
    (created : Option Usize) : Prop :=
  (created = none ∧ final = initial) ∨
  ∃ (seed : Str) (copy : account_write.AccountCopyV1) (calls : List (CallRecord R)),
    processor.create_or_allocate_with_seed_copy_with_rent_v1 (logged inst) initial
      payer marker master seed system
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      program seeds rent = .ok (.Ok copy,final) ∧
    created = some (alloc.vec.Vec.len copy.copied_data) ∧
    final.2 = initial.2 ++ calls ∧
    LoggedSeedCalls inst payer marker master system seed
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      program seeds initial.1 copy final.1 calls

theorem marker_log {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (program : solana_pubkey.Pubkey) (master : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (marker payer system : solana_account_info.AccountInfo)
    (planned ready : nullifier.PlannedPairForestNullifierMarkerV1) (rent : solana_rent.Rent)
    (initial final : R × List (CallRecord R)) (created : Option Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged inst) initial program
      master seeds marker payer system planned rent = .ok (.Ok (ready,created),final)) :
    ready = planned ∧ MarkerLog inst program master seeds marker payer system rent initial final created := by
  obtain ⟨hm,hs | ⟨seed,copy,hc,hcreated,_⟩⟩ := marker_creation_result (logged inst)
    initial final program master marker payer system seeds planned ready rent created h
  · exact ⟨hm,.inl hs⟩
  · obtain ⟨calls,hl,ht⟩ := seed_creation_log inst clone payer marker master system seed _ program
      seeds rent initial final copy hc
    exact ⟨hm,.inr ⟨seed,copy,calls,hc,hcreated,hl,ht⟩⟩

/-- Exact settlement suffix or the absent-plan branch. This definition is a
conclusion proved from evaluation, never a runtime contract or input premise. -/
def SettlementLog {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (plan : Option pair_forest.TerminalWithdrawalPlanV1) : Prop :=
  match plan with
  | none => final = initial
  | some (.Native _) => final = initial
  | some (.Spl p) => ∃ (infos : Array solana_account_info.AccountInfo 5#usize) (poolBytes : Slice U8)
      (v d : account_write.AccountCopyV1),
      inst.invoke_signed_copy_two_v1 initial.1 p.instruction (Array.to_slice infos)
        (terminalSettlementSeeds poolBytes p) 0#usize 2#usize = .ok (.Ok (v,d),final.1) ∧
      final.2 = initial.2 ++ [.invoke_signed_copy_two_v1 initial.1 final.1 p.instruction
        (Array.to_slice infos) (terminalSettlementSeeds poolBytes p) 0#usize 2#usize (.Ok (v,d))]

theorem settlement_log_split {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (plan : Option pair_forest.TerminalWithdrawalPlanV1)
    (h : pair_forest.settle_terminal_withdrawal_v1 (logged inst) initial accounts master start plan =
      .ok (.Ok (),final)) : SettlementLog inst initial final plan := by
  rcases initial with ⟨r,l⟩
  rcases final with ⟨s,o⟩
  cases plan with
  | none =>
    rw [settlement_none] at h
    exact (congrArg Prod.snd (Result.ok_injective h)).symm
  | some tp =>
    cases tp with
    | Spl p => exact settlement_log inst r s l o accounts master start p h
    | Native p => exact settlement_native_log inst r s l o accounts master start p h

/-- The fee stage has the same exact log shape as the withdrawal settlement:
no record without a fee plan or for a native fee, otherwise one signed two-copy invocation. -/
theorem fee_log_split {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize) (withdrawal : Bool)
    (feePlan : Option pair_forest.TerminalWithdrawalPlanV1)
    (h : (match feePlan with
       | none => initial = final
       | some p => pair_forest.settle_terminal_fee_v1 (logged inst) initial accounts master
           start withdrawal p = .ok (.Ok (),final))) : SettlementLog inst initial final feePlan := by
  rcases initial with ⟨r,l⟩
  rcases final with ⟨s,o⟩
  cases feePlan with
  | none => exact h.symm
  | some tp =>
    cases tp with
    | Spl p => exact fee_settlement_log inst r s l o accounts master start withdrawal p h
    | Native p => exact fee_settlement_native_log inst r s l o accounts master start withdrawal p h

/-- The returned public-handler log consists exactly of its marker-creation
records followed by its optional withdrawal settlement record and its optional
fee settlement record. Host verification is a separate interface and
contributes no PoolCpiRuntimeV1 record. -/
theorem terminal_log_exact {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R) (out : List (CallRecord R))
    (h : pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent
      (r,[]) = .ok (.Ok (),(s,out))) :
    ∃ inputs layout ready plan feePlan created middle middle2 master marker payer system planned,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      pair_forest.prepare_terminal_marker_v1 (logged inst) program accounts inputs rent (r,[]) =
        .ok (.Ok (layout,ready,plan,feePlan,created),middle) ∧
      processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged inst) (r,[]) program
        master (terminalMarkerSeeds inputs) marker payer system planned rent =
          .ok (.Ok (ready,created),middle) ∧
      MarkerLog inst program master (terminalMarkerSeeds inputs) marker payer system rent
        (r,[]) middle created ∧
      SettlementLog inst middle middle2 plan ∧
      SettlementLog inst middle2 (s,out) feePlan := by
  obtain ⟨hostOut,hh⟩ := terminal_process_call (logged inst) program accounts data slot rent (r,[]) (s,out) h
  obtain ⟨inputs,layout,ready,plan,feePlan,created,middle,middle2,host1,verified,master,image,
    hload,hprep,hverify,hmaster,hsettle,hfee,himage,hwrite⟩ :=
      handler_runtime_stages (logged inst) _ program accounts data slot rent (r,[]) (s,out) () hostOut hh
  obtain ⟨creationMaster,_,marker,payer,system,planned,hm,_,hmarker,hpayer,hsystem,hplan,hcreate⟩ :=
    prepare_terminal_creation_exact (logged inst) program accounts inputs rent (r,[]) middle layout ready plan feePlan created hprep
  obtain ⟨_,hml⟩ := marker_log inst clone program creationMaster (terminalMarkerSeeds inputs)
    marker payer system planned ready rent (r,[]) middle created hcreate
  exact ⟨inputs,layout,ready,plan,feePlan,created,middle,middle2,creationMaster,marker,payer,system,planned,
    hload,hprep,hcreate,hml,settlement_log_split inst middle middle2 accounts master layout.token_start plan hsettle,
    fee_log_split inst middle2 (s,out) accounts master layout.token_start inputs.withdrawal feePlan hfee⟩

#print axioms marker_log
#print axioms settlement_log_split
#print axioms fee_log_split
#print axioms terminal_log_exact
end AspisRefine.Pool.Logged28
