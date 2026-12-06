import AspisPoolLoggedSimulation28

namespace AspisRefine.Pool.Logged28
open Aeneas Aeneas.Std AspisX2

/-- Inversion of a returned logging primitive, retaining exact state endpoints. -/
theorem appendCall_inv {R A : Type} (r s : R) (log out : List (CallRecord R))
    (call : Result (A × R)) (record : R → R → A → CallRecord R) (a : A)
    (h : appendCall r log call record = .ok (a,(s,out))) :
    call = .ok (a,s) ∧ out = log ++ [record r s a] := by
  unfold appendCall at h
  obtain ⟨⟨a',s'⟩,hc,h⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at h
  have he := Result.ok_injective h
  have ha := congrArg Prod.fst he
  have hs := congrArg (fun x => x.2.1) he
  have hl := congrArg (fun x => x.2.2) he
  dsimp only at ha hs hl
  subst a'
  subst s'
  exact ⟨hc,hl.symm⟩

/-- A successful original public call has a returned logging evaluation with
exactly the same result and final R. No runtime-behavior contract is used. -/
theorem handler_success_logged {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent r =
      .ok (answer,s)) :
    ∃ log, pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent
      (r,[]) = .ok (answer,(s,log)) := by
  have hp := handler_simulation inst program accounts data slot rent r []
  unfold Projects at hp
  rw [h] at hp
  obtain ⟨⟨a,s',log⟩,hc,he⟩ := bind_ok_inv _ _ _ hp
  have he := Result.ok_injective he
  dsimp only [eraseState] at he
  cases he
  exact ⟨log,hc⟩

/-- Source control flow fixes the runtime after withdrawal settlement, and the
final runtime after the optional fee settlement that follows it; verification
and account writes are between/after these runtime stages. -/
theorem handler_runtime_stages {R H : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H)
    (h : pair_forest.process_pair_forest_terminal_with_host_v1 inst hostInst program accounts
      data slot rent runtime host = .ok (.Ok (),runtimeOut,hostOut)) :
    ∃ inputs layout marker plan feePlan created runtime1 runtime2 host1 verified master markerImage,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
        .ok (.Ok (layout,marker,plan,feePlan,created),runtime1) ∧
      pair_forest.verify_terminal_v1 hostInst program accounts inputs layout slot host =
        .ok (.Ok verified,host1) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      pair_forest.settle_terminal_withdrawal_v1 inst runtime1 accounts master layout.token_start plan =
        .ok (.Ok (),runtime2) ∧
      (match feePlan with
       | none => runtime2 = runtimeOut
       | some p => pair_forest.settle_terminal_fee_v1 inst runtime2 accounts master
           layout.token_start inputs.withdrawal p = .ok (.Ok (),runtimeOut)) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker marker = .ok markerImage ∧
      pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane verified markerImage created =
        .ok (.Ok ()) :=
  terminal_fee_stage inst hostInst program accounts data slot rent runtime runtimeOut host hostOut h

/-- Exact one-record settlement suffix, in the same order as the source's
ordered infos, signer seeds and copy indices. This is the present-plan branch. -/
theorem settlement_log {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r s : R) (log out : List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r,log) accounts master start (some (.Spl p)) =
      .ok (.Ok (),(s,out))) :
    ∃ (infos : Array solana_account_info.AccountInfo 5#usize) (poolBytes : Slice U8)
      (v d : account_write.AccountCopyV1),
      inst.invoke_signed_copy_two_v1 r p.instruction (Array.to_slice infos)
        (terminalSettlementSeeds poolBytes p) 0#usize 2#usize = .ok (.Ok (v,d),s) ∧
      out = log ++ [.invoke_signed_copy_two_v1 r s p.instruction (Array.to_slice infos)
        (terminalSettlementSeeds poolBytes p) 0#usize 2#usize (.Ok (v,d))] := by
  obtain ⟨_,tokens,infos,back,poolBytes,v,d,_,_,_,hc,_⟩ :=
    settle_withdrawal_calls_exact (logged inst) (r,log) (s,out) accounts master start p h
  dsimp only [logged] at hc
  obtain ⟨hc,hl⟩ := appendCall_inv r s log out _ _ _ hc
  exact ⟨infos,poolBytes,v,d,hc,hl⟩

/-- The absent-plan branch is successful and appends no invocation. -/
theorem settlement_none {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r : R) (log : List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize) :
    pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r,log) accounts master start none =
      .ok (.Ok (),(r,log)) := by
  simp only [pair_forest.settle_terminal_withdrawal_v1]

/-- Native settlement performs a direct lamport write and appends no CPI record. -/
theorem settlement_native_log {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r s : R) (log out : List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (p : vault.NativeWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r,log) accounts master start (some (.Native p)) =
      .ok (.Ok (),(s,out))) : (s, out) = (r, log) := by
  unfold pair_forest.settle_terminal_withdrawal_v1 at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  accepted_steps h
  exact (congrArg Prod.snd (Result.ok_injective h)).symm

/-- Every successful present-plan SPL settlement contributes a nonempty suffix. -/
theorem settlement_log_nonempty {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r s : R) (log out : List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r,log) accounts master start (some (.Spl p)) =
      .ok (.Ok (),(s,out))) : out ≠ [] := by
  obtain ⟨infos,bytes,v,d,_,hl⟩ := settlement_log inst r s log out accounts master start p h
  rw [hl]
  exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

/-- The SPL fee settlement is the withdrawal settlement of its single cloned
transfer, so its log suffix has the same exact one-record shape. -/
theorem fee_settlement_log {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r s : R) (log out : List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize) (withdrawal : Bool)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_fee_v1 (logged inst) (r,log) accounts master start withdrawal (.Spl p) =
      .ok (.Ok (),(s,out))) :
    ∃ (infos : Array solana_account_info.AccountInfo 5#usize) (poolBytes : Slice U8)
      (v d : account_write.AccountCopyV1),
      inst.invoke_signed_copy_two_v1 r p.instruction (Array.to_slice infos)
        (terminalSettlementSeeds poolBytes p) 0#usize 2#usize = .ok (.Ok (v,d),s) ∧
      out = log ++ [.invoke_signed_copy_two_v1 r s p.instruction (Array.to_slice infos)
        (terminalSettlementSeeds poolBytes p) 0#usize 2#usize (.Ok (v,d))] := by
  unfold pair_forest.settle_terminal_fee_v1 at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  accepted_steps h
  all_goals exact settlement_log inst r s log out _ master 0#usize p h

/-- Native fee settlement performs a direct lamport write and appends no CPI record. -/
theorem fee_settlement_native_log {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r s : R) (log out : List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize) (withdrawal : Bool)
    (p : vault.NativeWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_fee_v1 (logged inst) (r,log) accounts master start withdrawal (.Native p) =
      .ok (.Ok (),(s,out))) : (s, out) = (r, log) := by
  unfold pair_forest.settle_terminal_fee_v1 at h
  cases withdrawal <;> simp only [ite_true, Bool.false_eq_true, ite_false, Aeneas.Std.lift, bind_ok] at h
  · accepted_steps h; exact (congrArg Prod.snd (Result.ok_injective h)).symm
  · accepted_steps h; exact (congrArg Prod.snd (Result.ok_injective h)).symm

#print axioms appendCall_inv
#print axioms handler_success_logged
#print axioms handler_runtime_stages
#print axioms settlement_log
#print axioms fee_settlement_log
#print axioms settlement_none
#print axioms settlement_log_nonempty
end AspisRefine.Pool.Logged28
