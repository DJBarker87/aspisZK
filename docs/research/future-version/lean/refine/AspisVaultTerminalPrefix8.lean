import AspisVaultTerminalToken8

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Prefix8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 Primitive3
open AspisRefine.State.Fold9 AspisRefine.State.MarkerFold33
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def cpiPrefix8 {R : Type} (log : List (Entry R)) := log.takeWhile (fun e => !e.isWrite)

theorem take_write8 {R : Type} (initial : List (Entry R)) (a start stop bytes answer) :
    cpiPrefix8 (initial ++ [.WRITE a start stop bytes answer]) = cpiPrefix8 initial := by
  induction initial with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append,cpiPrefix8,List.takeWhile_cons] at *
    split <;> simp_all

theorem rootWrites_prefix8 {R : Type} (page : solana_account_info.AccountInfo)
    (pw : pair_forest.RootPageWriteV1) (initial out : List (Entry R))
    (h : rootWrites page pw initial = .ok (.Ok (),out)) : cpiPrefix8 out = cpiPrefix8 initial := by
  cases pw <;> unfold rootWrites write emit at h
  all_goals trace_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    simp_all only [Aeneas.Std.lift,Result.ok.injEq]
    simp only [take_write8]

theorem terminalWrites_prefix8 {R : Type}
    (accounts : Slice solana_account_info.AccountInfo) (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize) (initial out : List (Entry R))
    (h : terminalWrites accounts layout lane verified image created initial = .ok (.Ok (),out)) :
    cpiPrefix8 out = cpiPrefix8 initial := by
  unfold terminalWrites write emit at h
  simp only [bind_ok,pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp_all only [Aeneas.Std.lift,Result.ok.injEq]
    rw [take_write8,rootWrites_prefix8 _ _ _ _ (by assumption),take_write8]

theorem noWrite_prefix8 {R : Type} (log : List (Entry R))
    (h : log.all (fun e => !e.isWrite) = true) : cpiPrefix8 log = log := by
  induction log with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp only [cpiPrefix8,List.takeWhile_cons,h.1,ite_true]
    exact congrArg (e :: ·) (ih h.2)

theorem checked_prefix8 {R : Type} (post : WriteDataPostState) (before : PhysicalAccountState)
    (initial suffix : List (Entry R))
    (h : CheckedWrites9 post before suffix) : cpiPrefix8 (initial ++ suffix) = cpiPrefix8 initial := by
  induction initial with
  | nil =>
    cases suffix with
    | nil => rfl
    | cons e rest => cases e <;> simp_all [CheckedWrites9,cpiPrefix8,Entry.isWrite]
  | cons e rest ih =>
    simp only [List.cons_append,cpiPrefix8,List.takeWhile_cons] at *
    split <;> simp_all

/-- The sole Token CPI is the actual signed settlement occurrence. There is
no InitializeAccount3 branch in this terminal stage. Non-writable keys use
frame; selected writable keys use the planner-derived physical clean domain. -/
theorem settlement_config8
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (tokenRow : AspisContracts.RuntimeCpi.poolTokenTransferChecked u s)
    (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute s)
    (entry : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (entry key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (plannerMaster settlementMaster : solana_account_info.AccountInfo)
    (start : Usize) (is_native : Bool) (rent : solana_rent.Rent)
    (plan : Option pair_forest.TerminalWithdrawalPlanV1)
    (planned : pair_forest.plan_terminal_withdrawal_v1 program accounts plannerMaster inputs.master inputs.request start inputs.hints is_native rent = .ok (.Ok plan))
    (r after : processor.SolanaPoolCpiRuntimeV1) (initial out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : settleTrace solana r accounts settlementMaster start plan initial = .ok ((.Ok (),after),out))
    (key token : solana_pubkey.Pubkey) (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (owner : (entry key).copied_owner = token)
    (config : systemConfig5 (fold u s v w entry initial key) = systemConfig5 (entry key)) :
    configurationBytes (fold u s v w entry out key) = configurationBytes (entry key) := by
  have ho : (fold u s v w entry initial key).copied_owner = (entry key).copied_owner := congrArg Prod.fst config
  have hd : (fold u s v w entry initial key).copied_data = (entry key).copied_data := congrArg Prod.snd config
  have projected : configurationBytes (fold u s v w entry initial key) = configurationBytes (entry key) :=
    Prod.ext ho (congrArg (fun data => data.deref.val.take 64 ++ data.deref.val.drop 72) hd)
  cases plan with
  | none =>
    unfold settleTrace at h
    obtain ⟨calls,hc,hl⟩ := collect_inv _ Entry.pool initial out _ after h
    rw [settlement_none] at hc
    have he := Result.ok_injective hc
    cases he
    rw [hl]
    simpa only [List.map_nil,List.append_nil] using projected
  | some tp =>
    cases tp with
    | Native np =>
      unfold settleTrace at h
      obtain ⟨calls,hc,hl⟩ := collect_inv _ Entry.pool initial out _ after h
      have he := settlement_native_log solana r after [] calls accounts settlementMaster start np hc
      have hcalls : calls = [] := congrArg Prod.snd he
      rw [hl, hcalls]
      simpa only [List.map_nil, List.append_nil] using projected
    | Spl p =>
      have hnf := terminal_plan_not_native_of_spl _ _ _ _ _ _ _ _ _ _ planned
      subst hnf
      obtain ⟨source,dest,rs,rd,ne,built,writable⟩ := terminal_domain8 eqRow metas program accounts plannerMaster
        inputs.master inputs.request start inputs.hints rent p planned
      unfold settleTrace at h
      obtain ⟨calls,hc,hl⟩ := collect_inv _ Entry.pool initial out _ after h
      obtain ⟨infos,poolBytes,va,da,call,log⟩ := settlement_log solana r after [] calls accounts settlementMaster start p hc
      have logEq : out = initial ++ [.pool (.invoke_signed_copy_two_v1 r after p.instruction
          (Array.to_slice infos) (terminalSettlementSeeds poolBytes p) 0#usize 2#usize (.Ok (va,da)))] := by
        simpa only [log,List.nil_append,List.map_cons,List.map_nil] using hl
      have ok := raw_copy_two8 copySuccess _ _ _ _ _ _ _ _ call
      have executeOk : execute p.instruction (Array.to_slice infos) (terminalSettlementSeeds poolBytes p)
          0#usize 2#usize = .ok (.Ok (va,da)) := by
        change processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1
          r p.instruction (Array.to_slice infos) (terminalSettlementSeeds poolBytes p) 0#usize 2#usize = _ at call
        unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1 at call
        rw [← boundary]
        raw_success8 call
      rw [logEq,fold_append]
      change configurationBytes (s p.instruction (Array.to_slice infos) (terminalSettlementSeeds poolBytes p)
        (fold u s v w entry initial) key) = _
      by_cases addressed : instructionWritable p.instruction key
      · have domain := physical_domain8 entry (fold u s v w entry initial) borrow key token tokenId owner config
          source dest rs rd ne ((writable key).mp addressed)
        have size := domain.2
        obtain ⟨t,tp,_,_,_,size,_,_⟩ := size
        exact (Token4.bytes_configuration _ _ size (tokenRow.2 _ _ _ _ _ _ _ built domain ok)).trans projected
      · rw [frame _ _ _ _ _ _ _ _ executeOk key addressed]
        exact projected

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @take_write8
#print axioms take_write8
#check @rootWrites_prefix8
#print axioms rootWrites_prefix8
#check @terminalWrites_prefix8
#print axioms terminalWrites_prefix8
#check @noWrite_prefix8
#print axioms noWrite_prefix8
#check @checked_prefix8
#print axioms checked_prefix8
#check @settlement_config8
#print axioms settlement_config8
end AspisRefine.Pool.VaultConfig.Prefix8
end
