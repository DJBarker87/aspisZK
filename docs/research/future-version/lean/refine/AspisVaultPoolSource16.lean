import AspisFeeSettlementV2
import AspisVaultNoTransferSource16

/-! Round-16 computation-only source classification. The only nontrivial
Token movements come from the actual planned settlement records. -/
noncomputable section
namespace AspisX2
open Aeneas Aeneas.Std
/-- RuntimeCpi + S2TrustedSdkBorrow, unsigned form of the accepted round-8
signedCopySuccess projection: the wrapper propagates invoke errors. -/
def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16 : Prop :=
  ∀ ix infos first second copies,
    account_write.invoke_copy_two_v1 ix infos first second = .ok (.Ok copies) →
    solana_program.program.invoke ix infos = .ok (.Ok ())
end AspisX2
namespace AspisRefine.Pool.VaultCons.Hybrid16
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 AspisRefine.State.Log5 AspisRefine.Pool.VaultConfig
open AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.State.MarkerFold33
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def GoodEntries16 {R : Type} (log : List (Entry R)) : Prop :=
  ∀ e ∈ log, match e with
    | .pool c => NoTransferIx16 (instruction c) ∨ (SafeIx (instruction c) ∧ System5.success c)
    | .WRITE _ _ _ _ _ => True
    | .verifier (.invoke_for_return_data _ _ ix _ _) => ∀ key, ¬ instructionWritable ix key

theorem good_append16 {R : Type} (a b : List (Entry R)) :
    GoodEntries16 (a ++ b) ↔ GoodEntries16 a ∧ GoodEntries16 b := by
  simp only [GoodEntries16,List.mem_append,or_imp,forall_and]

theorem good_pool16 {R : Type} (r : R) (calls : List (CallRecord R))
    (h : NoTransferLog16 (r,calls)) : GoodEntries16 (calls.map Entry.pool) := by
  intro e member
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp member
  exact Or.inl (h c hc)

macro "finish_write_shape16" h:ident good:ident : tactic => `(tactic|
  (trace_steps $h
   all_goals
     have he := Result.ok_injective $h
     try casesm* _ × _
     cases he
     try casesm* Unit
     subst_vars
     try simp only [List.append_assoc]
     first
     | exact $good
     | (apply (good_append16 _ _).mpr; exact ⟨$good,by simp [GoodEntries16]⟩)))

theorem root_shape16 {R : Type} (a : solana_account_info.AccountInfo)
    (pw : pair_forest.RootPageWriteV1) (initial out : List (Entry R))
    (h : rootWrites a pw initial = .ok (.Ok (),out))
    (good : GoodEntries16 initial) : GoodEntries16 out := by
  cases pw <;> unfold rootWrites write emit at h
  all_goals finish_write_shape16 h good

theorem initialize_writes_shape16 {R : Type} (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
    (lanes : Slice (Array U8 768#usize)) (initial out : List (Entry R))
    (h : initializeWrites accounts created master lanes initial = .ok (.Ok (),out))
    (good : GoodEntries16 initial) : GoodEntries16 out := by
  unfold initializeWrites write emit at h
  finish_write_shape16 h good

theorem checkpoint_writes_shape16 {R : Type} (ca ma : solana_account_info.AccountInfo)
    (len : Usize) (ci : Array U8 192#usize) (mi : Array U8 384#usize)
    (initial out : List (Entry R))
    (h : checkpointWrites ca ma len ci mi initial = .ok (.Ok (),out))
    (good : GoodEntries16 initial) : GoodEntries16 out := by
  unfold checkpointWrites write emit at h
  finish_write_shape16 h good

theorem deposit_writes_shape16 {R : Type} (accounts : Slice solana_account_info.AccountInfo)
    (index : Usize) (created : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
    (inputs : pair_forest.DepositInputsV1) (initial out : List (Entry R))
    (h : depositWrites accounts index created mode inputs initial = .ok (.Ok (),out))
    (good : GoodEntries16 initial) : GoodEntries16 out := by
  unfold depositWrites write emit at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    apply root_shape16 _ _ _ _ h
    apply (good_append16 _ _).mpr
    exact ⟨good,by simp [GoodEntries16]⟩

theorem initialize_shape16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : initializeTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
    GoodEntries16 out := by
  unfold initializeTrace nativeInitializeTrace at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp_all only [Aeneas.Std.lift,Result.ok.injEq]
    subst_vars
    try unfold create_initialize_accounts_v1Trace at *
    try unfold create_native_initialize_accounts_v1Trace at *
    obtain ⟨calls,source,logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    simp only [List.nil_append] at logEq
    apply initialize_writes_shape16 _ _ _ _ _ _ (by assumption)
    rw [logEq]
    first
    | exact good_pool16 _ calls (nt_pair_forest_create_initialize_accounts_v1 inst _ _ _ _ _ _ source (by simp [NoTransferLog16]))
    | exact good_pool16 _ calls (nt_pair_forest_create_native_initialize_accounts_v1 inst _ _ _ _ _ _ _ source (by simp [NoTransferLog16]))

theorem checkpoint_shape16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : checkpointTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
    GoodEntries16 out := by
  unfold checkpointTrace at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp_all only [Aeneas.Std.lift,Result.ok.injEq]
    subst_vars
    unfold create_checkpoint_account_if_needed_v1Trace at *
    obtain ⟨calls,source,logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    simp only [List.nil_append] at logEq
    apply checkpoint_writes_shape16 _ _ _ _ _ _ _ (by assumption)
    rw [logEq]
    exact good_pool16 _ calls (nt_pair_forest_create_checkpoint_account_if_needed_v1 inst _ _ _ _ _ _ _ source (by simp [NoTransferLog16]))

theorem unsigned_copy_shape16
    (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
    (r a : processor.SolanaPoolCpiRuntimeV1) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (first second : Usize)
    (copies : account_write.AccountCopyV1 × account_write.AccountCopyV1)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (h : (logged solana).invoke_copy_two_v1 (r,[]) ix infos first second = .ok (.Ok copies,(a,calls)))
    (safe : SafeIx ix) : GoodEntries16 (calls.map Entry.pool) := by
  dsimp only [logged] at h
  obtain ⟨call,log⟩ := appendCall_inv r a [] calls _ _ _ h
  rw [log]
  intro e mem
  simp only [List.nil_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  subst e
  right
  refine ⟨safe,?_⟩
  apply unsignedCopy _ _ _ _ _
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1 at call
  raw_success8 call

theorem deposit_settlement_shape16
    (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
    (program : solana_pubkey.Pubkey)
    (r a : processor.SolanaPoolCpiRuntimeV1) (accounts : Slice solana_account_info.AccountInfo)
    (start : Usize) (plan : pair_forest.DepositTransferPlanV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (h : pair_forest.settle_deposit_transfer_v1 (logged solana) program (r,[]) accounts start plan = .ok (.Ok (),(a,calls)))
    (safe : SafeDepositPlan plan) : GoodEntries16 (calls.map Entry.pool) := by
  cases plan with
  | Spl p =>
    dsimp only [SafeDepositPlan] at safe
    unfold pair_forest.settle_deposit_transfer_v1 at h
    repeat' (accepted_steps h; casesm _ × _)
    all_goals
      have he := Result.ok_injective h
      cases he
      casesm* core.result.Result _ _
      all_goals
        first
        | (simp_all only [bind_tc_eq,bind_ok,Result.ok.injEq,reduceCtorEq,core.ops.control_flow.ControlFlow.Continue.injEq]; done)
        | skip
        all_goals
          first
          | exact unsigned_copy_shape16 unsignedCopy r a p.instruction _ 0#usize 2#usize _ calls (by assumption) safe
          | (exfalso; simp_all [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, core.convert.IntoFrom.into])
  | Native p =>
    dsimp only [SafeDepositPlan] at safe
    unfold pair_forest.settle_deposit_transfer_v1 at h
    repeat' (accepted_steps h; casesm _ × _)
    all_goals
      have he := Result.ok_injective h
      cases he
      casesm* core.result.Result _ _
      all_goals
        first
        | (simp_all only [bind_tc_eq,bind_ok,Result.ok.injEq,reduceCtorEq,core.ops.control_flow.ControlFlow.Continue.injEq]; done)
        | skip
        all_goals
          first
          | exact unsigned_copy_shape16 unsignedCopy r a p.instruction _ 0#usize 1#usize _ calls (by assumption) safe
          | (exfalso; simp_all [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, core.convert.IntoFrom.into])

theorem deposit_shape16 (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : processor.SolanaPoolCpiRuntimeV1) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : depositTrace solana program accounts data rent r [] = .ok ((.Ok (),s),out)) :
    GoodEntries16 out := by
  unfold depositTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp_all only [Aeneas.Std.lift,Result.ok.injEq]
    subst_vars
    unfold prepare_deposit_writable_page_v1Trace settle_deposit_transfer_v1Trace at *
    obtain ⟨pre,prepare,preEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    obtain ⟨post,settle,postEq⟩ := collect_inv _ Entry.pool _ _ _ _ (by assumption)
    have pg := nt_pair_forest_prepare_deposit_writable_page_v1 solana _ _ _ _ _ _ _ _ _ _ _ prepare (by simp [NoTransferLog16])
    have sg := deposit_settlement_shape16 unsignedCopy program _ _ _ _ _ post settle
      (adjust_deposit_plan_safe _ _ _ (deposit_plan_safe _ _ _ _ _ _ _ _ (by assumption)) (by assumption))
    simp only [Prod.mk.injEq] at *
    repeat' casesm _ ∧ _
    subst_vars
    apply deposit_writes_shape16 _ _ _ _ _ _ _ (by assumption)
    try simp only [List.nil_append]
    exact (good_append16 _ _).mpr ⟨good_pool16 _ pre pg,sg⟩
theorem terminal_shape16
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (r a : processor.SolanaPoolCpiRuntimeV1) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana program accounts data slot rent r [] = .ok ((.Ok (),a),out)) : GoodEntries16 out := by
  unfold run at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    obtain ⟨inputs,layout,ready,plan,feePlan,created,r1,r2,verified,host1,master,image,l1,l2,l3,l4,hp,hv,hs,hf,hw⟩ :=
      terminal_stages solana program accounts data slot rent r _ _ _ (by assumption)
    unfold prepareTrace at hp
    obtain ⟨pre,prepare,preEq⟩ := collect_inv _ Entry.pool [] l1 _ r1 hp
    have pg : GoodEntries16 l1 := by
      rw [preEq]
      simp only [List.nil_append]
      exact good_pool16 _ pre (nt_pair_forest_prepare_terminal_marker_v1 solana _ _ _ _ _ _ _ prepare (by simp [NoTransferLog16]))
    obtain ⟨ix,infos,p,d,call,verEq,readonly⟩ := verifyTrace_readonly metas _ _ _ _ _ _ _ _ _ _ hv
    have vg : GoodEntries16 l2 := by
      rw [verEq]
      exact (good_append16 _ _).mpr ⟨pg,by simpa [GoodEntries16] using readonly⟩
    have sg : GoodEntries16 l3 := by
      cases plan with
      | none =>
        unfold settleTrace at hs
        obtain ⟨post,settled,postEq⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
        rw [settlement_none] at settled
        have equal := Result.ok_injective settled
        cases equal
        simpa [postEq] using vg
      | some tp =>
        cases tp with
        | Native np =>
          unfold settleTrace at hs
          obtain ⟨post,settled,postEq⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
          have he := settlement_native_log solana _ _ [] post _ _ _ np settled
          have hpost : post = [] := congrArg Prod.snd he
          simpa [postEq, hpost] using vg
        | Spl plan =>
          unfold settleTrace at hs
          obtain ⟨post,settled,postEq⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
          obtain ⟨ai,bytes,va,da,call,log⟩ := settlement_log solana _ _ [] post _ _ _ plan settled
          have safe : SafeIx plan.instruction :=
            (prepared_plan_safe (logged solana) _ _ _ _ _ _ _ _ _ _ _ prepare) plan rfl
          rw [postEq,log]
          apply (good_append16 _ _).mpr
          refine ⟨vg,?_⟩
          intro e mem
          simp only [List.nil_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
          subst e
          exact Or.inr ⟨safe,raw_copy_two8 copySuccess _ _ _ _ _ _ _ _ call⟩
    have g4 : GoodEntries16 l4 := by
      cases hfp : feePlan with
      | none =>
        rw [hfp] at hf
        rw [hf.2]; exact sg
      | some ftp =>
        cases ftp with
        | Native nfp =>
          rw [hfp] at hf
          unfold feeTrace at hf
          obtain ⟨post2,settled2,eq2⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
          have he := fee_settlement_native_log solana _ _ [] post2 _ _ _ _ nfp settled2
          have hpost2 : post2 = [] := congrArg Prod.snd he
          simpa [eq2, hpost2] using sg
        | Spl fp =>
          rw [hfp] at hf prepare
          unfold feeTrace at hf
          obtain ⟨post2,settled2,eq2⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
          obtain ⟨tk,hs'⟩ := AspisRefine.Pool.FeeV2.fee_settlement_call (logged solana) _ _ _ _ _ _ _ settled2
          obtain ⟨ai,bytes,va,da,call,log⟩ := settlement_log solana _ _ [] post2 tk _ 0#usize fp hs'
          have safe : SafeIx fp.instruction :=
            (prepared_fee_plan_safe (logged solana) _ _ _ _ _ _ _ _ _ _ _ prepare) fp rfl
          rw [eq2,log]
          apply (good_append16 _ _).mpr
          refine ⟨sg,?_⟩
          intro e mem
          simp only [List.nil_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
          subst e
          exact Or.inr ⟨safe,raw_copy_two8 copySuccess _ _ _ _ _ _ _ _ call⟩
    unfold terminalWrites write emit at hw
    simp only [bind_ok,pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at hw
    trace_steps hw
    all_goals
      have he := Result.ok_injective hw
      try casesm* _ × _
      cases he
      try casesm* Unit
      simp_all only [Aeneas.Std.lift,Result.ok.injEq]
      subst_vars
      apply (good_append16 _ _).mpr
      refine ⟨?_,by simp [GoodEntries16]⟩
      apply root_shape16 _ _ _ _ (by assumption)
      exact (good_append16 _ _).mpr ⟨g4,by simp [GoodEntries16]⟩

#print axioms good_append16
#print axioms good_pool16
#print axioms root_shape16
#print axioms initialize_writes_shape16
#print axioms checkpoint_writes_shape16
#print axioms deposit_writes_shape16
#print axioms initialize_shape16
#print axioms checkpoint_shape16
#print axioms unsigned_copy_shape16
#print axioms deposit_settlement_shape16
#print axioms deposit_shape16
#print axioms terminal_shape16
end AspisRefine.Pool.VaultCons.Hybrid16
end
