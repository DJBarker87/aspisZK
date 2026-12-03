import AspisVaultTerminalConfig8
import AspisVaultCustodyBytes11
import AspisVaultHandlerCalls

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Handlers12
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 AspisRefine.State.Log5

/-- Source-only shape: no verifier entry, and every Pool CPI has builder/tag
provenance. WRITEs are classified separately by round 6. -/
def GoodEntries12 {R : Type} (log : List (Entry R)) : Prop :=
  ∀ e ∈ log, match e with
    | .pool c => SafeIx (instruction c)
    | .WRITE _ _ _ _ _ => True
    | .verifier _ => False

theorem good_append12 {R : Type} (a b : List (Entry R)) :
    GoodEntries12 (a ++ b) ↔ GoodEntries12 a ∧ GoodEntries12 b := by
  simp only [GoodEntries12,List.mem_append,or_imp,forall_and]

theorem good_pool12 {R : Type} (r : R) (calls : List (CallRecord R))
    (h : GoodLog (r,calls)) : GoodEntries12 (calls.map Entry.pool) := by
  intro e member
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp member
  exact h c hc

macro "finish_write_shape12" h:ident good:ident : tactic => `(tactic|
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
     | (apply (good_append12 _ _).mpr; exact ⟨$good,by simp [GoodEntries12]⟩)))

theorem root_shape12 {R : Type} (a : solana_account_info.AccountInfo)
    (pw : pair_forest.RootPageWriteV1) (initial out : List (Entry R))
    (h : rootWrites a pw initial = .ok (.Ok (),out))
    (good : GoodEntries12 initial) : GoodEntries12 out := by
  cases pw <;> unfold rootWrites write emit at h
  all_goals finish_write_shape12 h good

theorem initialize_writes_shape12 {R : Type} (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
    (lanes : Slice (Array U8 768#usize)) (initial out : List (Entry R))
    (h : initializeWrites accounts created master lanes initial = .ok (.Ok (),out))
    (good : GoodEntries12 initial) : GoodEntries12 out := by
  unfold initializeWrites write emit at h
  finish_write_shape12 h good

theorem checkpoint_writes_shape12 {R : Type} (ca ma : solana_account_info.AccountInfo)
    (len : Usize) (ci : Array U8 192#usize) (mi : Array U8 384#usize)
    (initial out : List (Entry R))
    (h : checkpointWrites ca ma len ci mi initial = .ok (.Ok (),out))
    (good : GoodEntries12 initial) : GoodEntries12 out := by
  unfold checkpointWrites write emit at h
  finish_write_shape12 h good

theorem deposit_writes_shape12 {R : Type} (accounts : Slice solana_account_info.AccountInfo)
    (index : Usize) (created : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
    (inputs : pair_forest.DepositInputsV1) (initial out : List (Entry R))
    (h : depositWrites accounts index created mode inputs initial = .ok (.Ok (),out))
    (good : GoodEntries12 initial) : GoodEntries12 out := by
  unfold depositWrites write emit at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    apply root_shape12 _ _ _ _ h
    apply (good_append12 _ _).mpr
    exact ⟨good,by simp [GoodEntries12]⟩

/-- The three requested handlers, using their actual computed logs. AS8I here
acts on an already initialized selected vault; this is not its creation claim. -/
theorem initialize_shape12 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : initializeTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
    GoodEntries12 out := by
  unfold initializeTrace nativeInitializeTrace at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    try unfold create_initialize_accounts_v1Trace at *
    try unfold create_native_initialize_accounts_v1Trace at *
    obtain ⟨calls,source,logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    simp only [List.nil_append] at logEq
    apply initialize_writes_shape12 _ _ _ _ _ _ (by assumption)
    rw [logEq]
    first
    | exact good_pool12 _ calls (safe_pair_forest_create_initialize_accounts_v1 inst _ _ _ _ _ _ source (by simp [GoodLog]))
    | exact good_pool12 _ calls (safe_pair_forest_create_native_initialize_accounts_v1 inst _ _ _ _ _ _ _ source (by simp [GoodLog]))

theorem checkpoint_shape12 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : checkpointTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
    GoodEntries12 out := by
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
    apply checkpoint_writes_shape12 _ _ _ _ _ _ _ (by assumption)
    rw [logEq]
    exact good_pool12 _ calls (safe_pair_forest_create_checkpoint_account_if_needed_v1 inst _ _ _ _ _ _ _ source (by simp [GoodLog]))

theorem deposit_shape12 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : depositTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
    GoodEntries12 out := by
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
    have pg := safe_pair_forest_prepare_deposit_writable_page_v1 inst _ _ _ _ _ _ _ _ _ _ _ prepare (by simp [GoodLog])
    have sg := safe_pair_forest_settle_deposit_transfer_v1 inst _ _ _ _ _ _ _ settle (by simp [GoodLog])
      (adjust_deposit_plan_safe _ _ _ (deposit_plan_safe _ _ _ _ _ _ _ _ (by assumption)) (by assumption))
    simp only [Prod.mk.injEq] at *
    repeat' casesm _ ∧ _
    subst_vars
    apply deposit_writes_shape12 _ _ _ _ _ _ _ (by assumption)
    try simp only [List.nil_append]
    exact (good_append12 _ _).mpr ⟨good_pool12 _ pre pg,good_pool12 _ post sg⟩

#print axioms good_append12
#print axioms good_pool12
#print axioms root_shape12
#print axioms initialize_writes_shape12
#print axioms checkpoint_writes_shape12
#print axioms deposit_writes_shape12
#print axioms initialize_shape12
#print axioms checkpoint_shape12
#print axioms deposit_shape12
end AspisRefine.Pool.VaultConfig.Handlers12
end
