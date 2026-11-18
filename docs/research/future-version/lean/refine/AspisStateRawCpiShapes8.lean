import AspisStateRawCpiInitialize8

noncomputable section
namespace AspisRefine.State.RawCpi8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig
open AspisRefine.State.Fold9

/-- Source-only shape: no verifier entry, and every Pool CPI has builder/tag
provenance. WRITEs are classified separately by round 6. -/
def GoodEntries8 {R : Type} (key : solana_pubkey.Pubkey) (log : List (Entry R)) : Prop :=
  ∀ e ∈ log, match e with
    | .pool c => SafeIx8 key (instruction c)
    | .WRITE _ _ _ _ _ => True
    | .verifier _ => False

theorem good_append8 {R : Type} (key : solana_pubkey.Pubkey) (a b : List (Entry R)) :
    GoodEntries8 key (a ++ b) ↔ GoodEntries8 key a ∧ GoodEntries8 key b := by
  simp only [GoodEntries8,List.mem_append,or_imp,forall_and]

theorem good_pool8 {R : Type} (key : solana_pubkey.Pubkey) (r : R) (calls : List (CallRecord R))
    (h : GoodLog8 key (r,calls)) : GoodEntries8 key (calls.map Entry.pool) := by
  intro e member
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp member
  exact h c hc

macro "finish_write_shape8" key:ident h:ident good:ident : tactic => `(tactic|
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
     | (apply (good_append8 $key _ _).mpr; exact ⟨$good,by simp [GoodEntries8]⟩)))

theorem root_shape8 {R : Type} (key : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (pw : pair_forest.RootPageWriteV1) (initial out : List (Entry R))
    (h : rootWrites a pw initial = .ok (.Ok (),out))
    (good : GoodEntries8 key initial) : GoodEntries8 key out := by
  cases pw <;> unfold rootWrites write emit at h
  all_goals finish_write_shape8 key h good

theorem initialize_writes_shape8 {R : Type} (key : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
    (lanes : Slice (Array U8 768#usize)) (initial out : List (Entry R))
    (h : initializeWrites accounts created master lanes initial = .ok (.Ok (),out))
    (good : GoodEntries8 key initial) : GoodEntries8 key out := by
  unfold initializeWrites write emit at h
  finish_write_shape8 key h good

theorem checkpoint_writes_shape8 {R : Type} (key : solana_pubkey.Pubkey) (ca ma : solana_account_info.AccountInfo)
    (len : Usize) (ci : Array U8 192#usize) (mi : Array U8 384#usize)
    (initial out : List (Entry R))
    (h : checkpointWrites ca ma len ci mi initial = .ok (.Ok (),out))
    (good : GoodEntries8 key initial) : GoodEntries8 key out := by
  unfold checkpointWrites write emit at h
  finish_write_shape8 key h good

theorem deposit_writes_shape8 {R : Type} (key : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (index : Usize) (created : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
    (inputs : pair_forest.DepositInputsV1) (initial out : List (Entry R))
    (h : depositWrites accounts index created mode inputs initial = .ok (.Ok (),out))
    (good : GoodEntries8 key initial) : GoodEntries8 key out := by
  unfold depositWrites write emit at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    apply root_shape8 key _ _ _ _ h
    apply (good_append8 key _ _).mpr
    exact ⟨good,by simp [GoodEntries8]⟩

/-- The three requested handlers, using their actual computed logs. AS8I here
acts on an already initialized selected vault; this is not its creation claim. -/
theorem initialize_shape8 {R : Type} (key : solana_pubkey.Pubkey)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : initializeTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
    (∀ a, Slice.index_usize accounts 10#usize = .ok a → a.key ≠ key) →
    GoodEntries8 key out := by
  intro apart
  unfold initializeTrace at h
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
    unfold create_initialize_accounts_v1Trace at *
    obtain ⟨calls,source,logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    simp only [List.nil_append] at logEq
    apply initialize_writes_shape8 key _ _ _ _ _ _ (by assumption)
    rw [logEq]
    exact good_pool8 key _ calls (safe_pair_forest_create_initialize_accounts_v1 key inst _ _ _ _ _ _ source metas apart (by simp [GoodLog8]))

theorem checkpoint_shape8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : checkpointTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
    GoodEntries8 key out := by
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
    apply checkpoint_writes_shape8 key _ _ _ _ _ _ _ (by assumption)
    rw [logEq]
    exact good_pool8 key _ calls (safe_pair_forest_create_checkpoint_account_if_needed_v1 key inst _ _ _ _ _ _ _ source (by simp [GoodLog8]))

theorem safe_pair_forest_settle_deposit_transfer_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo) (token_start : Std.Usize) (transfer_plan : vault.LegacyDepositTransferPlanV1) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.settle_deposit_transfer_v1 (logged inst) runtime accounts token_start transfer_plan = .ok (answer,final))
    (hi : GoodLog8 key runtime) (hplan : SafeIx8 key transfer_plan.instruction) : GoodLog8 key final := by
  unfold pair_forest.settle_deposit_transfer_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8


theorem deposit_shape8 {R : Type} (key : solana_pubkey.Pubkey)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun k => (before k).copied_data.deref)) (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : depositTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
    AspisRefine.State.Fold8.ExistingMarker8 program before key → GoodEntries8 key out := by
  intro old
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
    have pg := safe_pair_forest_prepare_deposit_writable_page_v1 key inst _ _ _ _ _ _ _ _ _ prepare (by simp [GoodLog8])
    have sg := safe_pair_forest_settle_deposit_transfer_v1 key inst _ _ _ _ _ _ settle (by simp [GoodLog8])
      (Or.inr (deposit_root_writable_exclusion9 metas before borrow _ _ _ _ _ _ (by assumption) key old))
    simp only [Prod.mk.injEq] at *
    repeat' casesm _ ∧ _
    subst_vars
    apply deposit_writes_shape8 key _ _ _ _ _ _ _ (by assumption)
    try simp only [List.nil_append]
    exact (good_append8 key _ _).mpr ⟨good_pool8 key _ pre pg,good_pool8 key _ post sg⟩

#print axioms good_append8
#print axioms good_pool8
#print axioms root_shape8
#print axioms initialize_writes_shape8
#print axioms checkpoint_writes_shape8
#print axioms deposit_writes_shape8
#print axioms initialize_shape8
#print axioms checkpoint_shape8
#print axioms deposit_shape8
end AspisRefine.State.RawCpi8
end
