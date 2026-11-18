import AspisStateRawCpiTerminal8
import RuntimeCpi_poolReadonly8
import AspisStateRawDesign1

/-! F5 scope fold: source-derived CPI/WRITE classification, then one endpoint.
No raw child of a Pool scope is traversed or counted separately. -/
noncomputable section
namespace AspisRefine.State.RawPool8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Handlers12
open AspisRefine.State.RawCpi8 AspisRefine.State.Fold9
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem all_source_scope8
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun k => (before k).copied_data.deref))
    (pool system : solana_pubkey.Pubkey) (systemId : solana_sdk_ids.system_program.id = .ok system)
    (distinct : pool ≠ system) (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before)
    (kind : Write6.HandlerKind) (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (source : Write6.SourceLog solana pool accounts kind log)
    (key : solana_pubkey.Pubkey) (old : Fold8.ExistingMarker8 pool before key) :
    GoodScope8 key log := by
  cases source with
  | «initialize» data rent r s log h =>
    apply scope_of_good8 key log
    apply initialize_shape8 key metas solana pool accounts data rent r s log h
    unfold initializeTrace at h
    repeat' (trace_steps h; casesm _ × _)
    all_goals
      obtain ⟨mint,va,hm,hva,planned⟩ := Initialize11.initialize_plan_vault11 pool accounts _ (by assumption)
      intro a input same
      have identical := Result.ok_injective (hva.symm.trans input)
      cases identical
      have forbidden := Initialize11.vault_plan_excludes_marker11 eqRow before borrow pool _ mint.key system
        systemId distinct va (owners _ _ hva) _ planned
      apply forbidden
      rwa [same]
  | checkpoint data rent r s log h =>
    exact scope_of_good8 key log (checkpoint_shape8 key solana pool accounts data rent r s log h)
  | deposit data rent r s log h =>
    exact scope_of_good8 key log (deposit_shape8 key metas before borrow solana pool accounts data rent r s log h old)
  | terminal data slot rent r s log h =>
    exact terminal_scope8 metas eqRow before borrow key pool accounts data slot rent r s log h old

/-- Builder identity only. The selected Pool/System distinction is the F2
precondition, not an inferred deployment observation. -/
theorem system_program_ne_pool8 (builders : SystemBuilders12)
    (pool system : solana_pubkey.Pubkey) (id : solana_sdk_ids.system_program.id = .ok system)
    (distinct : pool ≠ system) (ix : solana_instruction.Instruction) (built : SystemBuilt ix) :
    ix.program_id ≠ pool := by
  obtain ⟨create,transfer,allocate,assign,createSeed,allocateSeed,assignSeed,_⟩ := builders
  have identity : ∃ actual, solana_sdk_ids.system_program.id = .ok actual ∧ ix.program_id = actual := by
    cases built with
    | create p a n z o h => exact create p a n z o ix h
    | transfer p a n h => exact transfer p a n ix h
    | allocate a z h => exact allocate a z ix h
    | assign a o h => exact assign a o ix h
    | createSeed p a b seed n z o h => exact createSeed p a b seed n z o ix h
    | allocateSeed a b seed z o h => exact allocateSeed a b seed z o ix h
    | assignSeed a b seed o h => exact assignSeed a b seed o ix h
  obtain ⟨actual,ha,hi⟩ := identity
  have same : actual = system := Result.ok_injective (ha.symm.trans id)
  rw [hi,same]
  exact Ne.symm distinct

theorem cpi_fields8 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
    (readonly : AspisContracts.RuntimeCpi.poolReadonly8 u s)
    (builders : SystemBuilders12) (pool system : solana_pubkey.Pubkey)
    (id : solana_sdk_ids.system_program.id = .ok system) (distinct : pool ≠ system)
    (before : PhysicalAccountState) (key : solana_pubkey.Pubkey)
    (owner : (before key).copied_owner = pool) (c : CallRecord R)
    (shape : SafeIx8 key (instruction c)) :
    systemConfig5 (poolEffect u s before c key) = systemConfig5 (before key) := by
  rcases shape with built | absent
  · have ne := system_program_ne_pool8 builders pool system id distinct (instruction c) built
    have frame := foreign pool (instruction c) before key owner ne
    cases c <;> first | exact frame.1 _ | exact frame.2 _ _
  · have frame : poolEffect u s before c key = before key := by
      cases c <;> first | exact readonly.1 _ _ _ _ absent | exact readonly.2 _ _ _ _ _ absent
    rw [frame]

/-- Induction is on the source-computed primitive fold, not the raw children.
Only owner/data are preserved: fees and funding may affect marker lamports. -/
theorem fold_fields8 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
    (readonly : AspisContracts.RuntimeCpi.poolReadonly8 u s)
    (verifier : AspisContracts.RuntimeCpi.readonly16 v)
    (write : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (builders : SystemBuilders12) (pool system : solana_pubkey.Pubkey)
    (id : solana_sdk_ids.system_program.id = .ok system) (distinct : pool ≠ system)
    (key : solana_pubkey.Pubkey) (log : List (Entry R))
    (shape : GoodScope8 key log)
    (excluded : ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ log → a.key ≠ key)
    (before : PhysicalAccountState) (bounds : AllWriteBounds9 u s v w before log)
    (owner : (before key).copied_owner = pool) :
    systemConfig5 (fold u s v w before log key) = systemConfig5 (before key) := by
  induction log generalizing before with
  | nil => rfl
  | cons e rest ih =>
    have step : systemConfig5 (effect u s v w before e key) = systemConfig5 (before key) := by
      have one := shape e List.mem_cons_self
      cases e with
      | pool c => exact cpi_fields8 u s foreign readonly builders pool system id distinct before key owner c one
      | verifier c =>
        cases c with
        | invoke_for_return_data r a ix infos answer =>
          change systemConfig5 (v ix infos before key) = _
          rw [verifier ix infos before key (one key)]
      | WRITE a start stop bytes answer =>
        obtain ⟨_,hs,hz,he,ok⟩ := bounds [] rest a start stop bytes answer rfl
        have same := (write a start stop bytes before hs hz he ok).2.2.2 key
          (Ne.symm (excluded a start stop bytes answer List.mem_cons_self))
        change systemConfig5 (w a start stop bytes before key) = _
        rw [same]
    have tail : GoodScope8 key rest := fun x hx => shape x (List.mem_cons_of_mem _ hx)
    have ex : ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ rest → a.key ≠ key :=
      fun a lo hi bytes ans mem => excluded a lo hi bytes ans (List.mem_cons_of_mem _ mem)
    have tb : AllWriteBounds9 u s v w (effect u s v w before e) rest := by
      intro prior tail a start stop bytes answer split
      have b := bounds (e :: prior) tail a start stop bytes answer (by rw [split]; rfl)
      exact b
    exact (ih tail ex (effect u s v w before e) tb ((congrArg Prod.fst step).trans owner)).trans step

theorem recorded_of_fields8 (pool : solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (key : solana_pubkey.Pubkey) (nf : RawDesign1.Nullifier1)
    (same : systemConfig5 (after key) = systemConfig5 (before key))
    (old : RawDesign1.Recorded1 pool before key nf) : RawDesign1.Recorded1 pool after key nf := by
  have own := congrArg Prod.fst same
  have bytes : (after key).copied_data = (before key).copied_data := congrArg Prod.snd same
  rcases old with ⟨occupied,size,payload,decoded,nullifier⟩
  refine ⟨⟨own.trans occupied.1,?_⟩,?_,payload,?_,nullifier⟩
  · rw [bytes]; exact occupied.2
  · rw [bytes]; exact size
  · rw [bytes]; exact decoded

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @all_source_scope8
#check @fold_fields8
#print axioms all_source_scope8
#print axioms system_program_ne_pool8
#print axioms cpi_fields8
#print axioms fold_fields8
#print axioms recorded_of_fields8
end AspisRefine.State.RawPool8
end
