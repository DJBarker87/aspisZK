import AspisStateRawSource4
import AspisStateSystemFunding11
import AspisStateEntryOwner11

/-! STATE-RAW F2: instantiate source/SDK/runtime boundaries on one raw frame.
The successful Pool scope is summarized once by its computed endpoint fold.
System predecessors are prefixes of THAT computed log, never a separately
supplied observation history or guessed raw-child list. Prefix boundary
instances below are the adopted funding-owner row at those exact states.
F3--F9 (bounds, old-marker induction, codec/address joins) are not assumed. -/
noncomputable section
namespace AspisRefine.State.RawOccurrence4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31 VaultConfig VaultCons.Trace6

/-- This exact source-log position's predecessor and successor are obtained by
folding the original scope entry and prefix. No root-entry substitution at the
System boundary. The suffix starts at poolEffect on that same predecessor. -/
theorem pool_position4 {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (before : PhysicalAccountState)
    (prior tail : List (Entry R)) (call : CallRecord R) :
    fold u s v w before (prior ++ .pool call :: tail) =
      fold u s v w (poolEffect u s (fold u s v w before prior) call) tail := by
  simp only [fold,List.foldl_append,List.foldl_cons,effect]

/-- Input/read correspondence at the selected raw frame. EntryOwner is applied
at the actual accounts index, and the SDK read boundary at root.pre. This is
an entry-snapshot statement, not a stale-handle equation after a CPI. -/
theorem frame_reads4 (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (owner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body))
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (i : Usize) (account : solana_account_info.AccountInfo)
    (passed : Slice.index_usize accounts i = .ok account)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (bytes : Slice U8)
    (read : solana_account_info.AccountInfo.try_borrow_data account = .ok (.Ok guard,release))
    (deref : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes) :
    account.owner = (before account.key).copied_owner ∧
      bytes = (before account.key).copied_data.deref :=
  ⟨(owner i account passed).symm,borrow account guard release bytes read deref⟩

/-- SAME-occurrence System application. The only source selectors are the
actual computed log, its positional split and the successful builder/invoke
observations. ExistingMarker is a LOCAL induction domain at that predecessor,
not an all-prefix preservation hypothesis. Full AccountCopy equality retains
its source freshness side condition; owner/data/length need no target exclusion. -/
theorem system_position4
    (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
    (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (before : PhysicalAccountState)
    (prior tail : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (call : CallRecord processor.SolanaPoolCpiRuntimeV1)
    (_computed : Log5.processTrace5 pool accounts ix.data.slice [] =
      .ok (.Ok (),prior ++ .pool call :: tail))
    (systemRow : AspisContracts.RuntimeCpi.poolSystem u s)
    (funding : AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call (fold u s v w before prior))
    (payer target key : solana_pubkey.Pubkey) (config : Bool)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (built : systemCall5 (instruction call) payer target config true)
    (ok : System5.success call)
    (marker : Fold8.ExistingMarker8 pool (fold u s v w before prior) key) :
    payer ≠ key ∧
    (poolEffect u s (fold u s v w before prior) call key).copied_owner =
      (fold u s v w before prior key).copied_owner ∧
    (poolEffect u s (fold u s v w before prior) call key).copied_data.deref.val.length =
      (fold u s v w before prior key).copied_data.deref.val.length ∧
    (poolEffect u s (fold u s v w before prior) call key).copied_data =
      (fold u s v w before prior key).copied_data ∧
    (key ≠ target → poolEffect u s (fold u s v w before prior) call key =
      fold u s v w before prior key) := by
  have fields := Funding11.system_marker_fields11 u s systemRow call _ pool system payer target key
    config true systemId built ok distinct marker
  exact ⟨Funding11.seeded_marker_payer_exclusion11 call _ funding pool system payer target key
    config systemId built ok distinct marker,fields.1,fields.2.1,fields.2.2,
    fun fresh => Funding11.system_funding_marker_unchanged11 u s systemRow call _ funding
      pool system payer target key config systemId built ok distinct marker fresh⟩

/-- F2 on a selected raw successful Pool frame, at any height. The accounts,
program and data are taken FROM the raw constructor; there are no independently
chosen source inputs or source-success premise. Completeness supplies raw exec;
RuntimePoolOutcome3 supplies emitted success/log computation; the unchanged
RuntimeFaithfulPool6 folds that very log. The adopted funding row is instantiated
only on matching computed source positions, with the same primitive meanings.
The read/owner and AS8I plan consequences below are separate projections of
adopted entry/SDK boundaries, not fields added to the outcome contract. -/
theorem f2_same_frame4
    (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (writes : Writes6) (exec : Exec6)
    (ix : solana_instruction.Instruction) (program : ix.program_id = pool)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
      (.call ix accounts signers before after true body) (.call ix accounts signers before after true body))
    (outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (faithful : AspisContracts.RuntimeFaithfulPool6 pool accounts ix.data.slice u s v w
      (.call ix accounts signers before after true body))
    (owner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body))
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (systemRow : AspisContracts.RuntimeCpi.poolSystem u s)
    (funding : ∀ prior call tail,
      Log5.processTrace5 pool accounts ix.data.slice [] = .ok (.Ok (),prior ++ .pool call :: tail) →
      AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call (fold u s v w before prior)) :
    exec ix before = some after ∧
    processor.process_instruction pool accounts ix.data.slice = .ok (.Ok ()) ∧
    Fold8.EntryOwner8 accounts before ∧
    (∀ i account, Slice.index_usize accounts i = .ok account →
      ∀ guard release bytes,
      solana_account_info.AccountInfo.try_borrow_data account = .ok (.Ok guard,release) →
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes →
      bytes = (before account.key).copied_data.deref) ∧
    (∀ plan, pair_forest.plan_initialize_accounts_v1 pool accounts = .ok (.Ok plan) →
      ∃ mint account,
      Slice.index_usize accounts 9#usize = .ok mint ∧
      Slice.index_usize accounts 10#usize = .ok account ∧
      ¬ Fold8.ExistingMarker8 pool before account.key) ∧
    ∃ log, Log5.processTrace5 pool accounts ix.data.slice [] = .ok (.Ok (),log) ∧
      (∃ kind, Write6.SourceLog
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 pool accounts kind log) ∧
      after = fold u s v w before log ∧
      ∀ prior call tail, log = prior ++ .pool call :: tail →
      ∀ payer target key config,
      systemCall5 (instruction call) payer target config true → System5.success call →
      Fold8.ExistingMarker8 pool (fold u s v w before prior) key →
      payer ≠ key ∧
      systemConfig5 (poolEffect u s (fold u s v w before prior) call key) =
        systemConfig5 (fold u s v w before prior key) ∧
      (key ≠ target → poolEffect u s (fold u s v w before prior) call key =
        fold u s v w before prior key) := by
  obtain ⟨source,log,computed⟩ := outcome program rfl
  refine ⟨complete.2.1,source,Initialize11.entry_owner_compat11 accounts _ owner,?_,?_,
    log,computed,RawSource4.process_source4 pool accounts ix.data.slice log computed,
    faithful rfl log computed,?_⟩
  · intro _ account _ guard release bytes read deref
    exact borrow account guard release bytes read deref
  · intro plan planned
    exact Initialize11.initialize_root_vault_exclusion11 eqRow (.call ix accounts signers before after true body) borrow pool system
      systemId distinct accounts owner plan planned
  · intro prior call tail split payer target key config built ok marker
    have comp := computed
    rw [split] at comp
    obtain ⟨payerNe,ho,_,hd,whole⟩ := system_position4 pool system distinct ix accounts u s v w before
      prior tail call comp systemRow (funding prior call tail comp) payer target key config systemId built ok marker
    exact ⟨payerNe,Prod.ext ho hd,whole⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @pool_position4
#check @frame_reads4
#check @system_position4
#check @f2_same_frame4
#print axioms pool_position4
#print axioms frame_reads4
#print axioms system_position4
#print axioms f2_same_frame4
end AspisRefine.State.RawOccurrence4
end
