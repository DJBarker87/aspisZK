import RuntimeCpi_S2TrustedSdkBorrow_ownerCopy6
import RuntimeCpi_S2TrustedSdkBorrow_unsignedCopyFrame6
import SdkInstructionBuilders_unseededWritable6
import AspisStateRawCheckpoint5
import AspisStateInitializeLog11

/-! Retained source copies on the ordered complete-trace endpoint fold. -/
noncomputable section
namespace AspisRefine.State.RawRetained6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.RawPdaCopy5
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem owner_copy_endpoint6
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
    (before : PhysicalAccountState)
    (r a : processor.SolanaPoolCpiRuntimeV1) (initial out : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (payer target system : solana_account_info.AccountInfo) (payerOwner : solana_pubkey.Pubkey)
    (size : Usize) (pool : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (owner : solana_pubkey.Pubkey) (copy : account_write.AccountCopyV1)
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) (r,initial)
      payer payerOwner target system size pool seeds = .ok (.Ok (owner,copy),(a,out))) :
    fold u s v w before (out.map Entry.pool) target.key = copy := by
  have raw (r a : processor.SolanaPoolCpiRuntimeV1) (ix infos seeds oi ci owner copy)
      (call : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1
        r ix infos seeds oi ci = .ok (.Ok (owner,copy),a)) :
      account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ci = .ok (.Ok (owner,copy)) := by
    unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1 at call
    obtain ⟨answer,hr,he⟩ := bind_ok_inv _ _ _ call
    have eq := congrArg Prod.fst (Result.ok_injective he)
    simp only at eq
    rwa [eq] at hr
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1 at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    copy_clone_subst5 clone
    unfold logged appendCall at h
    dsimp only at h
    trace_steps h
    all_goals
      have he := Result.ok_injective h
      try casesm* _ × _
      cases he
      simp only [Aeneas.Std.lift,Result.ok.injEq] at *
      subst_vars
      simp only [List.map_append,List.map_singleton,fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect,poolEffect]
      change s _ _ _ _ _ = copy
      apply visible _ _ _ 0#usize 1#usize owner copy _ _
      · apply raw; assumption
      · simp [Array.to_slice,Array.make,Slice.index_usize]

theorem raw_invoke6 (r a : processor.SolanaPoolCpiRuntimeV1) (ix infos)
    (answer : core.result.Result (Unit) solana_program_error.ProgramError)
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke r ix infos = .ok (answer,a)) :
    solana_program.program.invoke ix infos = .ok answer := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke at h
  obtain ⟨result,hr,he⟩ := bind_ok_inv _ _ _ h
  have eq := congrArg Prod.fst (Result.ok_injective he)
  simp only at eq
  rwa [eq] at hr

theorem raw_invoke_signed6 (r a : processor.SolanaPoolCpiRuntimeV1) (ix infos seeds)
    (answer : core.result.Result (Unit) solana_program_error.ProgramError)
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed r ix infos seeds = .ok (answer,a)) :
    solana_program.program.invoke_signed ix infos seeds = .ok answer := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed at h
  obtain ⟨result,hr,he⟩ := bind_ok_inv _ _ _ h
  have eq := congrArg Prod.fst (Result.ok_injective he)
  simp only at eq
  rwa [eq] at hr

theorem raw_invoke_copy_v16 (r a : processor.SolanaPoolCpiRuntimeV1) (ix infos ci)
    (answer : core.result.Result (account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_v1 r ix infos ci = .ok (answer,a)) :
    account_write.invoke_copy_v1 ix infos ci = .ok answer := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_v1 at h
  obtain ⟨result,hr,he⟩ := bind_ok_inv _ _ _ h
  have eq := congrArg Prod.fst (Result.ok_injective he)
  simp only at eq
  rwa [eq] at hr

theorem raw_invoke_copy_two_v16 (r a : processor.SolanaPoolCpiRuntimeV1) (ix infos ci di)
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1 r ix infos ci di = .ok (answer,a)) :
    account_write.invoke_copy_two_v1 ix infos ci di = .ok answer := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1 at h
  obtain ⟨result,hr,he⟩ := bind_ok_inv _ _ _ h
  have eq := congrArg Prod.fst (Result.ok_injective he)
  simp only at eq
  rwa [eq] at hr

theorem raw_invoke_signed_copy_v16 (r a : processor.SolanaPoolCpiRuntimeV1) (ix infos seeds ci)
    (answer : core.result.Result (account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 r ix infos seeds ci = .ok (answer,a)) :
    account_write.invoke_signed_copy_v1 ix infos seeds ci = .ok answer := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 at h
  obtain ⟨result,hr,he⟩ := bind_ok_inv _ _ _ h
  have eq := congrArg Prod.fst (Result.ok_injective he)
  simp only at eq
  rwa [eq] at hr

theorem raw_invoke_signed_copy_owner_and_account_v16 (r a : processor.SolanaPoolCpiRuntimeV1) (ix infos seeds oi ci)
    (answer : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1 r ix infos seeds oi ci = .ok (answer,a)) :
    account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ci = .ok answer := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1 at h
  obtain ⟨result,hr,he⟩ := bind_ok_inv _ _ _ h
  have eq := congrArg Prod.fst (Result.ok_injective he)
  simp only at eq
  rwa [eq] at hr

theorem continued6 {A : Type} (answer : core.result.Result A solana_program_error.ProgramError) (value : A)
    (h : core.result.Result.Insts.CoreOpsTry.branch answer = .ok (.Continue value)) :
    answer = .Ok value := by
  cases answer <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch]

open Lean Meta Elab Tactic in
elab "unit_successes6" : tactic => withMainContext do
  let ctx ← getLCtx
  for d in ctx do
    unless d.isImplementationDetail do
      let ty ← instantiateMVars d.type
      if ← isDefEq ty (← Term.elabType (← `(core.result.Result Unit solana_program_error.ProgramError))) then
        let term ← Term.exprToSyntax (mkFVar d.fvarId)
        evalTactic (← `(tactic| try have success6 : $term = .Ok () := continued6 _ _ (by assumption)))
  evalTactic (← `(tactic| subst_vars))

theorem owner_copy_frame6
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
    (before : PhysicalAccountState)
    (r a : processor.SolanaPoolCpiRuntimeV1) (initial out : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (payer target system : solana_account_info.AccountInfo) (payerOwner : solana_pubkey.Pubkey)
    (size : Usize) (pool : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (owner : solana_pubkey.Pubkey) (copy : account_write.AccountCopyV1)
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) (r,initial)
      payer payerOwner target system size pool seeds = .ok (.Ok (owner,copy),(a,out))) :
    ∀ key, key ≠ payer.key → key ≠ target.key →
    fold u s v w before (out.map Entry.pool) key =
      fold u s v w before (initial.map Entry.pool) key := by
  intro key np nt
  have nc (ix : solana_instruction.Instruction) (amount space : U64)
      (built : solana_system_interface.instruction.create_account payer.key target.key amount space pool = .ok ix) :
      ¬ instructionWritable ix key := fun hw => (builders.1 _ _ _ _ _ _ built key hw).elim np nt
  have na (ix : solana_instruction.Instruction) (space : U64)
      (built : solana_system_interface.instruction.allocate target.key space = .ok ix) :
      ¬ instructionWritable ix key := fun hw => nt (builders.2.1 _ _ _ built key hw)
  have ns (ix : solana_instruction.Instruction)
      (built : solana_system_interface.instruction.assign target.key pool = .ok ix) :
      ¬ instructionWritable ix key := fun hw => nt (builders.2.2 _ _ _ built key hw)
  have nf (ix : solana_instruction.Instruction) (amount : U64)
      (built : solana_system_interface.instruction.transfer payer.key target.key amount = .ok ix) :
      ¬ instructionWritable ix key := fun hw => (transfer _ _ _ _ built key hw).elim np nt
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1 at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    copy_clone_subst5 clone
    unfold logged appendCall at h
    dsimp only at h
    trace_steps h
    all_goals
      have he := Result.ok_injective h
      try casesm* _ × _
      cases he
      simp only [Aeneas.Std.lift,Result.ok.injEq] at *
      subst_vars
      simp only [List.map_append,List.map_singleton,fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect,poolEffect]
      unit_successes6
      repeat' first
      | rw [cr _ _ _ _ _ _ _ _ (raw_invoke_signed_copy_owner_and_account_v16 _ _ _ _ _ _ _ _ (by assumption)) key
          (by first | exact nc _ _ _ (by assumption) | exact ns _ (by assumption))]
      | rw [sr _ _ _ _ (raw_invoke_signed6 _ _ _ _ _ _ (by assumption)) key
          (na _ _ (by assumption))]
      | rw [ur _ _ _ (raw_invoke6 _ _ _ _ _ (by assumption)) key
          (nf _ _ (by assumption))]

set_option pp.fullNames true
set_option pp.piBinderNames true
#print axioms raw_invoke6
#print axioms raw_invoke_signed6
#print axioms raw_invoke_copy_v16
#print axioms raw_invoke_copy_two_v16
#print axioms raw_invoke_signed_copy_v16
#print axioms raw_invoke_signed_copy_owner_and_account_v16
#print axioms continued6
#check @owner_copy_frame6
#print axioms owner_copy_frame6
#check @owner_copy_endpoint6
#print axioms owner_copy_endpoint6
end AspisRefine.State.RawRetained6
end
