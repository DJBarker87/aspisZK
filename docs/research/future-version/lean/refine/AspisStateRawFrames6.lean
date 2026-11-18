import AspisStateRawRetained6
noncomputable section
namespace AspisRefine.State.RawRetained6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.RawPdaCopy5
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
theorem pda_frame6
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (before : PhysicalAccountState)
    (r a : processor.SolanaPoolCpiRuntimeV1) (initial out : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (payer target system : solana_account_info.AccountInfo) (payerOwner : solana_pubkey.Pubkey)
    (size : Usize) (pool : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (h : processor.create_or_allocate_pda_v1 (logged solana) (r,initial)
      payer payerOwner target system size pool seeds = .ok (.Ok (),(a,out))) :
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
  unfold processor.create_or_allocate_pda_v1 at h
  trace_steps h
  all_goals
    try casesm* _ × _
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
      | rw [sr _ _ _ _ (raw_invoke_signed6 _ _ _ _ _ _ (by assumption)) key
          (by first | exact nc _ _ _ (by assumption) | exact ns _ (by assumption) | exact na _ _ (by assumption))]
      | rw [ur _ _ _ (raw_invoke6 _ _ _ _ _ (by assumption)) key
          (nf _ _ (by assumption))]

theorem pda_copy_frame6
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s)
    (before : PhysicalAccountState)
    (r a : processor.SolanaPoolCpiRuntimeV1) (initial out : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (payer target system : solana_account_info.AccountInfo)
    (size : Usize) (pool : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (copy : account_write.AccountCopyV1)
    (h : processor.create_or_allocate_pda_copy_v1 (logged solana) (r,initial)
      payer target system size pool seeds = .ok (.Ok copy,(a,out))) :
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
  unfold processor.create_or_allocate_pda_copy_v1 at h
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
      | rw [cr _ _ _ _ _ _ (by rw [← boundary]; exact raw_invoke_signed_copy_v16 _ _ _ _ _ _ _ (by assumption)) key
          (by first | exact nc _ _ _ (by assumption) | exact ns _ (by assumption))]
      | rw [sr _ _ _ _ (raw_invoke_signed6 _ _ _ _ _ _ (by assumption)) key
          (na _ _ (by assumption))]
      | rw [ur _ _ _ (raw_invoke6 _ _ _ _ _ (by assumption)) key
          (nf _ _ (by assumption))]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @pda_frame6
#check @pda_copy_frame6
#print axioms pda_frame6
#print axioms pda_copy_frame6
end AspisRefine.State.RawRetained6
end
