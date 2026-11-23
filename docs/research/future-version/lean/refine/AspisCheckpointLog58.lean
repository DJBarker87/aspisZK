import AspisVaultConfig21

/-! Round 58, part 2. Every CPI that a successful run of the emitted checkpoint-update instruction
(`pair_forest.process_pair_forest_checkpoint_with_runtime_v1`, Pool `Funs.lean`) records is one of the four System instructions
create_account, transfer, allocate, assign, as built by the pinned System-interface builders.

`Sys4 ix`: `ix` is the output of one of those four builders. `SysLog58 state`: every record of the log satisfies `Sys4`.
`SafeIx` of AspisVaultCallSafety.lean admits, besides the seven System builders, Token instructions with tag 12 or 18; the three
emitted functions on the path of the checkpoint instruction that touch the runtime log
(`processor.create_or_allocate_pda_copy_v1`, `pair_forest.create_checkpoint_account_if_needed_v1`,
`pair_forest.process_pair_forest_checkpoint_with_runtime_v1`) are shown to preserve the strictly stronger `SysLog58`,
by the same step tactics as `safe_*` (AspisVaultHandlerCalls.lean). Nothing is assumed about the runtime `inst`.

`checkpoint_log_system58`: from the success of the instruction under an arbitrary runtime (not the logged one) there is a log, the
logged run returns the same answer and runtime, and every record of the log is a `Sys4` instruction.
`sys4_program58`: with the four adopted SdkInstructionBuilders rows (create_account, transfer, allocate, assign), such an
instruction is addressed to the System program. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2 Logged28

inductive Sys4 (ix : solana_instruction.Instruction) : Prop where
  | create (payer account : solana_pubkey.Pubkey) (lamports space : U64) (owner : solana_pubkey.Pubkey)
      (h : solana_system_interface.instruction.create_account payer account lamports space owner = .ok ix)
  | transfer (payer account : solana_pubkey.Pubkey) (lamports : U64)
      (h : solana_system_interface.instruction.transfer payer account lamports = .ok ix)
  | allocate (account : solana_pubkey.Pubkey) (space : U64)
      (h : solana_system_interface.instruction.allocate account space = .ok ix)
  | assign (account owner : solana_pubkey.Pubkey)
      (h : solana_system_interface.instruction.assign account owner = .ok ix)

def SysLog58 {R : Type} (state : R × List (CallRecord R)) : Prop :=
  ∀ record ∈ state.2, Sys4 (instruction record)

theorem append_sys58 {R A : Type} (initial final : R × List (CallRecord R))
    (call : Result (A × R)) (record : R → R → A → CallRecord R) (answer : A)
    (good : ∀ before after answer, Sys4 (instruction (record before after answer)))
    (hi : SysLog58 initial)
    (h : appendCall initial.1 initial.2 call record = .ok (answer,final)) : SysLog58 final := by
  unfold appendCall at h
  obtain ⟨⟨a,s⟩,hc,h⟩ := bind_ok_inv _ _ _ h
  have he := Result.ok_injective h
  cases he
  intro entry member
  rcases List.mem_append.mp member with left | right
  · exact hi entry left
  · obtain rfl := List.mem_singleton.mp right
    exact good _ _ _

theorem invoke_sys58 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : (logged inst).invoke initial ix infos = .ok (answer,final))
    (hi : SysLog58 initial) (hx : Sys4 ix) : SysLog58 final := by
  dsimp only [logged] at h
  refine append_sys58 initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_sys58 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed initial ix infos seeds = .ok (answer,final))
    (hi : SysLog58 initial) (hx : Sys4 ix) : SysLog58 final := by
  dsimp only [logged] at h
  refine append_sys58 initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_copy_v1_sys58 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (index : Usize)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_v1 initial ix infos seeds index = .ok (answer,final))
    (hi : SysLog58 initial) (hx : Sys4 ix) : SysLog58 final := by
  dsimp only [logged] at h
  refine append_sys58 initial final _ _ answer ?_ hi h
  intros
  exact hx

/- The builder equations in the context give `Sys4` of the instruction they build (the four builders of the checkpoint path). -/
open Lean Meta Elab Tactic in
elab "sys4_good" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOf ``Sys4 do throwError "not a Sys4 goal"
  let ix := target.getAppArgs.back!
  for d in ← getLCtx do
    let t := (← instantiateMVars d.type).consumeMData
    unless t.isAppOf ``Eq do continue
    let lhs := t.getAppArgs[1]!
    let rhs := t.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let table := [(``solana_system_interface.instruction.create_account, ``Sys4.create),
      (``solana_system_interface.instruction.transfer, ``Sys4.transfer),
      (``solana_system_interface.instruction.allocate, ``Sys4.allocate),
      (``solana_system_interface.instruction.assign, ``Sys4.assign)]
    let some (_,ctor) := table.find? (fun x => lhs.isAppOf x.1) | continue
    unless ← isDefEq rhs.getAppArgs.back! ix do continue
    let built ← mkAppM ctor (lhs.getAppArgs ++ #[mkFVar d.fvarId])
    closeMainGoal `sys4_good built
    return
  throwError "no System builder equation"

/- `source_chain` of AspisVaultSourceCalls.lean with `SysLog58` for `GoodLog`; the primitives and the generic theorems are the
`sys58` ones of this file. -/
open Lean Meta Elab Tactic in
elab "sys_chain" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOf ``SysLog58 do throwError "not a log goal"
  let state := target.getAppArgs.back!
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    let t := (← instantiateMVars d.type).consumeMData
    unless t.isAppOf ``Eq do continue
    let lhs := t.getAppArgs[1]!
    let rhs := t.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let ret := rhs.getAppArgs.back!
    let mut args := lhs.getAppArgs
    let mut fn := lhs.getAppFn
    if let .proj _ index inst := fn then
      let names := #[``processor.PoolCpiRuntimeV1.invoke,
        ``processor.PoolCpiRuntimeV1.invoke_signed,
        ``processor.PoolCpiRuntimeV1.invoke_copy_v1,
        ``processor.PoolCpiRuntimeV1.invoke_copy_two_v1,
        ``processor.PoolCpiRuntimeV1.invoke_signed_copy_v1,
        ``processor.PoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1,
        ``processor.PoolCpiRuntimeV1.invoke_signed_copy_two_v1]
      if index >= names.size then continue
      fn := mkConst names[index]!
      let rt := (← inferType inst).getAppArgs.back!
      args := #[rt,inst] ++ args
    let some f := fn.constName? | continue
    let table : List (Name × Name) := [
      (``processor.PoolCpiRuntimeV1.invoke, ``invoke_sys58),
      (``processor.PoolCpiRuntimeV1.invoke_signed, ``invoke_signed_sys58),
      (``processor.PoolCpiRuntimeV1.invoke_signed_copy_v1, ``invoke_signed_copy_v1_sys58)]
    let primitive := table.find? (fun x => x.1 == f)
    let generic := Name.str `AspisRefine.Pool.VaultConfig
      ("sys58_" ++ (f.toString.replace "AspisX2." "").replace "." "_")
    let thm := match primitive with
      | some (_,theoremName) => theoremName
      | none => generic
    unless (← getEnv).contains thm do continue
    let saved ← saveState
    try
      let out ← mkAppM ``Prod.snd #[ret]
      unless ← isDefEq out state do saved.restore; continue
      let inst := args[1]!
      unless inst.isAppOf ``logged do
        saved.restore
        continue
      let original := inst.getAppArgs.back!
      let answer ← mkAppM ``Prod.fst #[ret]
      let proofArgs := match primitive with
        | some _ => #[original,args[2]!,out] ++ args.extract 3 args.size ++ #[answer,mkFVar d.fvarId]
        | none => #[original] ++ args.extract 2 args.size ++ #[answer,out,mkFVar d.fvarId]
      let proof ← mkAppM thm proofArgs
      let gs ← goal.apply proof
      replaceMainGoal gs
      return
    catch _ => saved.restore
  throwError "no source call returning this runtime"

macro "sys_good" : tactic => `(tactic|
  (repeat' first | assumption | sys_chain | sys4_good))

theorem sys58_processor_create_or_allocate_pda_copy_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (answer : core.result.Result account_write.AccountCopyV1
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_v1 (logged inst) runtime payer account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
    (hi : SysLog58 runtime) : SysLog58 final := by
  unfold processor.create_or_allocate_pda_copy_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; sys_good)
    | sys_good

theorem sys58_pair_forest_create_checkpoint_account_if_needed_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (planned : pair_forest.PlannedPairForestCheckpointAccountsV1) (preparation : processor.FreshPdaPreparationV1) (runtime : R × List (CallRecord R)) (answer : core.result.Result (Option account_write.AccountCopyV1)
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_checkpoint_account_if_needed_v1 (logged inst) program_id accounts planned preparation runtime = .ok (answer,final))
    (hi : SysLog58 runtime) : SysLog58 final := by
  unfold pair_forest.create_checkpoint_account_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; sys_good)
    | sys_good

theorem sys58_pair_forest_process_pair_forest_checkpoint_with_runtime_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 (logged inst) program_id accounts instruction_data rent runtime = .ok (answer,final))
    (hi : SysLog58 runtime) : SysLog58 final := by
  unfold pair_forest.process_pair_forest_checkpoint_with_runtime_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; sys_good)
    | sys_good

/-- A successful run of the emitted checkpoint-update instruction under any runtime `inst` (initial runtime state `r`): the logged
run returns the same answer and final runtime state, and every record of its log is the output of one of the four System builders
create_account, transfer, allocate, assign. -/
theorem checkpoint_log_system58 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r out : R)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst program accounts data rent r = .ok (answer,out)) :
    ∃ log, pair_forest.process_pair_forest_checkpoint_with_runtime_v1 (logged inst) program accounts data rent
        (r,[]) = .ok (answer,(out,log)) ∧
      ∀ entry ∈ log, Sys4 (instruction entry) := by
  obtain ⟨log,hl⟩ := projected_return_log _ _ answer out
    (sim_pair_forest_process_pair_forest_checkpoint_with_runtime_v1 inst program accounts data rent r []) h
  exact ⟨log,hl,sys58_pair_forest_process_pair_forest_checkpoint_with_runtime_v1 inst program accounts data rent (r,[])
    answer (out,log) hl (by intro e he; cases he)⟩

/-- With the four adopted SdkInstructionBuilders rows, a `Sys4` instruction is addressed to the System program. -/
theorem sys4_program58 (create : AspisContracts.SdkInstructionBuilders.poolCreateAccount)
    (transfer : AspisContracts.SdkInstructionBuilders.poolTransfer)
    (allocate : AspisContracts.SdkInstructionBuilders.poolAllocate)
    (assign : AspisContracts.SdkInstructionBuilders.poolAssign)
    (ix : solana_instruction.Instruction) (hx : Sys4 ix) :
    ∃ system, solana_sdk_ids.system_program.id = .ok system ∧ ix.program_id = system := by
  cases hx with
  | create payer account lamports space owner h => exact create _ _ _ _ _ ix h
  | transfer payer account lamports h => exact transfer _ _ _ ix h
  | allocate account space h => exact allocate _ _ ix h
  | assign account owner h => exact assign _ _ ix h

#print axioms sys58_processor_create_or_allocate_pda_copy_v1
#print axioms sys58_pair_forest_create_checkpoint_account_if_needed_v1
#print axioms sys58_pair_forest_process_pair_forest_checkpoint_with_runtime_v1
#print axioms checkpoint_log_system58
#print axioms sys4_program58
end AspisRefine.Pool.VaultConfig
