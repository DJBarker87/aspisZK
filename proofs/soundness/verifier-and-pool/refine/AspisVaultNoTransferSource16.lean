import AspisVaultPoolHandlers12

/-! Source-only round-16 strengthening: these helpers issue only System
builders or InitializeAccount3, never a transfer. Results and errors are
retained; this is a computation theorem, not an amount-effect assumption. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons.Hybrid16
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool.Logged28
open AspisRefine.Pool.VaultConfig

def NoTransferIx16 (ix : solana_instruction.Instruction) : Prop :=
  SystemBuilt ix ∨ ix.data.slice.val.head? = some (18#u8)

def NoTransferLog16 {R : Type} (s : R × List (CallRecord R)) : Prop :=
  ∀ c ∈ s.2, NoTransferIx16 (instruction c)

theorem append_noTransfer16 {R A : Type} (initial final : R × List (CallRecord R))
    (call : Result (A × R)) (record : R → R → A → CallRecord R) (answer : A)
    (good : ∀ before after answer, NoTransferIx16 (instruction (record before after answer)))
    (hi : NoTransferLog16 initial)
    (h : appendCall initial.1 initial.2 call record = .ok (answer,final)) : NoTransferLog16 final := by
  unfold appendCall at h
  obtain ⟨⟨a,s⟩,hc,h⟩ := bind_ok_inv _ _ _ h
  have he := Result.ok_injective h
  cases he
  intro entry member
  rcases List.mem_append.mp member with left | right
  · exact hi entry left
  · obtain rfl := List.mem_singleton.mp right
    exact good _ _ _

theorem init_bytes_noTransfer16 (program : solana_pubkey.Pubkey)
    (metas : alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (capacity : Usize) (tag : U8) (first out : alloc.vec.Vec U8) (bytes : Slice U8)
    (hp : alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 capacity) tag = .ok first)
    (he : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 first bytes = .ok out)
    (ht : tag = 18#u8) :
    NoTransferIx16 {program_id := program, accounts := metas, data := out} := by
  obtain ⟨rest,hr⟩ := extend_head first out tag [] bytes (initial_push _ _ _ hp) he
  exact Or.inr (by change out.val.head? = some (18#u8); rw [hr,ht]; rfl)

macro "nt_init_good16" : tactic => `(tactic|
  (apply init_bytes_noTransfer16 <;> first | assumption |
    exact (by unfold processor.SPL_TOKEN_INITIALIZE_ACCOUNT3_DISCRIMINANT; rfl)))

theorem invoke_nt16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) 
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : (logged inst).invoke initial ix infos  = .ok (answer,final))
    (hi : NoTransferLog16 initial) (hx : NoTransferIx16 ix) : NoTransferLog16 final := by
  dsimp only [logged] at h
  refine append_noTransfer16 initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_nt16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed initial ix infos seeds = .ok (answer,final))
    (hi : NoTransferLog16 initial) (hx : NoTransferIx16 ix) : NoTransferLog16 final := by
  dsimp only [logged] at h
  refine append_noTransfer16 initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_copy_v1_nt16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (index : Usize)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (h : (logged inst).invoke_copy_v1 initial ix infos index = .ok (answer,final))
    (hi : NoTransferLog16 initial) (hx : NoTransferIx16 ix) : NoTransferLog16 final := by
  dsimp only [logged] at h
  refine append_noTransfer16 initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_copy_two_v1_nt16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (first second : Usize)
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : (logged inst).invoke_copy_two_v1 initial ix infos first second = .ok (answer,final))
    (hi : NoTransferLog16 initial) (hx : NoTransferIx16 ix) : NoTransferLog16 final := by
  dsimp only [logged] at h
  refine append_noTransfer16 initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_copy_v1_nt16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (index : Usize)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_v1 initial ix infos seeds index = .ok (answer,final))
    (hi : NoTransferLog16 initial) (hx : NoTransferIx16 ix) : NoTransferLog16 final := by
  dsimp only [logged] at h
  refine append_noTransfer16 initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_copy_owner_and_account_v1_nt16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (ownerIndex accountIndex : Usize)
    (answer : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_owner_and_account_v1 initial ix infos seeds ownerIndex accountIndex = .ok (answer,final))
    (hi : NoTransferLog16 initial) (hx : NoTransferIx16 ix) : NoTransferLog16 final := by
  dsimp only [logged] at h
  refine append_noTransfer16 initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_copy_two_v1_nt16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (first second : Usize)
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_two_v1 initial ix infos seeds first second = .ok (answer,final))
    (hi : NoTransferLog16 initial) (hx : NoTransferIx16 ix) : NoTransferLog16 final := by
  dsimp only [logged] at h
  refine append_noTransfer16 initial final _ _ answer ?_ hi h
  intros
  exact hx

open Lean Meta Elab Tactic in
elab "nt_system_good16" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOf ``NoTransferIx16 do throwError "not instruction safety"
  let ix := target.getAppArgs.back!
  for d in ← getLCtx do
    let t := (← instantiateMVars d.type).consumeMData
    unless t.isAppOf ``Eq do continue
    let lhs := t.getAppArgs[1]!
    let rhs := t.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let table := [(``solana_system_interface.instruction.create_account, ``SystemBuilt.create),
      (``solana_system_interface.instruction.transfer, ``SystemBuilt.transfer),
      (``solana_system_interface.instruction.allocate, ``SystemBuilt.allocate),
      (``solana_system_interface.instruction.assign, ``SystemBuilt.assign),
      (``solana_system_interface.instruction.create_account_with_seed, ``SystemBuilt.createSeed),
      (``solana_system_interface.instruction.allocate_with_seed, ``SystemBuilt.allocateSeed),
      (``solana_system_interface.instruction.assign_with_seed, ``SystemBuilt.assignSeed)]
    let some (_,ctor) := table.find? (fun x => lhs.isAppOf x.1) | continue
    unless ← isDefEq rhs.getAppArgs.back! ix do continue
    let built ← mkAppM ctor (lhs.getAppArgs ++ #[mkFVar d.fvarId])
    let some expanded ← unfoldDefinition? target | throwError "cannot unfold safety"
    let result := mkApp3 (mkConst ``Or.inl) expanded.getAppArgs[0]! expanded.getAppArgs[1]! built
    closeMainGoal `nt_system_good16 result
    return
  throwError "no System builder equation"

open Lean Meta Elab Tactic in
elab "nt_source_chain16" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOf ``NoTransferLog16 do throwError "not a log goal"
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
      (``processor.PoolCpiRuntimeV1.invoke, ``invoke_nt16),
      (``processor.PoolCpiRuntimeV1.invoke_signed, ``invoke_signed_nt16),
      (``processor.PoolCpiRuntimeV1.invoke_copy_v1, ``invoke_copy_v1_nt16),
      (``processor.PoolCpiRuntimeV1.invoke_copy_two_v1, ``invoke_copy_two_v1_nt16),
      (``processor.PoolCpiRuntimeV1.invoke_signed_copy_v1, ``invoke_signed_copy_v1_nt16),
      (``processor.PoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1, ``invoke_signed_copy_owner_and_account_v1_nt16),
      (``processor.PoolCpiRuntimeV1.invoke_signed_copy_two_v1, ``invoke_signed_copy_two_v1_nt16)]
    let primitive := table.find? (fun x => x.1 == f)
    let generic := Name.str `AspisRefine.Pool.VaultCons.Hybrid16
      ("nt_" ++ (f.toString.replace "AspisX2." "").replace "." "_")
    let thm := match primitive with
      | some (_,theoremName) => theoremName
      | none => if f == ``processor.create_or_allocate_pda_v1 then
          `AspisRefine.Pool.VaultCons.Hybrid16.nt_create_pda_placeholder else generic
    let thm := if thm == `AspisRefine.Pool.VaultCons.Hybrid16.nt_create_pda_placeholder then
      `AspisRefine.Pool.VaultCons.Hybrid16.nt_create_pda else thm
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

macro "nt_chain_nt1616" : tactic => `(tactic|
  (repeat' first | assumption | nt_source_chain16 | nt_system_good16))

theorem nt_create_pda {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_v1 (logged inst) runtime payer payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
    (hi : NoTransferLog16 runtime) : NoTransferLog16 final := by
  unfold processor.create_or_allocate_pda_v1 at h
  accepted_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    nt_chain_nt1616

#check @nt_create_pda
#print axioms nt_create_pda

macro "nt_handler_good16" : tactic => `(tactic|
  (repeat' first | assumption | nt_source_chain16 | nt_system_good16 | nt_init_good16))

theorem nt_processor_create_or_allocate_pda_copy_owner_and_account_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (answer : core.result.Result (solana_pubkey.Pubkey ×
    account_write.AccountCopyV1) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged inst) runtime payer payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
    (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; nt_handler_good16)
    | nt_handler_good16

#check @nt_processor_create_or_allocate_pda_copy_owner_and_account_v1
#print axioms nt_processor_create_or_allocate_pda_copy_owner_and_account_v1

theorem nt_processor_create_or_allocate_pda_copy_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (answer : core.result.Result account_write.AccountCopyV1
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_v1 (logged inst) runtime payer account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
    (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
  unfold processor.create_or_allocate_pda_copy_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; nt_handler_good16)
    | nt_handler_good16

#check @nt_processor_create_or_allocate_pda_copy_v1
#print axioms nt_processor_create_or_allocate_pda_copy_v1

theorem nt_processor_create_or_allocate_with_seed_copy_with_rent_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (account : solana_account_info.AccountInfo) (base : solana_account_info.AccountInfo) (seed : Str) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (base_signer_seeds : Slice (Slice Std.U8)) (rent : solana_rent.Rent) (answer : core.result.Result account_write.AccountCopyV1
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_with_seed_copy_with_rent_v1 (logged inst) runtime payer account base seed system_program_account exact_bytes owner base_signer_seeds rent = .ok (answer,final))
    (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
  unfold processor.create_or_allocate_with_seed_copy_with_rent_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; nt_handler_good16)
    | nt_handler_good16

#check @nt_processor_create_or_allocate_with_seed_copy_with_rent_v1
#print axioms nt_processor_create_or_allocate_with_seed_copy_with_rent_v1


theorem nt_processor_initialize_vault_account {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (program_id : solana_pubkey.Pubkey) (pool : solana_pubkey.Pubkey) (mint : solana_account_info.AccountInfo) (vault_account : solana_account_info.AccountInfo) (token_program : solana_account_info.AccountInfo) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (system_program_account : solana_account_info.AccountInfo) (preparation : processor.VaultPreparationV1) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.initialize_vault_account (logged inst) runtime program_id pool mint vault_account token_program payer payer_owner system_program_account preparation = .ok (answer,final))
    (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
  unfold processor.initialize_vault_account at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; nt_handler_good16)
    | nt_handler_good16

#check @nt_processor_initialize_vault_account
#print axioms nt_processor_initialize_vault_account

theorem nt_pair_forest_create_initialize_lane_if_needed_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (lane : Std.Usize) (payer_owner_after_creation : Option solana_pubkey.Pubkey) (runtime : R × List (CallRecord R)) (answer : core.result.Result ((Option solana_pubkey.Pubkey) × (Option
    account_write.AccountCopyV1)) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan lane payer_owner_after_creation runtime = .ok (answer,final))
    (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
  unfold pair_forest.create_initialize_lane_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; nt_handler_good16)
    | nt_handler_good16

#check @nt_pair_forest_create_initialize_lane_if_needed_v1
#print axioms nt_pair_forest_create_initialize_lane_if_needed_v1

theorem nt_pair_forest_create_initialize_accounts_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (runtime : R × List (CallRecord R)) (answer : core.result.Result pair_forest.InitializeCreatedV1
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_initialize_accounts_v1 (logged inst) program_id accounts plan runtime = .ok (answer,final))
    (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
  unfold pair_forest.create_initialize_accounts_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; nt_handler_good16)
    | nt_handler_good16

#check @nt_pair_forest_create_initialize_accounts_v1
#print axioms nt_pair_forest_create_initialize_accounts_v1

theorem nt_pair_forest_create_checkpoint_account_if_needed_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (planned : pair_forest.PlannedPairForestCheckpointAccountsV1) (preparation : processor.FreshPdaPreparationV1) (runtime : R × List (CallRecord R)) (answer : core.result.Result (Option account_write.AccountCopyV1)
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_checkpoint_account_if_needed_v1 (logged inst) program_id accounts planned preparation runtime = .ok (answer,final))
    (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
  unfold pair_forest.create_checkpoint_account_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; nt_handler_good16)
    | nt_handler_good16

#check @nt_pair_forest_create_checkpoint_account_if_needed_v1
#print axioms nt_pair_forest_create_checkpoint_account_if_needed_v1

theorem nt_processor_initialize_native_vault_account {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (program_id : solana_pubkey.Pubkey) (pool : solana_pubkey.Pubkey) (vault_account : solana_account_info.AccountInfo) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (system_program_account : solana_account_info.AccountInfo) (preparation : processor.VaultPreparationV1) (rent : solana_rent.Rent) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.initialize_native_vault_account (logged inst) runtime program_id pool vault_account payer payer_owner system_program_account preparation rent = .ok (answer,final))
    (hi : NoTransferLog16 runtime) : NoTransferLog16 final := by
  unfold processor.initialize_native_vault_account at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; nt_handler_good16)
    | nt_handler_good16

theorem nt_pair_forest_create_native_initialize_lane_if_needed_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (lane : Std.Usize) (payer_owner_after_creation : Option solana_pubkey.Pubkey) (runtime : R × List (CallRecord R)) (answer : core.result.Result ((Option solana_pubkey.Pubkey) × (Option account_write.AccountCopyV1)) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_native_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan lane payer_owner_after_creation runtime = .ok (answer,final))
    (hi : NoTransferLog16 runtime) : NoTransferLog16 final := by
  unfold pair_forest.create_native_initialize_lane_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; nt_handler_good16)
    | nt_handler_good16

theorem nt_pair_forest_create_native_initialize_accounts_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result pair_forest.InitializeCreatedV1 solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_native_initialize_accounts_v1 (logged inst) program_id accounts plan rent runtime = .ok (answer,final))
    (hi : NoTransferLog16 runtime) : NoTransferLog16 final := by
  unfold pair_forest.create_native_initialize_accounts_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; nt_handler_good16)
    | nt_handler_good16

theorem nt_processor_create_or_allocate_pda_copy_two_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo)
    (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo)
    (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8))
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_two_v1 (logged inst) runtime payer account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
    (hi : NoTransferLog16 runtime) : NoTransferLog16 final := by
  unfold processor.create_or_allocate_pda_copy_two_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; nt_handler_good16)
    | nt_handler_good16

theorem nt_pair_forest_prepare_fresh_deposit_page_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (payer : solana_account_info.AccountInfo)
    (page : solana_account_info.AccountInfo) (system_program : solana_account_info.AccountInfo)
    (lane_key : solana_pubkey.Pubkey) (page_number : Std.U64) (bump : Std.U8)
    (preparation : processor.FreshPdaPreparationV1) (is_native : Bool) (rent : solana_rent.Rent)
    (runtime : R × List (CallRecord R))
    (answer : core.result.Result ((Option Std.Usize) × (Option Std.U64)) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_fresh_deposit_page_v1 (logged inst) program_id payer page system_program lane_key page_number bump preparation is_native rent runtime = .ok (answer,final))
    (hi : NoTransferLog16 runtime) : NoTransferLog16 final := by
  unfold pair_forest.prepare_fresh_deposit_page_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; nt_handler_good16)
    | nt_handler_good16

theorem nt_pair_forest_prepare_deposit_writable_page_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (lane_account : solana_account_info.AccountInfo) (current_page : solana_account_info.AccountInfo) (mode : pair_forest.PairForestDepositPageModeV1) (is_native : Bool) (token_start : Std.Usize) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result (Std.Usize × (Option Std.Usize) × (Option Std.U64))
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_deposit_writable_page_v1 (logged inst) program_id accounts lane_account current_page mode is_native token_start rent runtime = .ok (answer,final))
    (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
  unfold pair_forest.prepare_deposit_writable_page_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; nt_handler_good16)
    | nt_handler_good16

#check @nt_pair_forest_prepare_deposit_writable_page_v1
#print axioms nt_pair_forest_prepare_deposit_writable_page_v1
theorem nt_processor_create_pair_forest_nullifier_marker_if_needed_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (program_id : solana_pubkey.Pubkey) (master_account : solana_account_info.AccountInfo) (master_signer_seeds : Slice (Slice Std.U8)) (marker_account : solana_account_info.AccountInfo) (payer : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (planned : nullifier.PlannedPairForestNullifierMarkerV1) (rent : solana_rent.Rent) (answer : core.result.Result (nullifier.PlannedPairForestNullifierMarkerV1 ×
    (Option Std.Usize)) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged inst) runtime program_id master_account master_signer_seeds marker_account payer system_program_account planned rent = .ok (answer,final))
    (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
  unfold processor.create_pair_forest_nullifier_marker_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; nt_handler_good16)
    | nt_handler_good16

#check @nt_processor_create_pair_forest_nullifier_marker_if_needed_v1
#print axioms nt_processor_create_pair_forest_nullifier_marker_if_needed_v1

theorem nt_pair_forest_prepare_terminal_marker_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result (pair_forest.PairForestSpendLayoutV1 ×
    nullifier.PlannedPairForestNullifierMarkerV1 × (Option
    pair_forest.TerminalWithdrawalPlanV1) × (Option
    pair_forest.TerminalWithdrawalPlanV1) × (Option Std.Usize))
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_terminal_marker_v1 (logged inst) program_id accounts inputs rent runtime = .ok (answer,final))
    (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; nt_handler_good16)
    | nt_handler_good16

#check @nt_pair_forest_prepare_terminal_marker_v1
#print axioms nt_pair_forest_prepare_terminal_marker_v1

#print axioms append_noTransfer16
#print axioms init_bytes_noTransfer16
#print axioms invoke_nt16
#print axioms invoke_signed_nt16
#print axioms invoke_copy_v1_nt16
#print axioms invoke_copy_two_v1_nt16
#print axioms invoke_signed_copy_v1_nt16
#print axioms invoke_signed_copy_owner_and_account_v1_nt16
#print axioms invoke_signed_copy_two_v1_nt16
end AspisRefine.Pool.VaultCons.Hybrid16
end
