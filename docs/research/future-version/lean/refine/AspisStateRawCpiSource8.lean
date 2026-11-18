import AspisStateRawTargets7
import AspisVaultPoolEffects12

namespace AspisRefine.State.RawCpi8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28
open AspisRefine.Pool.VaultConfig

def SafeIx8 (key : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction) : Prop :=
  SystemBuilt ix ∨ ¬ instructionWritable ix key

def GoodLog8 {R : Type} (key : solana_pubkey.Pubkey) (state : R × List (CallRecord R)) : Prop :=
  ∀ c ∈ state.2, SafeIx8 key (instruction c)

theorem append_good8 {R A : Type} (key : solana_pubkey.Pubkey)
    (initial final : R × List (CallRecord R)) (call : Result (A × R))
    (record : R → R → A → CallRecord R) (answer : A)
    (good : ∀ before after answer, SafeIx8 key (instruction (record before after answer)))
    (hi : GoodLog8 key initial)
    (h : appendCall initial.1 initial.2 call record = .ok (answer,final)) : GoodLog8 key final := by
  unfold appendCall at h
  obtain ⟨⟨a,s⟩,hc,h⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective h
  intro c member
  rcases List.mem_append.mp member with old | new
  · exact hi c old
  · cases List.mem_singleton.mp new
    exact good _ _ _

theorem invoke_good8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : (logged inst).invoke initial ix infos  = .ok (answer,final))
    (hi : GoodLog8 key initial) (hx : SafeIx8 key ix) : GoodLog8 key final := by
  dsimp only [logged] at h
  refine append_good8 key initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_good8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed initial ix infos seeds = .ok (answer,final))
    (hi : GoodLog8 key initial) (hx : SafeIx8 key ix) : GoodLog8 key final := by
  dsimp only [logged] at h
  refine append_good8 key initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_copy_v1_good8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (index : Usize)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (h : (logged inst).invoke_copy_v1 initial ix infos index = .ok (answer,final))
    (hi : GoodLog8 key initial) (hx : SafeIx8 key ix) : GoodLog8 key final := by
  dsimp only [logged] at h
  refine append_good8 key initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_copy_two_v1_good8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (first second : Usize)
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : (logged inst).invoke_copy_two_v1 initial ix infos first second = .ok (answer,final))
    (hi : GoodLog8 key initial) (hx : SafeIx8 key ix) : GoodLog8 key final := by
  dsimp only [logged] at h
  refine append_good8 key initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_copy_v1_good8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (index : Usize)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_v1 initial ix infos seeds index = .ok (answer,final))
    (hi : GoodLog8 key initial) (hx : SafeIx8 key ix) : GoodLog8 key final := by
  dsimp only [logged] at h
  refine append_good8 key initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_copy_owner_and_account_v1_good8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (ownerIndex accountIndex : Usize)
    (answer : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_owner_and_account_v1 initial ix infos seeds ownerIndex accountIndex = .ok (answer,final))
    (hi : GoodLog8 key initial) (hx : SafeIx8 key ix) : GoodLog8 key final := by
  dsimp only [logged] at h
  refine append_good8 key initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_copy_two_v1_good8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (first second : Usize)
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_two_v1 initial ix infos seeds first second = .ok (answer,final))
    (hi : GoodLog8 key initial) (hx : SafeIx8 key ix) : GoodLog8 key final := by
  dsimp only [logged] at h
  refine append_good8 key initial final _ _ answer ?_ hi h
  intros
  exact hx

open Lean Meta Elab Tactic in
elab "system_good8" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOf ``SafeIx8 do throwError "not instruction safety"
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
    closeMainGoal `system_good8 result
    return
  throwError "no System builder equation"

open Lean Meta Elab Tactic in
elab "source_chain8" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOf ``GoodLog8 do throwError "not a log goal"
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
      (``processor.PoolCpiRuntimeV1.invoke, ``invoke_good8),
      (``processor.PoolCpiRuntimeV1.invoke_signed, ``invoke_signed_good8),
      (``processor.PoolCpiRuntimeV1.invoke_copy_v1, ``invoke_copy_v1_good8),
      (``processor.PoolCpiRuntimeV1.invoke_copy_two_v1, ``invoke_copy_two_v1_good8),
      (``processor.PoolCpiRuntimeV1.invoke_signed_copy_v1, ``invoke_signed_copy_v1_good8),
      (``processor.PoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1, ``invoke_signed_copy_owner_and_account_v1_good8),
      (``processor.PoolCpiRuntimeV1.invoke_signed_copy_two_v1, ``invoke_signed_copy_two_v1_good8)]
    let primitive := table.find? (fun x => x.1 == f)
    let generic := Name.str `AspisRefine.State.RawCpi8
      ("safe_" ++ (f.toString.replace "AspisX2." "").replace "." "_")
    let thm := match primitive with
      | some (_,theoremName) => theoremName
      | none => if f == ``processor.create_or_allocate_pda_v1 then
          `AspisRefine.State.RawCpi8.safe_create_pda8_placeholder else generic
    let thm := if thm == `AspisRefine.State.RawCpi8.safe_create_pda8_placeholder then
      `AspisRefine.State.RawCpi8.safe_create_pda8 else thm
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
      let proof ← mkAppM thm (#[target.getAppArgs[1]!] ++ proofArgs)
      let gs ← goal.apply proof
      replaceMainGoal gs
      return
    catch _ => saved.restore
  throwError "no source call returning this runtime"

macro "chain_good8" : tactic => `(tactic|
  (repeat' first | assumption | source_chain8 | system_good8))

theorem safe_create_pda8 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_v1 (logged inst) runtime payer payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
    (hi : GoodLog8 key runtime) : GoodLog8 key final := by
  unfold processor.create_or_allocate_pda_v1 at h
  accepted_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    chain_good8

#check @safe_create_pda8
#print axioms safe_create_pda8
end AspisRefine.State.RawCpi8
