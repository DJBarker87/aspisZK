# Round 16 — complete numbered source statements and final audits

These are conditional source/runtime accounting theorems. Status: target not yet established.

## AspisVaultNoTransferSource16.lean

```lean
   1 import AspisVaultPoolHandlers12
   2 
   3 /-! Source-only round-16 strengthening: these helpers issue only System
   4 builders or InitializeAccount3, never a transfer. Results and errors are
   5 retained; this is a computation theorem, not an amount-effect assumption. -/
   6 noncomputable section
   7 namespace AspisRefine.Pool.VaultCons.Hybrid16
   8 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool.Logged28
   9 open AspisRefine.Pool.VaultConfig
  10 
  11 def NoTransferIx16 (ix : solana_instruction.Instruction) : Prop :=
  12   SystemBuilt ix ∨ ix.data.slice.val.head? = some (18#u8)
  13 
  14 def NoTransferLog16 {R : Type} (s : R × List (CallRecord R)) : Prop :=
  15   ∀ c ∈ s.2, NoTransferIx16 (instruction c)
  16 
  17 theorem append_noTransfer16 {R A : Type} (initial final : R × List (CallRecord R))
  18     (call : Result (A × R)) (record : R → R → A → CallRecord R) (answer : A)
  19     (good : ∀ before after answer, NoTransferIx16 (instruction (record before after answer)))
  20     (hi : NoTransferLog16 initial)
  21     (h : appendCall initial.1 initial.2 call record = .ok (answer,final)) : NoTransferLog16 final := by
  22   unfold appendCall at h
  23   obtain ⟨⟨a,s⟩,hc,h⟩ := bind_ok_inv _ _ _ h
  24   have he := Result.ok_injective h
  25   cases he
  26   intro entry member
  27   rcases List.mem_append.mp member with left | right
  28   · exact hi entry left
  29   · obtain rfl := List.mem_singleton.mp right
  30     exact good _ _ _
  31 
  32 theorem init_bytes_noTransfer16 (program : solana_pubkey.Pubkey)
  33     (metas : alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
  34     (capacity : Usize) (tag : U8) (first out : alloc.vec.Vec U8) (bytes : Slice U8)
  35     (hp : alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 capacity) tag = .ok first)
  36     (he : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 first bytes = .ok out)
  37     (ht : tag = 18#u8) :
  38     NoTransferIx16 {program_id := program, accounts := metas, data := out} := by
  39   obtain ⟨rest,hr⟩ := extend_head first out tag [] bytes (initial_push _ _ _ hp) he
  40   exact Or.inr (by change out.val.head? = some (18#u8); rw [hr,ht]; rfl)
  41 
  42 macro "nt_init_good16" : tactic => `(tactic|
  43   (apply init_bytes_noTransfer16 <;> first | assumption |
  44     exact (by unfold processor.SPL_TOKEN_INITIALIZE_ACCOUNT3_DISCRIMINANT; rfl)))
  45 
  46 theorem invoke_nt16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  47     (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
  48     (infos : Slice solana_account_info.AccountInfo) 
  49     (answer : core.result.Result Unit solana_program_error.ProgramError)
  50     (h : (logged inst).invoke initial ix infos  = .ok (answer,final))
  51     (hi : NoTransferLog16 initial) (hx : NoTransferIx16 ix) : NoTransferLog16 final := by
  52   dsimp only [logged] at h
  53   refine append_noTransfer16 initial final _ _ answer ?_ hi h
  54   intros
  55   exact hx
  56 
  57 theorem invoke_signed_nt16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  58     (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
  59     (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
  60     (answer : core.result.Result Unit solana_program_error.ProgramError)
  61     (h : (logged inst).invoke_signed initial ix infos seeds = .ok (answer,final))
  62     (hi : NoTransferLog16 initial) (hx : NoTransferIx16 ix) : NoTransferLog16 final := by
  63   dsimp only [logged] at h
  64   refine append_noTransfer16 initial final _ _ answer ?_ hi h
  65   intros
  66   exact hx
  67 
  68 theorem invoke_copy_v1_nt16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  69     (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
  70     (infos : Slice solana_account_info.AccountInfo) (index : Usize)
  71     (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
  72     (h : (logged inst).invoke_copy_v1 initial ix infos index = .ok (answer,final))
  73     (hi : NoTransferLog16 initial) (hx : NoTransferIx16 ix) : NoTransferLog16 final := by
  74   dsimp only [logged] at h
  75   refine append_noTransfer16 initial final _ _ answer ?_ hi h
  76   intros
  77   exact hx
  78 
  79 theorem invoke_copy_two_v1_nt16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  80     (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
  81     (infos : Slice solana_account_info.AccountInfo) (first second : Usize)
  82     (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
  83     (h : (logged inst).invoke_copy_two_v1 initial ix infos first second = .ok (answer,final))
  84     (hi : NoTransferLog16 initial) (hx : NoTransferIx16 ix) : NoTransferLog16 final := by
  85   dsimp only [logged] at h
  86   refine append_noTransfer16 initial final _ _ answer ?_ hi h
  87   intros
  88   exact hx
  89 
  90 theorem invoke_signed_copy_v1_nt16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  91     (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
  92     (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (index : Usize)
  93     (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
  94     (h : (logged inst).invoke_signed_copy_v1 initial ix infos seeds index = .ok (answer,final))
  95     (hi : NoTransferLog16 initial) (hx : NoTransferIx16 ix) : NoTransferLog16 final := by
  96   dsimp only [logged] at h
  97   refine append_noTransfer16 initial final _ _ answer ?_ hi h
  98   intros
  99   exact hx
 100 
 101 theorem invoke_signed_copy_owner_and_account_v1_nt16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 102     (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
 103     (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (ownerIndex accountIndex : Usize)
 104     (answer : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError)
 105     (h : (logged inst).invoke_signed_copy_owner_and_account_v1 initial ix infos seeds ownerIndex accountIndex = .ok (answer,final))
 106     (hi : NoTransferLog16 initial) (hx : NoTransferIx16 ix) : NoTransferLog16 final := by
 107   dsimp only [logged] at h
 108   refine append_noTransfer16 initial final _ _ answer ?_ hi h
 109   intros
 110   exact hx
 111 
 112 theorem invoke_signed_copy_two_v1_nt16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 113     (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
 114     (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (first second : Usize)
 115     (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
 116     (h : (logged inst).invoke_signed_copy_two_v1 initial ix infos seeds first second = .ok (answer,final))
 117     (hi : NoTransferLog16 initial) (hx : NoTransferIx16 ix) : NoTransferLog16 final := by
 118   dsimp only [logged] at h
 119   refine append_noTransfer16 initial final _ _ answer ?_ hi h
 120   intros
 121   exact hx
 122 
 123 open Lean Meta Elab Tactic in
 124 elab "nt_system_good16" : tactic => withMainContext do
 125   let target := (← instantiateMVars (← getMainTarget)).consumeMData
 126   unless target.isAppOf ``NoTransferIx16 do throwError "not instruction safety"
 127   let ix := target.getAppArgs.back!
 128   for d in ← getLCtx do
 129     let t := (← instantiateMVars d.type).consumeMData
 130     unless t.isAppOf ``Eq do continue
 131     let lhs := t.getAppArgs[1]!
 132     let rhs := t.getAppArgs[2]!
 133     unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
 134     let table := [(``solana_system_interface.instruction.create_account, ``SystemBuilt.create),
 135       (``solana_system_interface.instruction.transfer, ``SystemBuilt.transfer),
 136       (``solana_system_interface.instruction.allocate, ``SystemBuilt.allocate),
 137       (``solana_system_interface.instruction.assign, ``SystemBuilt.assign),
 138       (``solana_system_interface.instruction.create_account_with_seed, ``SystemBuilt.createSeed),
 139       (``solana_system_interface.instruction.allocate_with_seed, ``SystemBuilt.allocateSeed),
 140       (``solana_system_interface.instruction.assign_with_seed, ``SystemBuilt.assignSeed)]
 141     let some (_,ctor) := table.find? (fun x => lhs.isAppOf x.1) | continue
 142     unless ← isDefEq rhs.getAppArgs.back! ix do continue
 143     let built ← mkAppM ctor (lhs.getAppArgs ++ #[mkFVar d.fvarId])
 144     let some expanded ← unfoldDefinition? target | throwError "cannot unfold safety"
 145     let result := mkApp3 (mkConst ``Or.inl) expanded.getAppArgs[0]! expanded.getAppArgs[1]! built
 146     closeMainGoal `nt_system_good16 result
 147     return
 148   throwError "no System builder equation"
 149 
 150 open Lean Meta Elab Tactic in
 151 elab "nt_source_chain16" : tactic => withMainContext do
 152   let goal ← getMainGoal
 153   let target := (← instantiateMVars (← goal.getType)).consumeMData
 154   unless target.isAppOf ``NoTransferLog16 do throwError "not a log goal"
 155   let state := target.getAppArgs.back!
 156   for d in (← getLCtx).decls.toList.reverse do
 157     let some d := d | continue
 158     let t := (← instantiateMVars d.type).consumeMData
 159     unless t.isAppOf ``Eq do continue
 160     let lhs := t.getAppArgs[1]!
 161     let rhs := t.getAppArgs[2]!
 162     unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
 163     let ret := rhs.getAppArgs.back!
 164     let mut args := lhs.getAppArgs
 165     let mut fn := lhs.getAppFn
 166     if let .proj _ index inst := fn then
 167       let names := #[``processor.PoolCpiRuntimeV1.invoke,
 168         ``processor.PoolCpiRuntimeV1.invoke_signed,
 169         ``processor.PoolCpiRuntimeV1.invoke_copy_v1,
 170         ``processor.PoolCpiRuntimeV1.invoke_copy_two_v1,
 171         ``processor.PoolCpiRuntimeV1.invoke_signed_copy_v1,
 172         ``processor.PoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1,
 173         ``processor.PoolCpiRuntimeV1.invoke_signed_copy_two_v1]
 174       if index >= names.size then continue
 175       fn := mkConst names[index]!
 176       let rt := (← inferType inst).getAppArgs.back!
 177       args := #[rt,inst] ++ args
 178     let some f := fn.constName? | continue
 179     let table : List (Name × Name) := [
 180       (``processor.PoolCpiRuntimeV1.invoke, ``invoke_nt16),
 181       (``processor.PoolCpiRuntimeV1.invoke_signed, ``invoke_signed_nt16),
 182       (``processor.PoolCpiRuntimeV1.invoke_copy_v1, ``invoke_copy_v1_nt16),
 183       (``processor.PoolCpiRuntimeV1.invoke_copy_two_v1, ``invoke_copy_two_v1_nt16),
 184       (``processor.PoolCpiRuntimeV1.invoke_signed_copy_v1, ``invoke_signed_copy_v1_nt16),
 185       (``processor.PoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1, ``invoke_signed_copy_owner_and_account_v1_nt16),
 186       (``processor.PoolCpiRuntimeV1.invoke_signed_copy_two_v1, ``invoke_signed_copy_two_v1_nt16)]
 187     let primitive := table.find? (fun x => x.1 == f)
 188     let generic := Name.str `AspisRefine.Pool.VaultCons.Hybrid16
 189       ("nt_" ++ (f.toString.replace "AspisX2." "").replace "." "_")
 190     let thm := match primitive with
 191       | some (_,theoremName) => theoremName
 192       | none => if f == ``processor.create_or_allocate_pda_v1 then
 193           `AspisRefine.Pool.VaultCons.Hybrid16.nt_create_pda_placeholder else generic
 194     let thm := if thm == `AspisRefine.Pool.VaultCons.Hybrid16.nt_create_pda_placeholder then
 195       `AspisRefine.Pool.VaultCons.Hybrid16.nt_create_pda else thm
 196     unless (← getEnv).contains thm do continue
 197     let saved ← saveState
 198     try
 199       let out ← mkAppM ``Prod.snd #[ret]
 200       unless ← isDefEq out state do saved.restore; continue
 201       let inst := args[1]!
 202       unless inst.isAppOf ``logged do
 203         saved.restore
 204         continue
 205       let original := inst.getAppArgs.back!
 206       let answer ← mkAppM ``Prod.fst #[ret]
 207       let proofArgs := match primitive with
 208         | some _ => #[original,args[2]!,out] ++ args.extract 3 args.size ++ #[answer,mkFVar d.fvarId]
 209         | none => #[original] ++ args.extract 2 args.size ++ #[answer,out,mkFVar d.fvarId]
 210       let proof ← mkAppM thm proofArgs
 211       let gs ← goal.apply proof
 212       replaceMainGoal gs
 213       return
 214     catch _ => saved.restore
 215   throwError "no source call returning this runtime"
 216 
 217 macro "nt_chain_nt1616" : tactic => `(tactic|
 218   (repeat' first | assumption | nt_source_chain16 | nt_system_good16))
 219 
 220 theorem nt_create_pda {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 221     (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (answer : core.result.Result Unit solana_program_error.ProgramError)
 222     (final : R × List (CallRecord R))
 223     (h : processor.create_or_allocate_pda_v1 (logged inst) runtime payer payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
 224     (hi : NoTransferLog16 runtime) : NoTransferLog16 final := by
 225   unfold processor.create_or_allocate_pda_v1 at h
 226   accepted_steps h
 227   all_goals
 228     have he := Result.ok_injective h
 229     cases he
 230     nt_chain_nt1616
 231 
 232 #check @nt_create_pda
 233 #print axioms nt_create_pda
 234 
 235 macro "nt_handler_good16" : tactic => `(tactic|
 236   (repeat' first | assumption | nt_source_chain16 | nt_system_good16 | nt_init_good16))
 237 
 238 theorem nt_processor_create_or_allocate_pda_copy_owner_and_account_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 239     (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (answer : core.result.Result (solana_pubkey.Pubkey ×
 240     account_write.AccountCopyV1) solana_program_error.ProgramError)
 241     (final : R × List (CallRecord R))
 242     (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged inst) runtime payer payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
 243     (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
 244   unfold processor.create_or_allocate_pda_copy_owner_and_account_v1 at h
 245   accepted_steps h
 246   all_goals
 247     first
 248     | (have he := Result.ok_injective h; cases he; nt_handler_good16)
 249     | nt_handler_good16
 250 
 251 #check @nt_processor_create_or_allocate_pda_copy_owner_and_account_v1
 252 #print axioms nt_processor_create_or_allocate_pda_copy_owner_and_account_v1
 253 
 254 theorem nt_processor_create_or_allocate_pda_copy_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 255     (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (answer : core.result.Result account_write.AccountCopyV1
 256     solana_program_error.ProgramError)
 257     (final : R × List (CallRecord R))
 258     (h : processor.create_or_allocate_pda_copy_v1 (logged inst) runtime payer account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
 259     (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
 260   unfold processor.create_or_allocate_pda_copy_v1 at h
 261   accepted_steps h
 262   all_goals
 263     first
 264     | (have he := Result.ok_injective h; cases he; nt_handler_good16)
 265     | nt_handler_good16
 266 
 267 #check @nt_processor_create_or_allocate_pda_copy_v1
 268 #print axioms nt_processor_create_or_allocate_pda_copy_v1
 269 
 270 theorem nt_processor_create_or_allocate_with_seed_copy_with_rent_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 271     (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (account : solana_account_info.AccountInfo) (base : solana_account_info.AccountInfo) (seed : Str) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (base_signer_seeds : Slice (Slice Std.U8)) (rent : solana_rent.Rent) (answer : core.result.Result account_write.AccountCopyV1
 272     solana_program_error.ProgramError)
 273     (final : R × List (CallRecord R))
 274     (h : processor.create_or_allocate_with_seed_copy_with_rent_v1 (logged inst) runtime payer account base seed system_program_account exact_bytes owner base_signer_seeds rent = .ok (answer,final))
 275     (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
 276   unfold processor.create_or_allocate_with_seed_copy_with_rent_v1 at h
 277   accepted_steps h
 278   all_goals
 279     first
 280     | (have he := Result.ok_injective h; cases he; nt_handler_good16)
 281     | nt_handler_good16
 282 
 283 #check @nt_processor_create_or_allocate_with_seed_copy_with_rent_v1
 284 #print axioms nt_processor_create_or_allocate_with_seed_copy_with_rent_v1
 285 
 286 
 287 theorem nt_processor_initialize_vault_account {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 288     (runtime : R × List (CallRecord R)) (program_id : solana_pubkey.Pubkey) (pool : solana_pubkey.Pubkey) (mint : solana_account_info.AccountInfo) (vault_account : solana_account_info.AccountInfo) (token_program : solana_account_info.AccountInfo) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (system_program_account : solana_account_info.AccountInfo) (preparation : processor.VaultPreparationV1) (answer : core.result.Result Unit solana_program_error.ProgramError)
 289     (final : R × List (CallRecord R))
 290     (h : processor.initialize_vault_account (logged inst) runtime program_id pool mint vault_account token_program payer payer_owner system_program_account preparation = .ok (answer,final))
 291     (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
 292   unfold processor.initialize_vault_account at h
 293   accepted_steps h
 294   all_goals
 295     first
 296     | (have he := Result.ok_injective h; cases he; nt_handler_good16)
 297     | nt_handler_good16
 298 
 299 #check @nt_processor_initialize_vault_account
 300 #print axioms nt_processor_initialize_vault_account
 301 
 302 theorem nt_pair_forest_create_initialize_lane_if_needed_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 303     (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (lane : Std.Usize) (payer_owner_after_creation : Option solana_pubkey.Pubkey) (runtime : R × List (CallRecord R)) (answer : core.result.Result ((Option solana_pubkey.Pubkey) × (Option
 304     account_write.AccountCopyV1)) solana_program_error.ProgramError)
 305     (final : R × List (CallRecord R))
 306     (h : pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan lane payer_owner_after_creation runtime = .ok (answer,final))
 307     (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
 308   unfold pair_forest.create_initialize_lane_if_needed_v1 at h
 309   accepted_steps h
 310   all_goals
 311     first
 312     | (have he := Result.ok_injective h; cases he; nt_handler_good16)
 313     | nt_handler_good16
 314 
 315 #check @nt_pair_forest_create_initialize_lane_if_needed_v1
 316 #print axioms nt_pair_forest_create_initialize_lane_if_needed_v1
 317 
 318 theorem nt_pair_forest_create_initialize_accounts_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 319     (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (runtime : R × List (CallRecord R)) (answer : core.result.Result pair_forest.InitializeCreatedV1
 320     solana_program_error.ProgramError)
 321     (final : R × List (CallRecord R))
 322     (h : pair_forest.create_initialize_accounts_v1 (logged inst) program_id accounts plan runtime = .ok (answer,final))
 323     (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
 324   unfold pair_forest.create_initialize_accounts_v1 at h
 325   accepted_steps h
 326   all_goals
 327     first
 328     | (have he := Result.ok_injective h; cases he; nt_handler_good16)
 329     | nt_handler_good16
 330 
 331 #check @nt_pair_forest_create_initialize_accounts_v1
 332 #print axioms nt_pair_forest_create_initialize_accounts_v1
 333 
 334 theorem nt_pair_forest_create_checkpoint_account_if_needed_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 335     (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (planned : pair_forest.PlannedPairForestCheckpointAccountsV1) (preparation : processor.FreshPdaPreparationV1) (runtime : R × List (CallRecord R)) (answer : core.result.Result (Option account_write.AccountCopyV1)
 336     solana_program_error.ProgramError)
 337     (final : R × List (CallRecord R))
 338     (h : pair_forest.create_checkpoint_account_if_needed_v1 (logged inst) program_id accounts planned preparation runtime = .ok (answer,final))
 339     (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
 340   unfold pair_forest.create_checkpoint_account_if_needed_v1 at h
 341   accepted_steps h
 342   all_goals
 343     first
 344     | (have he := Result.ok_injective h; cases he; nt_handler_good16)
 345     | nt_handler_good16
 346 
 347 #check @nt_pair_forest_create_checkpoint_account_if_needed_v1
 348 #print axioms nt_pair_forest_create_checkpoint_account_if_needed_v1
 349 
 350 theorem nt_pair_forest_prepare_deposit_writable_page_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 351     (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (lane_account : solana_account_info.AccountInfo) (current_page : solana_account_info.AccountInfo) (mode : pair_forest.PairForestDepositPageModeV1) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result (Std.Usize × (Option Std.Usize))
 352     solana_program_error.ProgramError)
 353     (final : R × List (CallRecord R))
 354     (h : pair_forest.prepare_deposit_writable_page_v1 (logged inst) program_id accounts lane_account current_page mode rent runtime = .ok (answer,final))
 355     (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
 356   unfold pair_forest.prepare_deposit_writable_page_v1 at h
 357   accepted_steps h
 358   all_goals
 359     first
 360     | (have he := Result.ok_injective h; cases he; nt_handler_good16)
 361     | nt_handler_good16
 362 
 363 #check @nt_pair_forest_prepare_deposit_writable_page_v1
 364 #print axioms nt_pair_forest_prepare_deposit_writable_page_v1
 365 theorem nt_processor_create_pair_forest_nullifier_marker_if_needed_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 366     (runtime : R × List (CallRecord R)) (program_id : solana_pubkey.Pubkey) (master_account : solana_account_info.AccountInfo) (master_signer_seeds : Slice (Slice Std.U8)) (marker_account : solana_account_info.AccountInfo) (payer : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (planned : nullifier.PlannedPairForestNullifierMarkerV1) (rent : solana_rent.Rent) (answer : core.result.Result (nullifier.PlannedPairForestNullifierMarkerV1 ×
 367     (Option Std.Usize)) solana_program_error.ProgramError)
 368     (final : R × List (CallRecord R))
 369     (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged inst) runtime program_id master_account master_signer_seeds marker_account payer system_program_account planned rent = .ok (answer,final))
 370     (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
 371   unfold processor.create_pair_forest_nullifier_marker_if_needed_v1 at h
 372   accepted_steps h
 373   all_goals
 374     first
 375     | (have he := Result.ok_injective h; cases he; nt_handler_good16)
 376     | nt_handler_good16
 377 
 378 #check @nt_processor_create_pair_forest_nullifier_marker_if_needed_v1
 379 #print axioms nt_processor_create_pair_forest_nullifier_marker_if_needed_v1
 380 
 381 theorem nt_pair_forest_prepare_terminal_marker_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 382     (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result (pair_forest.PairForestSpendLayoutV1 ×
 383     nullifier.PlannedPairForestNullifierMarkerV1 × (Option
 384     vault.LegacyWithdrawalTransferPlanV1) × (Option Std.Usize))
 385     solana_program_error.ProgramError)
 386     (final : R × List (CallRecord R))
 387     (h : pair_forest.prepare_terminal_marker_v1 (logged inst) program_id accounts inputs rent runtime = .ok (answer,final))
 388     (hi : NoTransferLog16 runtime)  : NoTransferLog16 final := by
 389   unfold pair_forest.prepare_terminal_marker_v1 at h
 390   accepted_steps h
 391   all_goals
 392     first
 393     | (have he := Result.ok_injective h; cases he; nt_handler_good16)
 394     | nt_handler_good16
 395 
 396 #check @nt_pair_forest_prepare_terminal_marker_v1
 397 #print axioms nt_pair_forest_prepare_terminal_marker_v1
 398 
 399 #print axioms append_noTransfer16
 400 #print axioms init_bytes_noTransfer16
 401 #print axioms invoke_nt16
 402 #print axioms invoke_signed_nt16
 403 #print axioms invoke_copy_v1_nt16
 404 #print axioms invoke_copy_two_v1_nt16
 405 #print axioms invoke_signed_copy_v1_nt16
 406 #print axioms invoke_signed_copy_owner_and_account_v1_nt16
 407 #print axioms invoke_signed_copy_two_v1_nt16
 408 end AspisRefine.Pool.VaultCons.Hybrid16
 409 end
```

## AspisVaultNonPoolAccounting16.lean

```lean
   1 import AspisVaultAmountClassification4
   2 import RuntimePoolNestedOutcome15
   3 import RuntimeOwnerChange8
   4 
   5 /-! Raw projections of the adopted SPL-LEGACY-EXEC21 and RUNTIME-CUSTODY21
   6 rows (round-13 items (i)/(iii)), with the NAMED PENDING nested outcome row.
   7 The input-domain restriction is the unchanged AmountDomain6, not Frozen
   8 coverage. Token scopes are counted once; foreign scopes expand their bodies.
   9 No endpoint amount or per-node custody invariant is a contract premise. -/
  10 noncomputable section
  11 namespace AspisRefine.Pool.VaultCons.Hybrid16
  12 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  13 open AspisRefine.Pool.VaultConfig.Split11 Trace6 Hybrid15
  14 attribute [local instance] Classical.propDecidable
  15 
  16 /-- Scoped effective receipts. A Token instruction summarizes its complete
  17 callee effect; its implementation writes are not counted again. Failed scopes
  18 suppress all descendants, including forwarded privilege. -/
  19 def scopedReceipts16 (token : solana_pubkey.Pubkey)
  20     (ancestors : List solana_pubkey.Pubkey) : Execution21 → List Receipt1
  21   | .atom _ _ => []
  22   | .seq a b => scopedReceipts16 token ancestors a ++ scopedReceipts16 token ancestors b
  23   | .call ix _ _ _ _ success body => if success then
  24       if ix.program_id = token then [(ix,ancestors)]
  25       else scopedReceipts16 token (ancestors ++ [ix.program_id]) body
  26     else []
  27 
  28 def credits16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat :=
  29   (rs.map (fun r => (contribution4 pool token key r).2.2)).sum
  30 
  31 /-- Raw decoder domain of the adopted ordinary-authority branch. The legacy
  32 Token processor recognizes multisig authority accounts by Token ownership and
  33 355-byte length. This is a raw observation, not signer/debit exclusion. -/
  34 def OrdinaryAuthority16 (token pda : solana_pubkey.Pubkey) (b : PhysicalAccountState) : Prop :=
  35   (b pda).copied_owner ≠ token ∨ (b pda).copied_data.deref.val.length ≠ 355
  36 
  37 end AspisRefine.Pool.VaultCons.Hybrid16
  38 namespace AspisX2
  39 open Aeneas Aeneas.Std AspisRefine.Payment
  40 open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
  41 open AspisRefine.Pool.VaultConfig.Split11
  42 
  43 /-- Per-call SPL custody projection, on the existing clean live domain.
  44 It is the raw form of custodySplit11: packing retains custody and a live state;
  45 a mutation outside that packing alternative requires owner privilege.
  46 It mentions neither amounts nor conservation. -/
  47 def _root_.AspisContracts.SPL_LEGACY_EXEC21.rawCustody16 (pool token pda : solana_pubkey.Pubkey)
  48     (initial : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
  49     (signers : List solana_pubkey.Pubkey) (b a : PhysicalAccountState)
  50     (success : Bool) : Prop :=
  51   Canonical11 pool pda →
  52   (∃ mint, Initial11 token mint pda initial) →
  53   ∀ key, ix.program_id = token → success = true → Live11 (b key) →
  54     custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
  55     OrdinaryAuthority16 token pda b →
  56     (PackedEffect11 (b key) (a key) ∧ Live11 (a key)) ∨ pda ∈ signers
  57 
  58 /-- Round-13 (i), raw authority validation. An encoded positive debit of the
  59 selected clean account needs its owner signer; no delegate is configured.
  60 RawEffect3 supplies arithmetic separately. This is not debit exclusion. -/
  61 def _root_.AspisContracts.SPL_LEGACY_EXEC21.rawAuthority16 (pool token pda : solana_pubkey.Pubkey)
  62     (initial : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
  63     (signers : List solana_pubkey.Pubkey) (b : PhysicalAccountState)
  64     (success : Bool) : Prop :=
  65   Canonical11 pool pda →
  66   (∃ mint, Initial11 token mint pda initial) →
  67   ∀ key ancestors op, ix.program_id = token → success = true →
  68     custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
  69     OrdinaryAuthority16 token pda b → NonNative3 token (b key) →
  70     instructionOp3 (ix,ancestors) = some op →
  71     0 < (movement3 key op).2 → pda ∈ signers
  72 
  73 /-- Adopted owner-only DATA frame at the current executing program.
  74 Owner reassignment is governed separately by NAMED PENDING RuntimeOwnerChange8. -/
  75 def _root_.AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16
  76     (current token : solana_pubkey.Pubkey) (b a : PhysicalAccountState) : Prop :=
  77   ∀ key, (b key).copied_owner = token → current ≠ token →
  78     (a key).copied_data = (b key).copied_data
  79 
  80 /-- Canonical PDA privilege originates under a Pool ancestor; forwarding is
  81 retained. Canonical11 is supplied by the principal theorem's target domain. -/
  82 def _root_.AspisContracts.RUNTIME_CUSTODY21.rawOrigin16
  83     (pool pda : solana_pubkey.Pubkey) (ancestors signers : List solana_pubkey.Pubkey) : Prop :=
  84   pda ∈ signers → pool ∈ ancestors
  85 
  86 end AspisX2
  87 namespace AspisRefine.Pool.VaultCons.Hybrid16
  88 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  89 open AspisRefine.Pool.VaultConfig.Split11 Trace6 Hybrid15
  90 
  91 attribute [local instance] Classical.propDecidable
  92 
  93 abbrev TokenCustody16 := AspisContracts.SPL_LEGACY_EXEC21.rawCustody16
  94 abbrev TokenAuthority16 := AspisContracts.SPL_LEGACY_EXEC21.rawAuthority16
  95 
  96 /-- Recursive raw projections at the SAME nodes as Raw6. Atoms use the
  97 current executing program, not the top-level program. The origin clause is
  98 round-13 (iii), including forwarding through arbitrary descendants. The
  99 nested clause uses observed deployed heights and the named pending row.
 100 Raw6 retains all raw bodies, including tentative failed bodies; these
 101 projections recurse only through surviving foreign scopes used by the fold. -/
 102 def RawRules16 (pool token pda : solana_pubkey.Pubkey)
 103     (initial : account_write.AccountCopyV1)
 104     (current : solana_pubkey.Pubkey) (ancestors : List solana_pubkey.Pubkey) :
 105     Execution21 → Prop
 106   | .atom b a => AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16 current token b a ∧
 107       (∀ key, (a key).copied_owner ≠ (b key).copied_owner →
 108         ∃ writable : Bool, AspisContracts.RuntimeOwnerChange8 current (b key).copied_owner
 109           writable (b key).copied_data.deref.val)
 110   | .seq a b => RawRules16 pool token pda initial current ancestors a ∧
 111       RawRules16 pool token pda initial current ancestors b
 112   | .call ix infos signers b a success body =>
 113       (ix.program_id = token → success = true → OrdinaryAuthority16 token pda b) ∧
 114       TokenCustody16 pool token pda initial ix signers b a success ∧
 115       TokenAuthority16 pool token pda initial ix signers b success ∧
 116       AspisContracts.RUNTIME_CUSTODY21.rawOrigin16 pool pda ancestors signers ∧
 117       (ix.program_id = pool → ∃ height top,
 118         processor.runtime_stack_height_v1 = .ok height ∧
 119         solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ height ≠ top ∧
 120         AspisContracts.RuntimePoolNestedOutcome15 pool height top
 121           (.call ix infos signers b a success body)) ∧
 122       (success = true → ix.program_id ≠ token → ix.program_id ≠ pool →
 123         RawRules16 pool token pda initial ix.program_id (ancestors ++ [ix.program_id]) body)
 124 
 125 /-- Pure decoder accounting on the prefix-corrected domain. A surviving
 126 unsigned Token scope has no numeric debit, D or W, and its credit is U.
 127 A deleted account cannot satisfy the separate packed-custody alternative. -/
 128 theorem unsigned_ledger16 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
 129     (op : AmountOp3) (b a : account_write.AccountCopyV1)
 130     (program : r.1.program_id = token) (noPool : pool ∉ r.2)
 131     (decoded : instructionOp3 r = some op) (effect : RawEffect3 op key b a)
 132     (noDebit : (movement3 key op).2 = 0) :
 133     ledgerValue3 a = ledgerValue3 b + (contribution4 pool token key r).2.2 ∧
 134     (contribution4 pool token key r).1 = 0 ∧
 135     (contribution4 pool token key r).2.1 = 0 ∧ unmatchedDebit4 pool key r op = 0 := by
 136   have accounting := movement_accounting4 pool token key r op program decoded
 137   have raw := effect_ledger3 op key b a effect
 138   have d : (contribution4 pool token key r).1 = 0 := by
 139     cases op <;> simp [contribution4,decodedFlow4,decoded,program,noPool] <;> split_ifs <;> rfl
 140   have w : (contribution4 pool token key r).2.1 = 0 := by
 141     cases op <;> simp [contribution4,decodedFlow4,decoded,program,noPool] <;> split_ifs <;> rfl
 142   exact ⟨by omega,d,w,by omega⟩
 143 
 144 /-- Full non-Pool effective-tree accounting. Custody is proved along the
 145 scoped induction, not assumed at raw predecessors. Nested Pool frames use
 146 nested_effective_identity15; successful Token scopes use the SAME exec as
 147 Raw6 and amountEffect3. U is an explicit receipt sum, never a residual. -/
 148 theorem nonPool_accounting16 (writes : Writes6) (exec : Exec6)
 149     (pool token pda key : solana_pubkey.Pubkey)
 150     (initial : account_write.AccountCopyV1) (initialOwner : initial.copied_owner = token)
 151     (initialization : ∃ mint, Initial11 token mint pda initial)
 152     (canonical : Canonical11 pool pda)
 153     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
 154     (e : Execution21) (valid : Raw6 writes exec e)
 155     (domain : AmountDomain6 token key e)
 156     (current : solana_pubkey.Pubkey) (ancestors : List solana_pubkey.Pubkey)
 157     (rules : RawRules16 pool token pda initial current ancestors e)
 158     (foreign : current ≠ token) (noPool : pool ∉ ancestors)
 159     (entry : custodyConfigurationBytes (e.pre key) = custodyConfigurationBytes initial)
 160     (live : Live11 (e.pre key)) :
 161     custodyConfigurationBytes (e.post key) = custodyConfigurationBytes initial ∧
 162     Live11 (e.post key) ∧
 163     ledgerValue3 (e.post key) = ledgerValue3 (e.pre key) +
 164       credits16 pool token key (scopedReceipts16 token ancestors e) ∧
 165     (∀ r ∈ scopedReceipts16 token ancestors e,
 166       (contribution4 pool token key r).1 = 0 ∧
 167       (contribution4 pool token key r).2.1 = 0 ∧
 168       ∃ op, instructionOp3 r = some op ∧ unmatchedDebit4 pool key r op = 0) := by
 169   induction e generalizing current ancestors with
 170   | atom b a =>
 171     have own : (b key).copied_owner = token := (congrArg Prod.fst entry).trans initialOwner
 172     have bytes := rules.1 key own foreign
 173     have owner : (a key).copied_owner = (b key).copied_owner := by
 174       by_contra changed
 175       obtain ⟨writable,row⟩ := rules.2 key changed
 176       exact foreign (row.1.trans own)
 177     have custody : custodyConfigurationBytes (a key) = custodyConfigurationBytes (b key) := by
 178       simp only [custodyConfigurationBytes,owner,bytes]
 179     have state : stateByte11 (a key) = stateByte11 (b key) := by simp only [stateByte11,bytes]
 180     refine ⟨custody.trans entry,?_,?_,?_⟩
 181     · change Live11 (a key)
 182       change Live11 (b key) at live
 183       unfold Live11 at *; rw [state]; exact live
 184     · change ledgerValue3 (a key) = ledgerValue3 (b key) + 0
 185       simp only [Nat.add_zero,ledgerValue3,vaultAmount1,bytes]
 186     · simp [scopedReceipts16]
 187   | seq a b ia ib =>
 188     have first := ia valid.1 domain.1 current ancestors rules.1 foreign noPool entry live
 189     have second := ib valid.2.1 domain.2 current ancestors rules.2 foreign noPool
 190       (valid.2.2 ▸ first.1) (valid.2.2 ▸ first.2.1)
 191     refine ⟨second.1,second.2.1,?_,?_⟩
 192     · have thread := congrArg (fun s => ledgerValue3 (s key)) valid.2.2
 193       simp only [Execution21.pre,Execution21.post,scopedReceipts16,credits16,List.map_append,List.sum_append] at *
 194       omega
 195     · intro r mem
 196       rcases List.mem_append.mp mem with ha | hb
 197       · exact first.2.2.2 r ha
 198       · exact second.2.2.2 r hb
 199   | call ix infos signers b a success body ih =>
 200     obtain ⟨ordinary,custody,authority,origin,nested,bodyRules⟩ := rules
 201     by_cases isPool : ix.program_id = pool
 202     · obtain ⟨height,top,stack,constant,nonTop,outcome⟩ := nested isPool
 203       have failed := (nested_effective_identity15 pool height top stack constant nonTop ix isPool
 204         infos signers b a success body outcome [] ancestors).1
 205       subst success
 206       exact ⟨entry,live,by simp [Execution21.pre,Execution21.post,scopedReceipts16,credits16],by simp [scopedReceipts16]⟩
 207     · cases success with
 208       | false =>
 209         exact ⟨entry,live,by simp [Execution21.pre,Execution21.post,scopedReceipts16,credits16],by simp [scopedReceipts16]⟩
 210       | true =>
 211         have absent : pda ∉ signers := fun signed => noPool (origin signed)
 212         by_cases isToken : ix.program_id = token
 213         · have packed := custody canonical initialization key isToken rfl live entry (ordinary isToken rfl)
 214           rcases packed with packed | signed
 215           · obtain ⟨op,decoded,effect⟩ := spl (ix,ancestors) b a key isToken (domain.1 isToken) valid.1
 216             have zero : (movement3 key op).2 = 0 := by
 217               by_contra h
 218               exact absent (authority canonical initialization key ancestors op isToken rfl entry (ordinary isToken rfl) (domain.1 isToken) decoded (by omega))
 219             obtain ⟨equation,d,w,x⟩ := unsigned_ledger16 pool token key (ix,ancestors) op
 220               (b key) (a key) isToken noPool decoded effect zero
 221             refine ⟨(packed_effect_custody11 _ _ packed.1).trans entry,packed.2,?_,?_⟩
 222             · simpa [Execution21.pre,Execution21.post,scopedReceipts16,isToken,credits16] using equation
 223             · intro r mem
 224               have equal : r = (ix,ancestors) := by simpa [scopedReceipts16,isToken] using mem
 225               subst r
 226               exact ⟨d,w,op,decoded,x⟩
 227           · exact False.elim (absent signed)
 228         · have nextNoPool : pool ∉ ancestors ++ [ix.program_id] := by simp [noPool,Ne.symm isPool]
 229           have childEntry : custodyConfigurationBytes (body.pre key) = custodyConfigurationBytes initial := by
 230             rw [valid.2.2.1]; exact entry
 231           have childLive : Live11 (body.pre key) := by rw [valid.2.2.1]; exact live
 232           have child := ih valid.2.1 domain.2 ix.program_id (ancestors ++ [ix.program_id])
 233             (bodyRules rfl isToken isPool) isToken nextNoPool childEntry childLive
 234           rw [valid.2.2.1,valid.2.2.2] at child
 235           simpa only [Execution21.pre,Execution21.post,ite_true,scopedReceipts16,if_neg isToken] using child
 236 
 237 #print axioms unsigned_ledger16
 238 #print axioms nonPool_accounting16
 239 end AspisRefine.Pool.VaultCons.Hybrid16
 240 end
```

## AspisVaultPoolAccounting16.lean

```lean
   1 import AspisVaultPoolArithmetic16
   2 import AspisVaultPoolSource16
   3 
   4 /-! Round 16: amount accounting on the actual computed Pool log. The amount
   5 contracts constrain the same primitive interpretations as the adopted endpoint.
   6 The domain is explicitly the existing Initialized non-native G1 domain;
   7 Frozen-input extension and physical deployment linkage remain separate. -/
   8 noncomputable section
   9 namespace AspisRefine.Pool.VaultCons.Hybrid16
  10 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  11 open Logged28 Combined30 Faithful31 AspisRefine.Pool.VaultConfig
  12 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  13 attribute [local instance] Classical.propDecidable
  14 
  15 def debits16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat :=
  16   (rs.map (fun r => (contribution4 pool token key r).2.1)).sum
  17 
  18 def deposits16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat :=
  19   (rs.map (fun r => (contribution4 pool token key r).1)).sum
  20 
  21 /-- Receipt instructions are computed from the actual source log. System and
  22 InitializeAccount3 contribute zero; only the planned Token transfers survive
  23 numeric accounting. Verifier and WRITE are framed separately, not CPI terms. -/
  24 def computedReceipts16 {R : Type} (pool : solana_pubkey.Pubkey) : List (Entry R) → List Receipt1 :=
  25   List.filterMap (fun e => match e with | .pool c => some (instruction c,[pool]) | _ => none)
  26 
  27 /-- Repeats the unchanged G1 caller domain at each actual primitive state.
  28 This contains no effect or amount equation. -/
  29 def PoolDomain16 {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
  30     (v : InvocationPostState) (w : WriteDataPostState) (token key : solana_pubkey.Pubkey) :
  31     PhysicalAccountState → List (Entry R) → Prop
  32   | _, [] => True
  33   | b, e :: es =>
  34       (match e with | .pool c => (instruction c).program_id = token → NonNative3 token (b key) | _ => True) ∧
  35       PoolDomain16 u s v w token key (effect u s v w b e) es
  36 
  37 theorem noTransfer_contribution16 (builders : SystemBuilders12)
  38     (pool token key : solana_pubkey.Pubkey)
  39     (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
  40     (ix : solana_instruction.Instruction) (good : NoTransferIx16 ix) :
  41     contribution4 pool token key (ix,[pool]) = (0,0,0) := by
  42   rcases good with built | tag
  43   · obtain ⟨a,b,c,d,e,f,g,h⟩ := builders
  44     have ne := system_built_not_token a b c d e f g h ix built token tokenId
  45     simp [contribution4,ne]
  46   · have decoded : instructionOp3 (ix,[pool]) = some .unchanged := by
  47       simp [instructionOp3,decodedFlow1,fallbackOp3,tag]
  48     simp [contribution4,decodedFlow4,decoded]
  49 
  50 theorem data_ledger16 (b a : account_write.AccountCopyV1)
  51     (same : systemConfig5 a = systemConfig5 b) : ledgerValue3 a = ledgerValue3 b := by
  52   have bytes : a.copied_data = b.copied_data := congrArg Prod.snd same
  53   simp only [ledgerValue3,vaultAmount1,bytes]
  54 
  55 /-- Source-classified fold, not a preservation callback. Every nonzero term
  56 is a successful source-planned Token transfer and uses round 3's full amount
  57 projection. The induction also derives custody/liveness at each fold input. -/
  58 theorem pool_fold_accounting16 {R : Type}
  59     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  60     (pool token mint pda key : solana_pubkey.Pubkey)
  61     (arithmetic : PoolArithmetic16 token u s)
  62     (init : ExistingInit16 u s)
  63     (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  64     (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  65     (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
  66     (readonly : Readonly16 v) (builders : SystemBuilders12)
  67     (initial : account_write.AccountCopyV1)
  68     (initialization : Initial11 token mint pda initial)
  69     (b : PhysicalAccountState) (log : List (Entry R))
  70     (entry : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial)
  71     (live : Live11 (b key)) (shape : GoodEntries16 log)
  72     (domain : PoolDomain16 u s v w token key b log)
  73     (excluded : ∀ a lo hi bytes ans, Entry.WRITE a lo hi bytes ans ∈ log → a.key ≠ key) :
  74     custodyConfigurationBytes (fold u s v w b log key) = custodyConfigurationBytes initial ∧
  75     Live11 (fold u s v w b log key) ∧
  76     ledgerValue3 (fold u s v w b log key) + debits16 pool token key (computedReceipts16 pool log) =
  77       ledgerValue3 (b key) + deposits16 pool token key (computedReceipts16 pool log) ∧
  78     credits16 pool token key (computedReceipts16 pool log) = 0 := by
  79   induction log generalizing b with
  80   | nil => exact ⟨entry,live,by simp [computedReceipts16,debits16,deposits16,fold],rfl⟩
  81   | cons e es ih =>
  82     have good := shape e List.mem_cons_self
  83     have owner : (b key).copied_owner = token := (congrArg Prod.fst entry).trans initialization.1
  84     have one : custodyConfigurationBytes (effect u s v w b e key) = custodyConfigurationBytes (b key) ∧
  85         stateByte11 (effect u s v w b e key) = stateByte11 (b key) ∧
  86         ledgerValue3 (effect u s v w b e key) + debits16 pool token key (computedReceipts16 pool [e]) =
  87           ledgerValue3 (b key) + deposits16 pool token key (computedReceipts16 pool [e]) ∧
  88         credits16 pool token key (computedReceipts16 pool [e]) = 0 := by
  89       cases e with
  90       | pool c =>
  91         rcases good with nt | ⟨safe,success⟩
  92         · have same := noTransfer_step16 u s foreign init builders token mint pda initial initialization b key entry live c nt
  93           have split := same_data_split12 _ _ same
  94           have eq := data_ledger16 _ _ same
  95           have zero := noTransfer_contribution16 builders pool token key initialization.2.1 (instruction c) nt
  96           exact ⟨split.1,split.2,by simpa [effect,computedReceipts16,debits16,deposits16,zero] using eq,
  97             by simp [computedReceipts16,credits16,zero]⟩
  98         · have split := pool_step12 u s spl foreign builders token mint pda initial initialization b key entry live c safe
  99           by_cases isToken : (instruction c).program_id = token
 100           · obtain ⟨op,decoded,raw⟩ := call_rawEffect16 u s token key arithmetic c b isToken (domain.1 isToken) success [pool]
 101             have tags : (instruction c).data.slice.val.head? = some (12#u8) ∨
 102                 (instruction c).data.slice.val.head? = some (18#u8) := by
 103               rcases safe with built | ⟨tag,tail,bytes,tagEq⟩
 104               · obtain ⟨a,b,c,d,e,f,g,h⟩ := builders
 105                 exact False.elim (system_built_not_token a b c d e f g h _ built token initialization.2.1 isToken)
 106               · change (instruction c).data.val.head? = _ ∨ (instruction c).data.val.head? = _
 107                 rw [bytes]
 108                 rcases tagEq with rfl | rfl <;> simp
 109             obtain ⟨eq,zero,_⟩ := pool_ledger16 pool token key (instruction c,[pool]) op (b key)
 110               (poolEffect u s b c key) isToken (by simp) decoded (allowed_op16 _ _ tags decoded) raw
 111             exact ⟨split.1,split.2,by simpa [effect,computedReceipts16,debits16,deposits16] using eq,
 112               by simpa [computedReceipts16,credits16] using zero⟩
 113           · have raw := foreign token (instruction c) b key owner isToken
 114             have same : systemConfig5 (poolEffect u s b c key) = systemConfig5 (b key) := by
 115               cases c <;> first | exact raw.1 _ | exact raw.2 _ _
 116             have eq := data_ledger16 _ _ same
 117             have zero : contribution4 pool token key (instruction c,[pool]) = (0,0,0) := by simp [contribution4,isToken]
 118             exact ⟨split.1,split.2,by simpa [effect,computedReceipts16,debits16,deposits16,zero] using eq,
 119               by simp [computedReceipts16,credits16,zero]⟩
 120       | verifier c =>
 121         cases c with
 122         | invoke_for_return_data r a ix infos ans =>
 123           have same := readonly ix infos b key (good key)
 124           change custodyConfigurationBytes (v ix infos b key) = _ ∧ _
 125           simp only [effect,same]
 126           exact ⟨True.intro,True.intro,by simp [computedReceipts16,debits16,deposits16,fold],rfl⟩
 127       | WRITE a lo hi bytes ans =>
 128         have same := writeFrame a lo hi bytes b key (excluded a lo hi bytes ans List.mem_cons_self)
 129         change custodyConfigurationBytes (w a lo hi bytes b key) = _ ∧ _
 130         simp only [effect,same]
 131         exact ⟨True.intro,True.intro,by simp [computedReceipts16,debits16,deposits16,fold],rfl⟩
 132     have nextLive : Live11 (effect u s v w b e key) := by unfold Live11 at *; rw [one.2.1]; exact live
 133     have rest := ih (effect u s v w b e) (one.1.trans entry) nextLive
 134       (fun x mem => shape x (List.mem_cons_of_mem _ mem)) domain.2
 135       (fun a lo hi bytes ans mem => excluded a lo hi bytes ans (List.mem_cons_of_mem _ mem))
 136     refine ⟨rest.1,rest.2.1,?_,?_⟩
 137     · have receipts : computedReceipts16 pool (e :: es) = computedReceipts16 pool [e] ++ computedReceipts16 pool es := by
 138         cases e <;> rfl
 139       simp only [fold,List.foldl_cons,receipts,debits16,deposits16,List.map_append,List.sum_append] at *
 140       exact (by omega)
 141     · have receipts : computedReceipts16 pool (e :: es) = computedReceipts16 pool [e] ++ computedReceipts16 pool es := by
 142         cases e <;> rfl
 143       simp only [receipts,credits16,List.map_append,List.sum_append] at *
 144       omega
 145 
 146 #print axioms noTransfer_contribution16
 147 #print axioms data_ledger16
 148 #print axioms pool_fold_accounting16
 149 end AspisRefine.Pool.VaultCons.Hybrid16
 150 end
```

## AspisVaultPoolArithmetic16.lean

```lean
   1 import AspisVaultNoTransferSource16
   2 import AspisVaultNonPoolAccounting16
   3 
   4 /-! Round-16 primitive arithmetic, using the same unsigned/signed functions as
   5 Faithful31.fold. SPL amountEffect3 is specialized at successful actual runtime
   6 boundaries; the raw InitializeAccount3 and readonly frames are projections of
   7 the adopted full SPL/runtime semantics, not balance assumptions. -/
   8 noncomputable section
   9 namespace AspisRefine.Pool.VaultCons.Hybrid16
  10 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  11 open Logged28 Combined30 Faithful31 Trace6 AspisRefine.Pool.VaultConfig
  12 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  13 attribute [local instance] Classical.propDecidable
  14 
  15 def unsignedExec16 (u : InvocationPostState) (infos : Slice solana_account_info.AccountInfo) : Exec6 :=
  16   fun ix b => if solana_program.program.invoke ix infos = .ok (.Ok ()) then some (u ix infos b) else none
  17 
  18 def signedExec16 (s : SignedInvocationPostState) (infos : Slice solana_account_info.AccountInfo)
  19     (seeds : Slice (Slice (Slice U8))) : Exec6 :=
  20   fun ix b => if solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) then some (s ix infos seeds b) else none
  21 
  22 end AspisRefine.Pool.VaultCons.Hybrid16
  23 namespace AspisX2
  24 open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.Pool.Faithful31
  25 open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
  26 open AspisRefine.Pool.VaultConfig.Split11
  27 
  28 /-- Full adopted SPL amount row at the actual successful invoke boundary.
  29 Its content is exactly amountEffect3, with no source shape or fold equation. -/
  30 def _root_.AspisContracts.SPL_LEGACY_EXEC21.poolArithmetic16 (token : solana_pubkey.Pubkey)
  31     (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  32   (∀ infos, AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 (unsignedExec16 u infos) token) ∧
  33   (∀ infos seeds, AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 (signedExec16 s infos seeds) token)
  34 
  35 /-- Existing initialized accounts cannot be reinitialized by opcode 18.
  36 Rejected CPI has no effective owner/data mutation. No amount equation occurs. -/
  37 def _root_.AspisContracts.SPL_LEGACY_EXEC21.existingInit16 (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  38   ∀ token mint pda initial, Initial11 token mint pda initial →
  39   ∀ ix b key, ix.program_id = token → ix.data.slice.val.head? = some (18#u8) →
  40     Live11 (b key) → custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
  41     (∀ infos, systemConfig5 (u ix infos b key) = systemConfig5 (b key)) ∧
  42     (∀ infos seeds, systemConfig5 (s ix infos seeds b key) = systemConfig5 (b key))
  43 
  44 /-- Validator writable privilege frame, including rejected calls. -/
  45 def _root_.AspisContracts.RuntimeCpi.readonly16 (v : InvocationPostState) : Prop :=
  46   ∀ ix infos b key, ¬ instructionWritable ix key → v ix infos b key = b key
  47 
  48 end AspisX2
  49 namespace AspisRefine.Pool.VaultCons.Hybrid16
  50 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  51 open Logged28 Combined30 Faithful31 Trace6 AspisRefine.Pool.VaultConfig
  52 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  53 attribute [local instance] Classical.propDecidable
  54 
  55 abbrev PoolArithmetic16 := AspisContracts.SPL_LEGACY_EXEC21.poolArithmetic16
  56 abbrev ExistingInit16 := AspisContracts.SPL_LEGACY_EXEC21.existingInit16
  57 abbrev Readonly16 := AspisContracts.RuntimeCpi.readonly16
  58 
  59 /-- The primitive instruction is literally the source log record's instruction. -/
  60 theorem call_rawEffect16 {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
  61     (token key : solana_pubkey.Pubkey) (arithmetic : PoolArithmetic16 token u s)
  62     (c : CallRecord R) (b : PhysicalAccountState)
  63     (program : (instruction c).program_id = token) (domain : NonNative3 token (b key))
  64     (success : System5.success c) (ancestors : List solana_pubkey.Pubkey) :
  65     ∃ op, instructionOp3 (instruction c,ancestors) = some op ∧
  66       RawEffect3 op key (b key) (poolEffect u s b c key) := by
  67   cases c with
  68   | invoke r a ix infos result =>
  69     apply arithmetic.1 infos (ix,ancestors) b _ key program domain
  70     change solana_program.program.invoke ix infos = .ok (.Ok ()) at success
  71     simp only [unsignedExec16,success,ite_true]
  72     rfl
  73   | invoke_signed r a ix infos seeds result =>
  74     apply arithmetic.2 infos seeds (ix,ancestors) b _ key program domain
  75     change solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) at success
  76     simp only [signedExec16,success,ite_true]
  77     rfl
  78   | invoke_copy_v1 r a ix infos index result =>
  79     apply arithmetic.1 infos (ix,ancestors) b _ key program domain
  80     change solana_program.program.invoke ix infos = .ok (.Ok ()) at success
  81     simp only [unsignedExec16,success,ite_true]
  82     rfl
  83   | invoke_copy_two_v1 r a ix infos first second result =>
  84     apply arithmetic.1 infos (ix,ancestors) b _ key program domain
  85     change solana_program.program.invoke ix infos = .ok (.Ok ()) at success
  86     simp only [unsignedExec16,success,ite_true]
  87     rfl
  88   | invoke_signed_copy_v1 r a ix infos seeds index result =>
  89     apply arithmetic.2 infos seeds (ix,ancestors) b _ key program domain
  90     change solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) at success
  91     simp only [signedExec16,success,ite_true]
  92     rfl
  93   | invoke_signed_copy_owner_and_account_v1 r a ix infos seeds oi ai result =>
  94     apply arithmetic.2 infos seeds (ix,ancestors) b _ key program domain
  95     change solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) at success
  96     simp only [signedExec16,success,ite_true]
  97     rfl
  98   | invoke_signed_copy_two_v1 r a ix infos seeds first second result =>
  99     apply arithmetic.2 infos seeds (ix,ancestors) b _ key program domain
 100     change solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) at success
 101     simp only [signedExec16,success,ite_true]
 102     rfl
 103 
 104 /-- Only the existing two source-allowed Token tags can occur. The decoder's
 105 successful result at tag 12 is a transfer; tag 18 is unchanged. -/
 106 theorem allowed_op16 (r : Receipt1) (op : AmountOp3)
 107     (tag : r.1.data.slice.val.head? = some (12#u8) ∨
 108       r.1.data.slice.val.head? = some (18#u8))
 109     (decoded : instructionOp3 r = some op) :
 110     (∃ src dst n, op = .transfer src dst n) ∨ op = .unchanged := by
 111   rcases tag with tag | tag
 112   · simp only [instructionOp3,decodedFlow1,fallbackOp3,tag] at decoded
 113     simp at decoded
 114     split_ifs at decoded <;>
 115       cases hs : metaKey1 r.1 0 <;> cases hd : metaKey1 r.1 2 <;>
 116       simp [hs,hd] at decoded
 117     all_goals first
 118       | (subst op; exact Or.inl ⟨_,_,_,rfl⟩)
 119       | contradiction
 120   · have same : instructionOp3 r = some .unchanged := by
 121       simp [instructionOp3,decodedFlow1,fallbackOp3,tag]
 122     exact Or.inr (Option.some.inj (decoded.symm.trans same))
 123 
 124 /-- No unplanned numeric debit/credit remains in a Pool transfer occurrence.
 125 The existing prefix-corrected D/W terms use the actual encoded instruction. -/
 126 theorem pool_ledger16 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
 127     (op : AmountOp3) (b a : account_write.AccountCopyV1)
 128     (program : r.1.program_id = token) (ancestry : pool ∈ r.2)
 129     (decoded : instructionOp3 r = some op)
 130     (allowed : (∃ src dst n, op = .transfer src dst n) ∨ op = .unchanged)
 131     (raw : RawEffect3 op key b a) :
 132     ledgerValue3 a + (contribution4 pool token key r).2.1 =
 133       ledgerValue3 b + (contribution4 pool token key r).1 ∧
 134     (contribution4 pool token key r).2.2 = 0 ∧ unmatchedDebit4 pool key r op = 0 := by
 135   have accounting := movement_accounting4 pool token key r op program decoded
 136   have equation := effect_ledger3 op key b a raw
 137   have zero : (contribution4 pool token key r).2.2 = 0 ∧ unmatchedDebit4 pool key r op = 0 := by
 138     rcases allowed with ⟨src,dst,n,rfl⟩ | rfl <;>
 139       simp [contribution4,decodedFlow4,decoded,program,ancestry,unmatchedDebit4] <;>
 140       split_ifs <;> simp_all
 141   exact ⟨by omega,zero⟩
 142 
 143 /-- No-transfer source helper on the SAME fold primitive. Ownership and all
 144 bytes are retained; this is stronger than erasing the amount bytes. -/
 145 theorem noTransfer_step16 {R : Type}
 146     (u : InvocationPostState) (s : SignedInvocationPostState)
 147     (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
 148     (init : ExistingInit16 u s) (builders : SystemBuilders12)
 149     (token mint pda : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 150     (initialization : Initial11 token mint pda initial)
 151     (b : PhysicalAccountState) (key : solana_pubkey.Pubkey)
 152     (entry : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial)
 153     (live : Live11 (b key)) (c : CallRecord R) (shape : NoTransferIx16 (instruction c)) :
 154     systemConfig5 (poolEffect u s b c key) = systemConfig5 (b key) := by
 155   have owner : (b key).copied_owner = token := (congrArg Prod.fst entry).trans initialization.1
 156   have step (ix : solana_instruction.Instruction) (good : NoTransferIx16 ix) :
 157       (∀ infos, systemConfig5 (u ix infos b key) = systemConfig5 (b key)) ∧
 158       (∀ infos seeds, systemConfig5 (s ix infos seeds b key) = systemConfig5 (b key)) := by
 159     by_cases isToken : ix.program_id = token
 160     · rcases good with system | tag
 161       · obtain ⟨a,b,c,d,e,f,g,h⟩ := builders
 162         exact False.elim (system_built_not_token a b c d e f g h ix system token initialization.2.1 isToken)
 163       · exact init token mint pda initial initialization ix b key isToken tag live entry
 164     · obtain ⟨up,sp⟩ := foreign token ix b key owner isToken
 165       exact ⟨up,sp⟩
 166   cases c <;> first | exact (step _ shape).1 _ | exact (step _ shape).2 _ _
 167 
 168 #print axioms call_rawEffect16
 169 #print axioms allowed_op16
 170 #print axioms pool_ledger16
 171 #print axioms noTransfer_step16
 172 end AspisRefine.Pool.VaultCons.Hybrid16
 173 end
```

## AspisVaultPoolSource16.lean

```lean
   1 import AspisVaultNoTransferSource16
   2 
   3 /-! Round-16 computation-only source classification. The only nontrivial
   4 Token movements come from the actual planned settlement records. -/
   5 noncomputable section
   6 namespace AspisX2
   7 open Aeneas Aeneas.Std
   8 /-- RuntimeCpi + S2TrustedSdkBorrow, unsigned form of the accepted round-8
   9 signedCopySuccess projection: the wrapper propagates invoke errors. -/
  10 def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16 : Prop :=
  11   ∀ ix infos first second copies,
  12     account_write.invoke_copy_two_v1 ix infos first second = .ok (.Ok copies) →
  13     solana_program.program.invoke ix infos = .ok (.Ok ())
  14 end AspisX2
  15 namespace AspisRefine.Pool.VaultCons.Hybrid16
  16 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
  17 open Logged28 Combined30 AspisRefine.State.Log5 AspisRefine.Pool.VaultConfig
  18 open AspisRefine.Pool.VaultConfig.Prefix8
  19 open AspisRefine.State.MarkerFold33
  20 local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  21 
  22 def GoodEntries16 {R : Type} (log : List (Entry R)) : Prop :=
  23   ∀ e ∈ log, match e with
  24     | .pool c => NoTransferIx16 (instruction c) ∨ (SafeIx (instruction c) ∧ System5.success c)
  25     | .WRITE _ _ _ _ _ => True
  26     | .verifier (.invoke_for_return_data _ _ ix _ _) => ∀ key, ¬ instructionWritable ix key
  27 
  28 theorem good_append16 {R : Type} (a b : List (Entry R)) :
  29     GoodEntries16 (a ++ b) ↔ GoodEntries16 a ∧ GoodEntries16 b := by
  30   simp only [GoodEntries16,List.mem_append,or_imp,forall_and]
  31 
  32 theorem good_pool16 {R : Type} (r : R) (calls : List (CallRecord R))
  33     (h : NoTransferLog16 (r,calls)) : GoodEntries16 (calls.map Entry.pool) := by
  34   intro e member
  35   obtain ⟨c,hc,rfl⟩ := List.mem_map.mp member
  36   exact Or.inl (h c hc)
  37 
  38 macro "finish_write_shape16" h:ident good:ident : tactic => `(tactic|
  39   (trace_steps $h
  40    all_goals
  41      have he := Result.ok_injective $h
  42      try casesm* _ × _
  43      cases he
  44      try casesm* Unit
  45      subst_vars
  46      try simp only [List.append_assoc]
  47      first
  48      | exact $good
  49      | (apply (good_append16 _ _).mpr; exact ⟨$good,by simp [GoodEntries16]⟩)))
  50 
  51 theorem root_shape16 {R : Type} (a : solana_account_info.AccountInfo)
  52     (pw : pair_forest.RootPageWriteV1) (initial out : List (Entry R))
  53     (h : rootWrites a pw initial = .ok (.Ok (),out))
  54     (good : GoodEntries16 initial) : GoodEntries16 out := by
  55   cases pw <;> unfold rootWrites write emit at h
  56   all_goals finish_write_shape16 h good
  57 
  58 theorem initialize_writes_shape16 {R : Type} (accounts : Slice solana_account_info.AccountInfo)
  59     (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
  60     (lanes : Slice (Array U8 768#usize)) (initial out : List (Entry R))
  61     (h : initializeWrites accounts created master lanes initial = .ok (.Ok (),out))
  62     (good : GoodEntries16 initial) : GoodEntries16 out := by
  63   unfold initializeWrites write emit at h
  64   finish_write_shape16 h good
  65 
  66 theorem checkpoint_writes_shape16 {R : Type} (ca ma : solana_account_info.AccountInfo)
  67     (len : Usize) (ci : Array U8 192#usize) (mi : Array U8 384#usize)
  68     (initial out : List (Entry R))
  69     (h : checkpointWrites ca ma len ci mi initial = .ok (.Ok (),out))
  70     (good : GoodEntries16 initial) : GoodEntries16 out := by
  71   unfold checkpointWrites write emit at h
  72   finish_write_shape16 h good
  73 
  74 theorem deposit_writes_shape16 {R : Type} (accounts : Slice solana_account_info.AccountInfo)
  75     (index : Usize) (created : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
  76     (inputs : pair_forest.DepositInputsV1) (initial out : List (Entry R))
  77     (h : depositWrites accounts index created mode inputs initial = .ok (.Ok (),out))
  78     (good : GoodEntries16 initial) : GoodEntries16 out := by
  79   unfold depositWrites write emit at h
  80   trace_steps h
  81   all_goals
  82     try casesm* _ × _
  83     trace_steps h
  84     apply root_shape16 _ _ _ _ h
  85     apply (good_append16 _ _).mpr
  86     exact ⟨good,by simp [GoodEntries16]⟩
  87 
  88 theorem initialize_shape16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  89     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  90     (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
  91     (h : initializeTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
  92     GoodEntries16 out := by
  93   unfold initializeTrace at h
  94   trace_steps h
  95   all_goals
  96     try casesm* _ × _
  97     trace_steps h
  98     have he := Result.ok_injective h
  99     try casesm* _ × _
 100     cases he
 101     try casesm* Unit
 102     simp_all only [Aeneas.Std.lift,Result.ok.injEq]
 103     subst_vars
 104     unfold create_initialize_accounts_v1Trace at *
 105     obtain ⟨calls,source,logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
 106     simp only [List.nil_append] at logEq
 107     apply initialize_writes_shape16 _ _ _ _ _ _ (by assumption)
 108     rw [logEq]
 109     exact good_pool16 _ calls (nt_pair_forest_create_initialize_accounts_v1 inst _ _ _ _ _ _ source (by simp [NoTransferLog16]))
 110 
 111 theorem checkpoint_shape16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 112     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
 113     (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
 114     (h : checkpointTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
 115     GoodEntries16 out := by
 116   unfold checkpointTrace at h
 117   trace_steps h
 118   all_goals
 119     try casesm* _ × _
 120     trace_steps h
 121     have he := Result.ok_injective h
 122     try casesm* _ × _
 123     cases he
 124     try casesm* Unit
 125     simp_all only [Aeneas.Std.lift,Result.ok.injEq]
 126     subst_vars
 127     unfold create_checkpoint_account_if_needed_v1Trace at *
 128     obtain ⟨calls,source,logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
 129     simp only [List.nil_append] at logEq
 130     apply checkpoint_writes_shape16 _ _ _ _ _ _ _ (by assumption)
 131     rw [logEq]
 132     exact good_pool16 _ calls (nt_pair_forest_create_checkpoint_account_if_needed_v1 inst _ _ _ _ _ _ _ source (by simp [NoTransferLog16]))
 133 
 134 theorem unsigned_copy_shape16
 135     (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
 136     (r a : processor.SolanaPoolCpiRuntimeV1) (ix : solana_instruction.Instruction)
 137     (infos : Slice solana_account_info.AccountInfo) (copies : account_write.AccountCopyV1 × account_write.AccountCopyV1)
 138     (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
 139     (h : (logged solana).invoke_copy_two_v1 (r,[]) ix infos 0#usize 2#usize = .ok (.Ok copies,(a,calls)))
 140     (safe : SafeIx ix) : GoodEntries16 (calls.map Entry.pool) := by
 141   dsimp only [logged] at h
 142   obtain ⟨call,log⟩ := appendCall_inv r a [] calls _ _ _ h
 143   rw [log]
 144   intro e mem
 145   simp only [List.nil_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
 146   subst e
 147   right
 148   refine ⟨safe,?_⟩
 149   apply unsignedCopy _ _ _ _ _
 150   unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1 at call
 151   raw_success8 call
 152 
 153 theorem deposit_settlement_shape16
 154     (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
 155     (r a : processor.SolanaPoolCpiRuntimeV1) (accounts : Slice solana_account_info.AccountInfo)
 156     (start : Usize) (plan : vault.LegacyDepositTransferPlanV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
 157     (h : pair_forest.settle_deposit_transfer_v1 (logged solana) (r,[]) accounts start plan = .ok (.Ok (),(a,calls)))
 158     (safe : SafeIx plan.instruction) : GoodEntries16 (calls.map Entry.pool) := by
 159   unfold pair_forest.settle_deposit_transfer_v1 at h
 160   repeat' (accepted_steps h; casesm _ × _)
 161   all_goals
 162     have he := Result.ok_injective h
 163     cases he
 164     casesm* core.result.Result _ _
 165     all_goals
 166       simp_all only [bind_tc_eq,bind_ok,Result.ok.injEq,reduceCtorEq,core.ops.control_flow.ControlFlow.Continue.injEq]
 167       all_goals
 168         exact unsigned_copy_shape16 unsignedCopy r a plan.instruction _ _ calls (by assumption) safe
 169 
 170 theorem deposit_shape16 (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
 171     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
 172     (data : Slice U8) (rent : solana_rent.Rent) (r s : processor.SolanaPoolCpiRuntimeV1) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
 173     (h : depositTrace solana program accounts data rent r [] = .ok ((.Ok (),s),out)) :
 174     GoodEntries16 out := by
 175   unfold depositTrace at h
 176   repeat' (trace_steps h; casesm _ × _)
 177   all_goals trace_steps h
 178   all_goals
 179     have he := Result.ok_injective h
 180     try casesm* _ × _
 181     cases he
 182     try casesm* Unit
 183     simp_all only [Aeneas.Std.lift,Result.ok.injEq]
 184     subst_vars
 185     unfold prepare_deposit_writable_page_v1Trace settle_deposit_transfer_v1Trace at *
 186     obtain ⟨pre,prepare,preEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
 187     obtain ⟨post,settle,postEq⟩ := collect_inv _ Entry.pool _ _ _ _ (by assumption)
 188     have pg := nt_pair_forest_prepare_deposit_writable_page_v1 solana _ _ _ _ _ _ _ _ _ prepare (by simp [NoTransferLog16])
 189     have sg := deposit_settlement_shape16 unsignedCopy _ _ _ _ _ post settle
 190       (deposit_plan_safe _ _ _ _ _ _ (by assumption))
 191     simp only [Prod.mk.injEq] at *
 192     repeat' casesm _ ∧ _
 193     subst_vars
 194     apply deposit_writes_shape16 _ _ _ _ _ _ _ (by assumption)
 195     try simp only [List.nil_append]
 196     exact (good_append16 _ _).mpr ⟨good_pool16 _ pre pg,sg⟩
 197 theorem terminal_shape16
 198     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
 199     (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
 200     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
 201     (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
 202     (r a : processor.SolanaPoolCpiRuntimeV1) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
 203     (h : run solana program accounts data slot rent r [] = .ok ((.Ok (),a),out)) : GoodEntries16 out := by
 204   unfold run at h
 205   trace_steps h
 206   all_goals
 207     have he := Result.ok_injective h
 208     try casesm* _ × _
 209     cases he
 210     obtain ⟨inputs,layout,ready,plan,created,r1,verified,host1,master,image,l1,l2,l3,hp,hv,hs,hw⟩ :=
 211       terminal_stages solana program accounts data slot rent r _ _ _ (by assumption)
 212     unfold prepareTrace at hp
 213     obtain ⟨pre,prepare,preEq⟩ := collect_inv _ Entry.pool [] l1 _ r1 hp
 214     have pg : GoodEntries16 l1 := by
 215       rw [preEq]
 216       simp only [List.nil_append]
 217       exact good_pool16 _ pre (nt_pair_forest_prepare_terminal_marker_v1 solana _ _ _ _ _ _ _ prepare (by simp [NoTransferLog16]))
 218     obtain ⟨ix,infos,p,d,call,verEq,readonly⟩ := verifyTrace_readonly metas _ _ _ _ _ _ _ _ _ _ hv
 219     have vg : GoodEntries16 l2 := by
 220       rw [verEq]
 221       exact (good_append16 _ _).mpr ⟨pg,by simpa [GoodEntries16] using readonly⟩
 222     have sg : GoodEntries16 l3 := by
 223       cases plan with
 224       | none =>
 225         unfold settleTrace at hs
 226         obtain ⟨post,settled,postEq⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
 227         rw [settlement_none] at settled
 228         have equal := Result.ok_injective settled
 229         cases equal
 230         simpa [postEq] using vg
 231       | some plan =>
 232         unfold settleTrace at hs
 233         obtain ⟨post,settled,postEq⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
 234         obtain ⟨ai,bytes,va,da,call,log⟩ := settlement_log solana _ _ [] post _ _ _ plan settled
 235         have safe : SafeIx plan.instruction :=
 236           (prepared_plan_safe (logged solana) _ _ _ _ _ _ _ _ _ _ prepare) plan rfl
 237         rw [postEq,log]
 238         apply (good_append16 _ _).mpr
 239         refine ⟨vg,?_⟩
 240         intro e mem
 241         simp only [List.nil_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
 242         subst e
 243         exact Or.inr ⟨safe,raw_copy_two8 copySuccess _ _ _ _ _ _ _ _ call⟩
 244     unfold terminalWrites write emit at hw
 245     simp only [bind_ok,pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at hw
 246     trace_steps hw
 247     all_goals
 248       have he := Result.ok_injective hw
 249       try casesm* _ × _
 250       cases he
 251       try casesm* Unit
 252       simp_all only [Aeneas.Std.lift,Result.ok.injEq]
 253       subst_vars
 254       apply (good_append16 _ _).mpr
 255       refine ⟨?_,by simp [GoodEntries16]⟩
 256       apply root_shape16 _ _ _ _ (by assumption)
 257       exact (good_append16 _ _).mpr ⟨sg,by simp [GoodEntries16]⟩
 258 
 259 #print axioms good_append16
 260 #print axioms good_pool16
 261 #print axioms root_shape16
 262 #print axioms initialize_writes_shape16
 263 #print axioms checkpoint_writes_shape16
 264 #print axioms deposit_writes_shape16
 265 #print axioms initialize_shape16
 266 #print axioms checkpoint_shape16
 267 #print axioms unsigned_copy_shape16
 268 #print axioms deposit_settlement_shape16
 269 #print axioms deposit_shape16
 270 #print axioms terminal_shape16
 271 end AspisRefine.Pool.VaultCons.Hybrid16
 272 end
```

## AspisVaultRootAccounting16.lean

```lean
   1 import AspisVaultPoolAccounting16
   2 
   3 /-! Round 16 endpoint specialization. ComputedRoot16 stores only emitted
   4 source equations and the unchanged named endpoint contracts, never a balance
   5 or preservation conclusion. EntryOwner remains NAMED PENDING. -/
   6 noncomputable section
   7 namespace AspisRefine.Pool.VaultCons.Hybrid16
   8 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
   9 open Logged28 Combined30 Faithful31 AspisRefine.Pool.VaultConfig
  10 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  11 open AspisRefine.State.Log5
  12 local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  13 
  14 inductive ComputedRoot16 (pool : solana_pubkey.Pubkey) (root : Execution21)
  15     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  16     (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  17     (out : List (Entry processor.SolanaPoolCpiRuntimeV1)) : Prop where
  18   | terminal (slot : U64) (rent : solana_rent.Rent) (runtime after : processor.SolanaPoolCpiRuntimeV1)
  19       (runtimeFaithful31 : AspisContracts.RuntimeFaithful31 solana pool accounts data slot rent runtime u s v w root)
  20       (computed : run solana pool accounts data slot rent runtime [] = .ok ((.Ok (),after),out)) :
  21       ComputedRoot16 pool root u s v w accounts data out
  22   | handler (kind : Write6.HandlerKind) (other : kind ≠ .terminal)
  23       (runtimeFaithfulPool6 : AspisContracts.RuntimeFaithfulPool6 pool accounts data u s v w root)
  24       (computed : processTrace5 pool accounts data [] = .ok (.Ok (),out))
  25       (source : Write6.SourceLog solana pool accounts kind out) :
  26       ComputedRoot16 pool root u s v w accounts data out
  27 
  28 theorem computed_source16
  29     (pool : solana_pubkey.Pubkey) (root : Execution21)
  30     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  31     (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  32     (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  33     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  34     (signedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  35     (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
  36     (evidence : ComputedRoot16 pool root u s v w accounts data out)
  37     (success : root.RootSuccess) :
  38     (∃ kind, Write6.SourceLog solana pool accounts kind out) ∧ GoodEntries16 out ∧
  39       root.post = fold u s v w root.pre out := by
  40   cases evidence with
  41   | terminal slot rent runtime after faithful computed =>
  42     exact ⟨⟨.terminal,.terminal data slot rent runtime after out computed⟩,
  43       terminal_shape16 metas signedCopy pool accounts data slot rent runtime after out computed,
  44       faithful success after out computed⟩
  45   | handler kind other faithful computed source =>
  46     refine ⟨⟨kind,source⟩,?_,faithful success out computed⟩
  47     cases source with
  48     | «initialize» d rent r after log h => exact initialize_shape16 solana _ _ _ _ _ _ _ h
  49     | checkpoint d rent r after log h => exact checkpoint_shape16 solana _ _ _ _ _ _ _ h
  50     | deposit d rent r after log h => exact deposit_shape16 unsignedCopy _ _ _ _ _ _ _ h
  51     | terminal => exact False.elim (other rfl)
  52 
  53 /-- (A): the root's D/W equation follows from the adopted endpoint and its
  54 actual computed source log. All WRITE exclusions are proved from source;
  55 primitive custody/liveness and amount states are threaded by the fold proof.
  56 No raw child translation or RuntimeCpiExact13 is an input. -/
  57 theorem pool_root_accounting16
  58     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  59     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  60     (arithmetic : PoolArithmetic16 token u s) (init : ExistingInit16 u s)
  61     (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  62     (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  63     (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
  64     (readonly : Readonly16 v) (builders : SystemBuilders12)
  65     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  66     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  67     (signedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  68     (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
  69     (root : Execution21) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  70     (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  71     (initialization : Initial11 token mint pda initial)
  72     (entry : custodyConfigurationBytes (root.pre key) = custodyConfigurationBytes initial)
  73     (live : Live11 (root.pre key))
  74     (systemId : solana_sdk_ids.system_program.id = .ok system)
  75     (poolDistinct : pool ≠ token) (systemDistinct : system ≠ token)
  76     (entryOwner : Primitive3.EntryOwner accounts root)
  77     (computed : ComputedRoot16 pool root u s v w accounts data out)
  78     (success : root.RootSuccess)
  79     (domain : PoolDomain16 u s v w token key root.pre out) :
  80     ledgerValue3 (root.post key) + debits16 pool token key (computedReceipts16 pool out) =
  81       ledgerValue3 (root.pre key) + deposits16 pool token key (computedReceipts16 pool out) ∧
  82     credits16 pool token key (computedReceipts16 pool out) = 0 := by
  83   obtain ⟨⟨kind,source⟩,shape,endpoint⟩ := computed_source16 pool root u s v w accounts data out
  84     metas signedCopy unsignedCopy computed success
  85   have excluded a lo hi bytes ans (mem : Entry.WRITE a lo hi bytes ans ∈ out) : a.key ≠ key :=
  86     Write6.every_write_ne_vault eqRow solana pool system token key accounts kind out systemId source root entryOwner
  87       ((congrArg Prod.fst entry).trans initialization.1) poolDistinct systemDistinct a lo hi bytes ans mem
  88   have result := pool_fold_accounting16 u s v w pool token mint pda key arithmetic init spl foreign writeFrame readonly
  89     builders initial initialization root.pre out entry live shape domain excluded
  90   rw [endpoint]
  91   exact result.2.2
  92 
  93 #print axioms computed_source16
  94 #print axioms pool_root_accounting16
  95 end AspisRefine.Pool.VaultCons.Hybrid16
  96 end
```

## AspisVaultTransactionAccounting16.lean

```lean
   1 import AspisVaultRootAccounting16
   2 
   3 /-! Round 16, ONE hybrid deliverable. Per-root and per-committed-transaction
   4 amount accounting, with actual physical amount observations and no truncated
   5 subtraction. Broader composition/composed conservation, deployment, Frozen
   6 coverage, NULLIFIER and double-spend are outside this statement. -/
   7 noncomputable section
   8 namespace AspisRefine.Pool.VaultCons.Hybrid16
   9 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  10 open Logged28 Combined30 Faithful31 AspisRefine.Pool.VaultConfig
  11 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  12 open AspisRefine.Pool.VaultConfig.Sequence13 Trace6
  13 attribute [local instance] Classical.propDecidable
  14 
  15 /-- Operational amount evidence, indexed by the EXACT root receipt list.
  16 All source, raw-tree, endpoint and primitive contracts remain explicit.
  17 No constructor carries an amount, balance or custody-invariant conclusion. -/
  18 inductive AmountEvidence16 (pool system token mint pda key : solana_pubkey.Pubkey)
  19     (initial : account_write.AccountCopyV1) (root : Execution21) : List Receipt1 → Prop where
  20   | pool
  21       (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  22       (arithmetic : PoolArithmetic16 token u s) (init : ExistingInit16 u s)
  23       (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  24       (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  25       (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
  26       (readonly : Readonly16 v) (builders : SystemBuilders12)
  27       (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  28       (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  29       (signedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  30       (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
  31       (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  32       (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  33       (systemId : solana_sdk_ids.system_program.id = .ok system)
  34       (poolDistinct : pool ≠ token) (systemDistinct : system ≠ token)
  35       (entryOwner : Primitive3.EntryOwner accounts root)
  36       (computed : ComputedRoot16 pool root u s v w accounts data out)
  37       (domain : PoolDomain16 u s v w token key root.pre out) :
  38       AmountEvidence16 pool system token mint pda key initial root (computedReceipts16 pool out)
  39   | nonPool
  40       (writes : Writes6) (exec : Exec6) (validator : Execution21)
  41       (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator root)
  42       (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
  43       (domain : AmountDomain6 token key root)
  44       (current : solana_pubkey.Pubkey) (foreign : current ≠ token)
  45       (rules : RawRules16 pool token pda initial current [] root) :
  46       AmountEvidence16 pool system token mint pda key initial root (scopedReceipts16 token [] root)
  47 
  48 /-- A live custody-equal image has the complete legacy length. In particular,
  49 the final theorem never turns deletion into a surviving zero amount. -/
  50 theorem custody_amount16 (token mint pda : solana_pubkey.Pubkey)
  51     (initial b : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
  52     (entry : custodyConfigurationBytes b = custodyConfigurationBytes initial) (live : Live11 b) :
  53     vaultAmount1 b = some (ledgerValue3 b) := by
  54   obtain ⟨parsed,parse,rest⟩ := initialization.2.2
  55   have initialSize := token_parse_length _ _ parse
  56   have size := live_size13 b live
  57   have lengths := congrArg (fun x => x.2.length) entry
  58   simp only [custodyConfigurationBytes,List.length_append,List.length_take,List.length_drop,initialSize] at lengths
  59   have full : b.copied_data.deref.val.length = 165 := by omega
  60   simp only [ledgerValue3,vaultAmount1,full,ite_true,Option.getD_some]
  61 
  62 /-- (B), stated directly on physical amount observations. U is the computed
  63 nonnegative sum of external transfer/MintTo credits; it is not an endpoint
  64 residual. This is the ordinary-authority / Initialized G1 domain, with the
  65 named pending nested outcome row inside RawRules16. -/
  66 theorem nonPool_physical_amount16 (writes : Writes6) (exec : Exec6)
  67     (pool token mint pda key : solana_pubkey.Pubkey)
  68     (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
  69     (canonical : Canonical11 pool pda)
  70     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
  71     (e : Execution21) (valid : Raw6 writes exec e) (domain : AmountDomain6 token key e)
  72     (current : solana_pubkey.Pubkey) (foreign : current ≠ token)
  73     (rules : RawRules16 pool token pda initial current [] e)
  74     (entry : custodyConfigurationBytes (e.pre key) = custodyConfigurationBytes initial)
  75     (live : Live11 (e.pre key)) :
  76     ∃ a b, vaultAmount1 (e.pre key) = some a ∧ vaultAmount1 (e.post key) = some b ∧
  77       b = a + credits16 pool token key (scopedReceipts16 token [] e) ∧
  78       0 ≤ credits16 pool token key (scopedReceipts16 token [] e) ∧
  79       ∀ r ∈ scopedReceipts16 token [] e, ∃ op, instructionOp3 r = some op ∧
  80         unmatchedDebit4 pool key r op = 0 := by
  81   have result := nonPool_accounting16 writes exec pool token pda key initial initialization.1
  82     ⟨mint,initialization⟩ canonical spl e valid domain current [] rules foreign (by simp) entry live
  83   exact ⟨ledgerValue3 (e.pre key),ledgerValue3 (e.post key),
  84     custody_amount16 token mint pda initial _ initialization entry live,
  85     custody_amount16 token mint pda initial _ initialization result.1 result.2.1,
  86     result.2.2.1,Nat.zero_le _,fun r mem => (result.2.2.2 r mem).2.2⟩
  87 
  88 /-- The sum notation is definitionally the existing round-4 accounting, not
  89 a new choice of D/W/U or a residual endpoint ledger. -/
  90 theorem totals_eq16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) :
  91     totals4 pool token key rs =
  92       (deposits16 pool token key rs,debits16 pool token key rs,credits16 pool token key rs) := by
  93   have aux (rs : List Receipt1) (acc : Nat × Nat × Nat) :
  94       rs.foldl (fun a r => let b := contribution4 pool token key r
  95         (a.1 + b.1,a.2.1 + b.2.1,a.2.2 + b.2.2)) acc =
  96       (acc.1 + deposits16 pool token key rs,acc.2.1 + debits16 pool token key rs,
  97         acc.2.2 + credits16 pool token key rs) := by
  98     induction rs generalizing acc with
  99     | nil => simp [deposits16,debits16,credits16]
 100     | cons r rs ih =>
 101       simp only [List.foldl_cons,ih]
 102       simp [deposits16,debits16,credits16,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
 103   simpa only [totals4,Nat.zero_add] using aux rs (0,0,0)
 104 
 105 theorem zero_dw16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1)
 106     (zero : ∀ r ∈ rs, (contribution4 pool token key r).1 = 0 ∧
 107       (contribution4 pool token key r).2.1 = 0) :
 108     deposits16 pool token key rs = 0 ∧ debits16 pool token key rs = 0 := by
 109   induction rs with
 110   | nil => exact ⟨rfl,rfl⟩
 111   | cons r rs ih =>
 112     have one := zero r List.mem_cons_self
 113     have rest := ih (fun r mem => zero r (List.mem_cons_of_mem _ mem))
 114     constructor
 115     · change (contribution4 pool token key r).1 + deposits16 pool token key rs = 0
 116       omega
 117     · change (contribution4 pool token key r).2.1 + debits16 pool token key rs = 0
 118       omega
 119 
 120 /-- Both root cases, with CONFIG supplying the initial domain and deriving
 121 the successor custody/live facts. (A) uses the computed endpoint, (B) the
 122 nested effective cut. Every hypothesis is operational or a named adopted /
 123 pending primitive row; no amount equation is an input. -/
 124 theorem root_accounting16
 125     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 126     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 127     (r : ObservedRoot13) (rs : List Receipt1)
 128     (source : Root13 pool token mint pda key initial r.1 r.2) (success : r.1.RootSuccess)
 129     (evidence : AmountEvidence16 pool system token mint pda key initial r.1 rs)
 130     (entry : custodyConfigurationBytes (r.1.pre key) = custodyConfigurationBytes initial)
 131     (live : Live11 (r.1.pre key)) :
 132     custodyConfigurationBytes (r.1.post key) = custodyConfigurationBytes initial ∧
 133     Live11 (r.1.post key) ∧ Balance4 pool token key r.1.pre r.1.post rs := by
 134   have config := root_split13 pool token mint pda key initial initialization canonical r.1 r.2 source success entry live
 135   refine ⟨config.1,config.2.1,ledgerValue3 (r.1.pre key),ledgerValue3 (r.1.post key),
 136     custody_amount16 token mint pda initial _ initialization entry live,
 137     custody_amount16 token mint pda initial _ initialization config.1 config.2.1,?_⟩
 138   rw [totals_eq16]
 139   cases evidence with
 140   | pool u s v w arithmetic init spl foreign writeFrame readonly builders eqRow metas signedCopy unsignedCopy accounts data out systemId poolDistinct systemDistinct entryOwner computed domain =>
 141     obtain ⟨equation,zero⟩ := pool_root_accounting16 u s v w pool system token mint pda key initial
 142       arithmetic init spl foreign writeFrame readonly builders eqRow metas signedCopy unsignedCopy r.1 accounts data out
 143       initialization entry live systemId poolDistinct systemDistinct entryOwner computed success domain
 144     simp only at *
 145     omega
 146   | nonPool writes exec validator complete spl domain current foreign rules =>
 147     have result := nonPool_accounting16 writes exec pool token pda key initial initialization.1 ⟨mint,initialization⟩ canonical
 148       spl r.1 (complete.1.symm ▸ complete.2) domain current [] rules foreign (by simp) entry live
 149     have zero := zero_dw16 pool token key _ (fun r mem => ⟨(result.2.2.2 r mem).1,(result.2.2.2 r mem).2.1⟩)
 150     simp only at *
 151     omega
 152 
 153 /-- Arithmetic projection of the existing Balance4 witnesses. -/
 154 theorem balance_equation16 (pool token key : solana_pubkey.Pubkey)
 155     (b a : PhysicalAccountState) (rs : List Receipt1) (h : Balance4 pool token key b a rs) :
 156     ledgerValue3 (a key) + debits16 pool token key rs =
 157       ledgerValue3 (b key) + deposits16 pool token key rs + credits16 pool token key rs := by
 158   obtain ⟨x,y,before,after,equation⟩ := h
 159   rw [totals_eq16] at equation
 160   simpa only [ledgerValue3,before,after,Option.getD_some] using equation
 161 
 162 /-- Ordered root induction, including empty transactions and repeated keys. -/
 163 theorem roots_accounting16
 164     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 165     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 166     (roots : List ObservedRoot13) (rss : List (List Receipt1))
 167     (source : ∀ r ∈ roots, Root13 pool token mint pda key initial r.1 r.2 ∧ r.1.RootSuccess)
 168     (evidence : List.Forall₂ (fun r rs => AmountEvidence16 pool system token mint pda key initial r.1 rs) roots rss)
 169     (b a : PhysicalAccountState) (thread : Thread21 (roots.map Prod.fst) b a)
 170     (entry : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial) (live : Live11 (b key)) :
 171     custodyConfigurationBytes (a key) = custodyConfigurationBytes initial ∧ Live11 (a key) ∧
 172     List.Forall₂ (fun r rs => Balance4 pool token key r.1.pre r.1.post rs) roots rss ∧
 173     ledgerValue3 (a key) + debits16 pool token key rss.flatten =
 174       ledgerValue3 (b key) + deposits16 pool token key rss.flatten + credits16 pool token key rss.flatten := by
 175   induction evidence generalizing b a with
 176   | nil =>
 177     cases thread
 178     exact ⟨entry,live,.nil,by simp [debits16,deposits16,credits16]⟩
 179   | @cons r rs roots rss one tail ih =>
 180     cases thread with
 181     | cons _ _ _ _ first rest =>
 182       have thisSource := source r List.mem_cons_self
 183       have result := root_accounting16 pool system token mint pda key initial initialization canonical r rs thisSource.1 thisSource.2 one
 184         (by rw [first]; exact entry) (by rw [first]; exact live)
 185       have later := ih (fun r mem => source r (List.mem_cons_of_mem _ mem)) r.1.post a rest result.1 result.2.1
 186       refine ⟨later.1,later.2.1,.cons result.2.2 later.2.2.1,?_⟩
 187       have equation := balance_equation16 pool token key _ _ rs result.2.2
 188       have begin := congrArg (fun st => ledgerValue3 (st key)) first
 189       simp only [List.flatten_cons,debits16,deposits16,credits16,List.map_append,List.sum_append] at *
 190       omega
 191 
 192 /-- Complete amount evidence is positional, just like CONFIG's observations. -/
 193 def TransactionEvidence16 (pool system token mint pda key : solana_pubkey.Pubkey)
 194     (initial : account_write.AccountCopyV1) (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
 195   List.Forall₂ (fun r rs => AmountEvidence16 pool system token mint pda key initial r.1 rs) t.2 rss
 196 
 197 /-- Transaction preprocessing changes no selected Token data. This is the
 198 raw owner/data preprocess13 contract, not before=entry or a balance premise. -/
 199 theorem preprocessing_amount16 (system token key : solana_pubkey.Pubkey) (t : Transaction21)
 200     (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t)
 201     (distinct : token ≠ system) (owner : (t.before key).copied_owner = token) :
 202     ledgerValue3 (t.entry key) = ledgerValue3 (t.before key) := by
 203   obtain ⟨sameOwner,bytes | nonce⟩ := preprocess.2 key
 204   · exact data_ledger16 _ _ (Prod.ext sameOwner bytes)
 205   · exact False.elim (distinct (owner.symm.trans nonce))
 206 
 207 /-- One actual committed transaction: raw observations at both endpoints,
 208 root balances, and A_post + W = A_pre + D + U without truncated subtraction. -/
 209 theorem committed_transaction16
 210     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 211     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 212     (distinct : token ≠ system) (t : ObservedTransaction13) (rss : List (List Receipt1))
 213     (source : CommittedTrace13 pool system token mint pda key initial t)
 214     (evidence : TransactionEvidence16 pool system token mint pda key initial t rss)
 215     (entry : custodyConfigurationBytes (t.1.before key) = custodyConfigurationBytes initial)
 216     (live : Live11 (t.1.before key)) :
 217     custodyConfigurationBytes (t.1.after key) = custodyConfigurationBytes initial ∧ Live11 (t.1.after key) ∧
 218     List.Forall₂ (fun r rs => Balance4 pool token key r.1.pre r.1.post rs) t.2 rss ∧
 219     Balance4 pool token key t.1.before t.1.after rss.flatten := by
 220   obtain ⟨committed,roots,thread,rootSource,preprocess⟩ := source
 221   have owner : (t.1.before key).copied_owner = token := (congrArg Prod.fst entry).trans initialization.1
 222   have pre := preprocessing_split13 system token key t.1 preprocess distinct owner
 223   have preAmount := preprocessing_amount16 system token key t.1 preprocess distinct owner
 224   have preLive : Live11 (t.1.entry key) := by unfold Live11; rw [pre.2]; exact live
 225   rw [roots] at thread
 226   have result := roots_accounting16 pool system token mint pda key initial initialization canonical t.2 rss rootSource evidence
 227     t.1.entry t.1.tentative thread (pre.1.trans entry) preLive
 228   have endpoint : t.1.after = t.1.tentative := by simp [Transaction21.after,committed]
 229   rw [← endpoint] at result
 230   refine ⟨result.1,result.2.1,result.2.2.1,ledgerValue3 (t.1.before key),ledgerValue3 (t.1.after key),
 231     custody_amount16 token mint pda initial _ initialization entry live,
 232     custody_amount16 token mint pda initial _ initialization result.1 result.2.1,?_⟩
 233   rw [totals_eq16]
 234   rw [preAmount] at result
 235   exact result.2.2.2
 236 
 237 theorem accounting_transactions16
 238     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 239     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 240     (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
 241     (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
 242     (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
 243     (b a : PhysicalAccountState) (thread : Transactions13 ts b a)
 244     (entry : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial) (live : Live11 (b key)) :
 245     transactionBalances4 pool token key ts observations := by
 246   induction evidence generalizing b a with
 247   | nil => trivial
 248   | @cons t rss ts observations one tail ih =>
 249     obtain ⟨first,rest⟩ := thread
 250     have result := committed_transaction16 pool system token mint pda key initial initialization canonical distinct t rss
 251       (source t List.mem_cons_self) one (by rw [first]; exact entry) (by rw [first]; exact live)
 252     refine ⟨?_,result.2.2.1,result.2.2.2,?_⟩
 253     · exact List.Forall₂.length_eq one |>.symm
 254     · exact ih (fun t mem => source t (List.mem_cons_of_mem _ mem)) t.1.after a rest result.1 result.2.1
 255 
 256 /-- Principal round-16 theorem: CONFIG's accepted finite committed sequence
 257 supplies custody at every boundary; each positional transaction now has its
 258 own exact D/W/U equation and each root its hybrid balance. This adds no
 259 aggregate security/composition or deployment claim. -/
 260 theorem per_committed_transaction16
 261     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 262     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 263     (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
 264     (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
 265     (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
 266     (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
 267     (postInitialization : before key = initial) :
 268     (∀ t ∈ ts, TransactionResult13 token mint key initial t) ∧
 269     transactionBalances4 pool token key ts observations := by
 270   have config := committed_sequence13 pool system token mint pda key initial initialization canonical distinct
 271     ts source before after thread postInitialization
 272   exact ⟨config.2.2.2,accounting_transactions16 pool system token mint pda key initial initialization canonical distinct
 273     ts observations source evidence before after thread (by rw [postInitialization])
 274     (by rw [postInitialization]; exact initial_live13 token mint pda initial initialization)⟩
 275 
 276 set_option pp.fullNames true
 277 set_option pp.piBinderNames true
 278 #check @per_committed_transaction16
 279 #print axioms nonPool_physical_amount16
 280 #print axioms custody_amount16
 281 #print axioms totals_eq16
 282 #print axioms zero_dw16
 283 #print axioms root_accounting16
 284 #print axioms balance_equation16
 285 #print axioms roots_accounting16
 286 #print axioms preprocessing_amount16
 287 #print axioms committed_transaction16
 288 #print axioms accounting_transactions16
 289 #print axioms per_committed_transaction16
 290 end AspisRefine.Pool.VaultCons.Hybrid16
 291 end
```

## RUNTIME_CUSTODY21_rawForeignWrite16.lean

```lean
   1 import AspisVaultNonPoolAccounting16
   2 /-! Canonical round-16 trust-row entry point. The Prop definition lives in the
   3 AspisX2 section of AspisVaultNonPoolAccounting16.lean, following the established
   4 X21 layout for read-only contracts namespace overlays. This is a projection
   5 of the existing named adopted row, not a new adoption or physical instance.
   6 The projection concerns DATA only; NAMED PENDING RuntimeOwnerChange8 is
   7 separate in RawRules16. See VAULT-CONS-ROUND16-RECORD.md for the full domain and source justification. -/
   8 #print AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16
   9 #print axioms AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16
```

## RUNTIME_CUSTODY21_rawOrigin16.lean

```lean
   1 import AspisVaultNonPoolAccounting16
   2 /-! Canonical round-16 trust-row entry point. The Prop definition lives in the
   3 AspisX2 section of AspisVaultNonPoolAccounting16.lean, following the established
   4 X21 layout for read-only contracts namespace overlays. This is a projection
   5 of the existing named adopted row, not a new adoption or physical instance.
   6 See VAULT-CONS-ROUND16-RECORD.md for the full domain and source justification. -/
   7 #print AspisContracts.RUNTIME_CUSTODY21.rawOrigin16
   8 #print axioms AspisContracts.RUNTIME_CUSTODY21.rawOrigin16
```

## RuntimeCpi_S2TrustedSdkBorrow_unsignedCopySuccess16.lean

```lean
   1 import AspisVaultPoolSource16
   2 /-! Canonical round-16 trust-row entry point. The Prop definition lives in the
   3 AspisX2 section of AspisVaultPoolSource16.lean, following the established
   4 X21 layout for read-only contracts namespace overlays. This is a projection
   5 of the existing named adopted row, not a new adoption or physical instance.
   6 See VAULT-CONS-ROUND16-RECORD.md for the full domain and source justification. -/
   7 #print AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16
   8 #print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16
```

## RuntimeCpi_readonly16.lean

```lean
   1 import AspisVaultPoolArithmetic16
   2 /-! Canonical round-16 trust-row entry point. The Prop definition lives in the
   3 AspisX2 section of AspisVaultPoolArithmetic16.lean, following the established
   4 X21 layout for read-only contracts namespace overlays. This is a projection
   5 of the existing named adopted row, not a new adoption or physical instance.
   6 See VAULT-CONS-ROUND16-RECORD.md for the full domain and source justification. -/
   7 #print AspisContracts.RuntimeCpi.readonly16
   8 #print axioms AspisContracts.RuntimeCpi.readonly16
```

## SPL_LEGACY_EXEC21_existingInit16.lean

```lean
   1 import AspisVaultPoolArithmetic16
   2 /-! Canonical round-16 trust-row entry point. The Prop definition lives in the
   3 AspisX2 section of AspisVaultPoolArithmetic16.lean, following the established
   4 X21 layout for read-only contracts namespace overlays. This is a projection
   5 of the existing named adopted row, not a new adoption or physical instance.
   6 See VAULT-CONS-ROUND16-RECORD.md for the full domain and source justification. -/
   7 #print AspisContracts.SPL_LEGACY_EXEC21.existingInit16
   8 #print axioms AspisContracts.SPL_LEGACY_EXEC21.existingInit16
```

## SPL_LEGACY_EXEC21_poolArithmetic16.lean

```lean
   1 import AspisVaultPoolArithmetic16
   2 /-! Canonical round-16 trust-row entry point. The Prop definition lives in the
   3 AspisX2 section of AspisVaultPoolArithmetic16.lean, following the established
   4 X21 layout for read-only contracts namespace overlays. This is a projection
   5 of the existing named adopted row, not a new adoption or physical instance.
   6 See VAULT-CONS-ROUND16-RECORD.md for the full domain and source justification. -/
   7 #print AspisContracts.SPL_LEGACY_EXEC21.poolArithmetic16
   8 #print axioms AspisContracts.SPL_LEGACY_EXEC21.poolArithmetic16
```

## SPL_LEGACY_EXEC21_rawAuthority16.lean

```lean
   1 import AspisVaultNonPoolAccounting16
   2 /-! Canonical round-16 trust-row entry point. The Prop definition lives in the
   3 AspisX2 section of AspisVaultNonPoolAccounting16.lean, following the established
   4 X21 layout for read-only contracts namespace overlays. This is a projection
   5 of the existing named adopted row, not a new adoption or physical instance.
   6 See VAULT-CONS-ROUND16-RECORD.md for the full domain and source justification. -/
   7 #print AspisContracts.SPL_LEGACY_EXEC21.rawAuthority16
   8 #print axioms AspisContracts.SPL_LEGACY_EXEC21.rawAuthority16
```

## SPL_LEGACY_EXEC21_rawCustody16.lean

```lean
   1 import AspisVaultNonPoolAccounting16
   2 /-! Canonical round-16 trust-row entry point. The Prop definition lives in the
   3 AspisX2 section of AspisVaultNonPoolAccounting16.lean, following the established
   4 X21 layout for read-only contracts namespace overlays. This is a projection
   5 of the existing named adopted row, not a new adoption or physical instance.
   6 See VAULT-CONS-ROUND16-RECORD.md for the full domain and source justification. -/
   7 #print AspisContracts.SPL_LEGACY_EXEC21.rawCustody16
   8 #print axioms AspisContracts.SPL_LEGACY_EXEC21.rawCustody16
```

## VAULT-CONS-r16-arithmetic-04

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
b93a6356d692a7fdcf145e70208acd80ccb2a4ffb4acacbdcdabed76fa1bc28c  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolArithmetic16.lean
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolArithmetic16.lean:119:8: warning: Unused tactic linter: `contradiction` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolArithmetic16.lean:119:8: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolArithmetic16.lean:139:81: warning: Unused tactic linter: `<;>` can be replaced with `;`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolArithmetic16.lean:139:81: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'AspisRefine.Pool.VaultCons.Hybrid16.call_rawEffect16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_program.program.invoke,
 solana_program.program.invoke_signed]
'AspisRefine.Pool.VaultCons.Hybrid16.allowed_op16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultCons.Hybrid16.pool_ledger16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultCons.Hybrid16.noTransfer_step16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer]

```

## VAULT-CONS-r16-facade-RUNTIME_CUSTODY21_rawForeignWrite16-02

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
e1bb405a8b1de28ec3fe4053ce6cbc73422449da27603911a9ad930df2786963  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/contracts/RUNTIME_CUSTODY21_rawForeignWrite16.lean
def AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16 : solana_pubkey.Pubkey →
  solana_pubkey.Pubkey → AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Prop :=
fun current token b a =>
  ∀ (key : solana_pubkey.Pubkey),
    (b key).copied_owner = token → current ≠ token → (a key).copied_data = (b key).copied_data
'AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16' depends on axioms: [propext, solana_pubkey.Pubkey]

```

## VAULT-CONS-r16-facade-RUNTIME_CUSTODY21_rawOrigin16-02

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
bd0c1dd6e15e119d5d9a93e0f2296c3f55361e732650cc366ef3e8cbc47247f6  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/contracts/RUNTIME_CUSTODY21_rawOrigin16.lean
def AspisContracts.RUNTIME_CUSTODY21.rawOrigin16 : solana_pubkey.Pubkey →
  solana_pubkey.Pubkey → List solana_pubkey.Pubkey → List solana_pubkey.Pubkey → Prop :=
fun pool pda ancestors signers => pda ∈ signers → pool ∈ ancestors
'AspisContracts.RUNTIME_CUSTODY21.rawOrigin16' depends on axioms: [solana_pubkey.Pubkey]

```

## VAULT-CONS-r16-facade-RuntimeCpi_S2TrustedSdkBorrow_unsignedCopySuccess16-01

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
6347cfc8419173df16ff5e29d3420f748bec55f700fe89ebfd8e105c6ae5bfcc  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/contracts/RuntimeCpi_S2TrustedSdkBorrow_unsignedCopySuccess16.lean
def AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16 : Prop :=
∀ (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (first second : Aeneas.Std.Usize)
  (copies : AspisX2.account_write.AccountCopyV1 × AspisX2.account_write.AccountCopyV1),
  AspisX2.account_write.invoke_copy_two_v1 ix infos first second =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok copies) →
    AspisX2.solana_program.program.invoke ix infos = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke]

```

## VAULT-CONS-r16-facade-RuntimeCpi_readonly16-02

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
896ea81fa1fd2ff6b14751f45f6ed20e7445bc807477afc350c70aeb4ac07912  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/contracts/RuntimeCpi_readonly16.lean
def AspisContracts.RuntimeCpi.readonly16 : AspisX2.InvocationPostState → Prop :=
fun v =>
  ∀ (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
    (b : AspisX2.PhysicalAccountState) (key : solana_pubkey.Pubkey),
    ¬AspisX2.instructionWritable ix key → v ix infos b key = b key
'AspisContracts.RuntimeCpi.readonly16' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]

```

## VAULT-CONS-r16-facade-SPL_LEGACY_EXEC21_existingInit16-02

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
d0de484ed3b60a5e00ed1f4ef5ec7c7d8c93bc2d51ea5043a369628f2c9b5ea7  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/contracts/SPL_LEGACY_EXEC21_existingInit16.lean
def AspisContracts.SPL_LEGACY_EXEC21.existingInit16 : AspisX2.InvocationPostState →
  AspisX2.SignedInvocationPostState → Prop :=
fun u s =>
  ∀ (token mint pda : solana_pubkey.Pubkey) (initial : AspisX2.account_write.AccountCopyV1),
    AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial →
      ∀ (ix : AspisX2.solana_instruction.Instruction) (b : AspisX2.PhysicalAccountState) (key : solana_pubkey.Pubkey),
        ix.program_id = token →
          (↑ix.data.slice).head? = some 18#u8 →
            AspisRefine.Pool.VaultConfig.Split11.Live11 (b key) →
              AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (b key) =
                  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial →
                (∀ (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
                    AspisX2.systemConfig5 (u ix infos b key) = AspisX2.systemConfig5 (b key)) ∧
                  ∀ (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
                    (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))),
                    AspisX2.systemConfig5 (s ix infos seeds b key) = AspisX2.systemConfig5 (b key)
'AspisContracts.SPL_LEGACY_EXEC21.existingInit16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array]

```

## VAULT-CONS-r16-facade-SPL_LEGACY_EXEC21_poolArithmetic16-02

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
3b8281d3cee7deab4ea8b647b2da836cd5f41964a3c0d1621f0a3b8bffb7eff9  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/contracts/SPL_LEGACY_EXEC21_poolArithmetic16.lean
def AspisContracts.SPL_LEGACY_EXEC21.poolArithmetic16 : solana_pubkey.Pubkey →
  AspisX2.InvocationPostState → AspisX2.SignedInvocationPostState → Prop :=
fun token u s =>
  (∀ (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
      AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 (AspisRefine.Pool.VaultCons.Hybrid16.unsignedExec16 u infos)
        token) ∧
    ∀ (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
      (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))),
      AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 (AspisRefine.Pool.VaultCons.Hybrid16.signedExec16 s infos seeds)
        token
'AspisContracts.SPL_LEGACY_EXEC21.poolArithmetic16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed]

```

## VAULT-CONS-r16-facade-SPL_LEGACY_EXEC21_rawAuthority16-02

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
6235096fababd81f38b71668206e68f5445b017a6474f25b82cc0ed72901a2e8  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/contracts/SPL_LEGACY_EXEC21_rawAuthority16.lean
def AspisContracts.SPL_LEGACY_EXEC21.rawAuthority16 : solana_pubkey.Pubkey →
  solana_pubkey.Pubkey →
    solana_pubkey.Pubkey →
      AspisX2.account_write.AccountCopyV1 →
        AspisX2.solana_instruction.Instruction →
          List solana_pubkey.Pubkey → AspisX2.PhysicalAccountState → Bool → Prop :=
fun pool token pda initial ix signers b success =>
  AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda →
    (∃ mint, AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial) →
      ∀ (key : solana_pubkey.Pubkey) (ancestors : List solana_pubkey.Pubkey)
        (op : AspisRefine.Pool.VaultCons.AmountOp3),
        ix.program_id = token →
          success = true →
            AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (b key) =
                AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial →
              AspisRefine.Pool.VaultCons.Hybrid16.OrdinaryAuthority16 token pda b →
                AspisRefine.Pool.VaultCons.NonNative3 token (b key) →
                  AspisRefine.Pool.VaultCons.instructionOp3 (ix, ancestors) = some op →
                    0 < (AspisRefine.Pool.VaultCons.movement3 key op).2 → pda ∈ signers
'AspisContracts.SPL_LEGACY_EXEC21.rawAuthority16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref]

```

## VAULT-CONS-r16-facade-SPL_LEGACY_EXEC21_rawCustody16-02

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
95efc97c376f9cdf68af9ba5df7d77a8b2332b32ee7d6989237d307ba7db96f2  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/contracts/SPL_LEGACY_EXEC21_rawCustody16.lean
def AspisContracts.SPL_LEGACY_EXEC21.rawCustody16 : solana_pubkey.Pubkey →
  solana_pubkey.Pubkey →
    solana_pubkey.Pubkey →
      AspisX2.account_write.AccountCopyV1 →
        AspisX2.solana_instruction.Instruction →
          List solana_pubkey.Pubkey → AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Bool → Prop :=
fun pool token pda initial ix signers b a success =>
  AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda →
    (∃ mint, AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial) →
      ∀ (key : solana_pubkey.Pubkey),
        ix.program_id = token →
          success = true →
            AspisRefine.Pool.VaultConfig.Split11.Live11 (b key) →
              AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (b key) =
                  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial →
                AspisRefine.Pool.VaultCons.Hybrid16.OrdinaryAuthority16 token pda b →
                  AspisRefine.Pool.VaultConfig.Split11.PackedEffect11 (b key) (a key) ∧
                      AspisRefine.Pool.VaultConfig.Split11.Live11 (a key) ∨
                    pda ∈ signers
'AspisContracts.SPL_LEGACY_EXEC21.rawCustody16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref]

```

## VAULT-CONS-r16-fold-05

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
fa589b567246ecf15f16e36ee34554db3e07e5cd4ef685498424ec831d50455a  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolAccounting16.lean
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolAccounting16.lean:126:87: warning: This simp argument is unused:
  fold

Hint: Omit it from the simp argument list.
  [apply] simp [computedReceipts16, debits16, deposits16]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolAccounting16.lean:131:85: warning: This simp argument is unused:
  fold

Hint: Omit it from the simp argument list.
  [apply] simp [computedReceipts16, debits16, deposits16]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'AspisRefine.Pool.VaultCons.Hybrid16.noTransfer_contribution16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_pubkey.Pubkey.from_str_const,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer]
'AspisRefine.Pool.VaultCons.Hybrid16.data_ledger16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultCons.Hybrid16.pool_fold_accounting16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer]

```

## VAULT-CONS-r16-nonpool-05

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
9acb3e2f123034dba29d3af662c866a2620e21ef35863cb33206eb49672475de  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNonPoolAccounting16.lean
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNonPoolAccounting16.lean:139:74: warning: Unused tactic linter: `<;>` can be replaced with `;`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNonPoolAccounting16.lean:141:74: warning: Unused tactic linter: `<;>` can be replaced with `;`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNonPoolAccounting16.lean:139:74: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNonPoolAccounting16.lean:141:74: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNonPoolAccounting16.lean:235:81: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
'AspisRefine.Pool.VaultCons.Hybrid16.unsigned_ledger16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultCons.Hybrid16.nonPool_accounting16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_for_return_data_v1,
 account_write.invoke_signed_copy_owner_and_account_v1,
 account_write.invoke_signed_copy_two_v1,
 account_write.invoke_signed_copy_v1,
 account_write.write_account_data_v1,
 processor.runtime_stack_height_v1,
 solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_hash.Hash.to_bytes,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_program.program.set_return_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.create_with_seed,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 Slice.Insts.CoreCmpPartialEqArray.eq,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.array.Array.each_ref,
 core.array.Array.map,
 core.bool.Bool.then_some,
 core.option.Option.as_ref,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.slice.Slice.chunks,
 core.slice.iter.Chunks,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]

```

## VAULT-CONS-r16-root-03

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
5045d5c1a04ad6a565423dc3bf1e21a26c7bdc03e01e8b19dafd2666818c52c9  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultRootAccounting16.lean
'AspisRefine.Pool.VaultCons.Hybrid16.computed_source16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_for_return_data_v1,
 account_write.invoke_signed_copy_owner_and_account_v1,
 account_write.invoke_signed_copy_two_v1,
 account_write.invoke_signed_copy_v1,
 account_write.write_account_data_v1,
 processor.runtime_stack_height_v1,
 solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_hash.Hash.to_bytes,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_program.program.set_return_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.create_with_seed,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 Slice.Insts.CoreCmpPartialEqArray.eq,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.array.Array.each_ref,
 core.array.Array.map,
 core.bool.Bool.then_some,
 core.option.Option.as_ref,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.slice.Slice.chunks,
 core.slice.iter.Chunks,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultCons.Hybrid16.pool_root_accounting16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_for_return_data_v1,
 account_write.invoke_signed_copy_owner_and_account_v1,
 account_write.invoke_signed_copy_two_v1,
 account_write.invoke_signed_copy_v1,
 account_write.write_account_data_v1,
 processor.runtime_stack_height_v1,
 solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_hash.Hash.to_bytes,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_program.program.set_return_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.create_with_seed,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 Slice.Insts.CoreCmpPartialEqArray.eq,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.array.Array.each_ref,
 core.array.Array.map,
 core.bool.Bool.then_some,
 core.option.Option.as_ref,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.slice.Slice.chunks,
 core.slice.iter.Chunks,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]

```

## VAULT-CONS-r16-shapes-06

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
def23fae3ad8e6176bbecbaff5768e82d4116aeac28125afd17dbcc654f802f7  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolSource16.lean
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolSource16.lean:83:4: warning: Unused tactic linter: `trace_steps h` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolSource16.lean:102:19: warning: This simp argument is unused:
  Aeneas.Std.lift

Hint: Omit it from the simp argument list.
  [apply] simp_all only [Result.ok.injEq]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolSource16.lean:102:35: warning: This simp argument is unused:
  Result.ok.injEq

Hint: Omit it from the simp argument list.
  [apply] simp_all only [Aeneas.Std.lift]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolSource16.lean:103:4: warning: Unused tactic linter: `subst_vars` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolSource16.lean:183:19: warning: This simp argument is unused:
  Aeneas.Std.lift

Hint: Omit it from the simp argument list.
  [apply] simp_all only [Result.ok.injEq]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolSource16.lean:177:2: warning: Unused tactic linter: `all_goals trace_steps h` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolSource16.lean:180:8: warning: Unused tactic linter: `casesm* _ × _` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolSource16.lean:184:4: warning: Unused tactic linter: `subst_vars` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultPoolSource16.lean:245:15: warning: This simp argument is unused:
  bind_ok

Hint: Omit it from the simp argument list.
  [apply] simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at hw

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'AspisRefine.Pool.VaultCons.Hybrid16.good_append16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.Pool.VaultCons.Hybrid16.good_pool16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.Pool.VaultCons.Hybrid16.root_shape16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.Pool.VaultCons.Hybrid16.initialize_writes_shape16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultCons.Hybrid16.checkpoint_writes_shape16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultCons.Hybrid16.deposit_writes_shape16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_pubkey.Pubkey.to_bytes,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultCons.Hybrid16.initialize_shape16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultCons.Hybrid16.checkpoint_shape16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.array.Array.each_ref,
 core.array.Array.map,
 core.option.Option.unwrap_or_default,
 core.result.Result.is_ok_and,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultCons.Hybrid16.unsigned_copy_shape16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_signed_copy_owner_and_account_v1,
 account_write.invoke_signed_copy_two_v1,
 account_write.invoke_signed_copy_v1,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.Pool.VaultCons.Hybrid16.deposit_settlement_shape16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_signed_copy_owner_and_account_v1,
 account_write.invoke_signed_copy_two_v1,
 account_write.invoke_signed_copy_v1,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
'AspisRefine.Pool.VaultCons.Hybrid16.deposit_shape16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_signed_copy_owner_and_account_v1,
 account_write.invoke_signed_copy_two_v1,
 account_write.invoke_signed_copy_v1,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.slice.Slice.chunks,
 core.slice.iter.Chunks,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultCons.Hybrid16.terminal_shape16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_for_return_data_v1,
 account_write.invoke_signed_copy_owner_and_account_v1,
 account_write.invoke_signed_copy_two_v1,
 account_write.invoke_signed_copy_v1,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_hash.Hash.to_bytes,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_program.program.set_return_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.create_with_seed,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.bool.Bool.then_some,
 core.option.Option.as_ref,
 core.option.Option.unwrap_or_default,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq]

```

## VAULT-CONS-r16-source-03

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
c7ab3d04f0c77f9d9c562e3e95627f313de0a6191a411a5699dca7e8e5b6945a  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNoTransferSource16.lean
@nt_create_pda : ∀ {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (runtime : R × List (CallRecord R))
  (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey)
  (account system_program_account : solana_account_info.AccountInfo) (exact_bytes : Usize)
  (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8))
  (answer : core.result.Result Unit solana_program_error.ProgramError) (final : R × List (CallRecord R)),
  processor.create_or_allocate_pda_v1 (logged inst) runtime payer payer_owner account system_program_account exact_bytes
        owner signer_seeds =
      Result.ok (answer, final) →
    NoTransferLog16 runtime → NoTransferLog16 final
'AspisRefine.Pool.VaultCons.Hybrid16.nt_create_pda' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@nt_processor_create_or_allocate_pda_copy_owner_and_account_v1 : ∀ {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey)
  (account system_program_account : solana_account_info.AccountInfo) (exact_bytes : Usize)
  (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8))
  (answer : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged inst) runtime payer payer_owner account
        system_program_account exact_bytes owner signer_seeds =
      Result.ok (answer, final) →
    NoTransferLog16 runtime → NoTransferLog16 final
'AspisRefine.Pool.VaultCons.Hybrid16.nt_processor_create_or_allocate_pda_copy_owner_and_account_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@nt_processor_create_or_allocate_pda_copy_v1 : ∀ {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  (runtime : R × List (CallRecord R)) (payer account system_program_account : solana_account_info.AccountInfo)
  (exact_bytes : Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8))
  (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  processor.create_or_allocate_pda_copy_v1 (logged inst) runtime payer account system_program_account exact_bytes owner
        signer_seeds =
      Result.ok (answer, final) →
    NoTransferLog16 runtime → NoTransferLog16 final
'AspisRefine.Pool.VaultCons.Hybrid16.nt_processor_create_or_allocate_pda_copy_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
@nt_processor_create_or_allocate_with_seed_copy_with_rent_v1 : ∀ {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  (runtime : R × List (CallRecord R)) (payer account base : solana_account_info.AccountInfo) (seed : Str)
  (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Usize) (owner : solana_pubkey.Pubkey)
  (base_signer_seeds : Slice (Slice U8)) (rent : solana_rent.Rent)
  (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  processor.create_or_allocate_with_seed_copy_with_rent_v1 (logged inst) runtime payer account base seed
        system_program_account exact_bytes owner base_signer_seeds rent =
      Result.ok (answer, final) →
    NoTransferLog16 runtime → NoTransferLog16 final
'AspisRefine.Pool.VaultCons.Hybrid16.nt_processor_create_or_allocate_with_seed_copy_with_rent_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNoTransferSource16.lean:297:6: warning: Unused tactic linter: `nt_handler_good16` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNoTransferSource16.lean:297:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
@nt_processor_initialize_vault_account : ∀ {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  (runtime : R × List (CallRecord R)) (program_id pool : solana_pubkey.Pubkey)
  (mint vault_account token_program payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey)
  (system_program_account : solana_account_info.AccountInfo) (preparation : processor.VaultPreparationV1)
  (answer : core.result.Result Unit solana_program_error.ProgramError) (final : R × List (CallRecord R)),
  processor.initialize_vault_account (logged inst) runtime program_id pool mint vault_account token_program payer
        payer_owner system_program_account preparation =
      Result.ok (answer, final) →
    NoTransferLog16 runtime → NoTransferLog16 final
'AspisRefine.Pool.VaultCons.Hybrid16.nt_processor_initialize_vault_account' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNoTransferSource16.lean:313:6: warning: Unused tactic linter: `nt_handler_good16` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNoTransferSource16.lean:313:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
@nt_pair_forest_create_initialize_lane_if_needed_v1 : ∀ {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  (plan : pair_forest.InitializePlanV1) (lane : Usize) (payer_owner_after_creation : Option solana_pubkey.Pubkey)
  (runtime : R × List (CallRecord R))
  (answer :
    core.result.Result (Option solana_pubkey.Pubkey × Option account_write.AccountCopyV1)
      solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan lane payer_owner_after_creation
        runtime =
      Result.ok (answer, final) →
    NoTransferLog16 runtime → NoTransferLog16 final
'AspisRefine.Pool.VaultCons.Hybrid16.nt_pair_forest_create_initialize_lane_if_needed_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNoTransferSource16.lean:329:6: warning: Unused tactic linter: `nt_handler_good16` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNoTransferSource16.lean:329:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
@nt_pair_forest_create_initialize_accounts_v1 : ∀ {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  (plan : pair_forest.InitializePlanV1) (runtime : R × List (CallRecord R))
  (answer : core.result.Result pair_forest.InitializeCreatedV1 solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  pair_forest.create_initialize_accounts_v1 (logged inst) program_id accounts plan runtime = Result.ok (answer, final) →
    NoTransferLog16 runtime → NoTransferLog16 final
'AspisRefine.Pool.VaultCons.Hybrid16.nt_pair_forest_create_initialize_accounts_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNoTransferSource16.lean:345:6: warning: Unused tactic linter: `nt_handler_good16` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNoTransferSource16.lean:345:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
@nt_pair_forest_create_checkpoint_account_if_needed_v1 : ∀ {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  (planned : pair_forest.PlannedPairForestCheckpointAccountsV1) (preparation : processor.FreshPdaPreparationV1)
  (runtime : R × List (CallRecord R))
  (answer : core.result.Result (Option account_write.AccountCopyV1) solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  pair_forest.create_checkpoint_account_if_needed_v1 (logged inst) program_id accounts planned preparation runtime =
      Result.ok (answer, final) →
    NoTransferLog16 runtime → NoTransferLog16 final
'AspisRefine.Pool.VaultCons.Hybrid16.nt_pair_forest_create_checkpoint_account_if_needed_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNoTransferSource16.lean:361:6: warning: Unused tactic linter: `nt_handler_good16` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNoTransferSource16.lean:361:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
@nt_pair_forest_prepare_deposit_writable_page_v1 : ∀ {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  (lane_account current_page : solana_account_info.AccountInfo) (mode : pair_forest.PairForestDepositPageModeV1)
  (rent : solana_rent.Rent) (runtime : R × List (CallRecord R))
  (answer : core.result.Result (Usize × Option Usize) solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  pair_forest.prepare_deposit_writable_page_v1 (logged inst) program_id accounts lane_account current_page mode rent
        runtime =
      Result.ok (answer, final) →
    NoTransferLog16 runtime → NoTransferLog16 final
'AspisRefine.Pool.VaultCons.Hybrid16.nt_pair_forest_prepare_deposit_writable_page_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNoTransferSource16.lean:376:6: warning: Unused tactic linter: `nt_handler_good16` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNoTransferSource16.lean:376:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
@nt_processor_create_pair_forest_nullifier_marker_if_needed_v1 : ∀ {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  (runtime : R × List (CallRecord R)) (program_id : solana_pubkey.Pubkey)
  (master_account : solana_account_info.AccountInfo) (master_signer_seeds : Slice (Slice U8))
  (marker_account payer system_program_account : solana_account_info.AccountInfo)
  (planned : nullifier.PlannedPairForestNullifierMarkerV1) (rent : solana_rent.Rent)
  (answer :
    core.result.Result (nullifier.PlannedPairForestNullifierMarkerV1 × Option Usize) solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged inst) runtime program_id master_account
        master_signer_seeds marker_account payer system_program_account planned rent =
      Result.ok (answer, final) →
    NoTransferLog16 runtime → NoTransferLog16 final
'AspisRefine.Pool.VaultCons.Hybrid16.nt_processor_create_pair_forest_nullifier_marker_if_needed_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_rent.Rent,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNoTransferSource16.lean:394:6: warning: Unused tactic linter: `nt_handler_good16` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultNoTransferSource16.lean:394:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
@nt_pair_forest_prepare_terminal_marker_v1 : ∀ {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R))
  (answer :
    core.result.Result
      (pair_forest.PairForestSpendLayoutV1 ×
        nullifier.PlannedPairForestNullifierMarkerV1 × Option vault.LegacyWithdrawalTransferPlanV1 × Option Usize)
      solana_program_error.ProgramError)
  (final : R × List (CallRecord R)),
  pair_forest.prepare_terminal_marker_v1 (logged inst) program_id accounts inputs rent runtime =
      Result.ok (answer, final) →
    NoTransferLog16 runtime → NoTransferLog16 final
'AspisRefine.Pool.VaultCons.Hybrid16.nt_pair_forest_prepare_terminal_marker_v1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_hash.Hash.to_bytes,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.create_with_seed,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 core.bool.Bool.then_some,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultCons.Hybrid16.append_noTransfer16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.Pool.VaultCons.Hybrid16.init_bytes_noTransfer16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.Pool.VaultCons.Hybrid16.invoke_nt16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.Pool.VaultCons.Hybrid16.invoke_signed_nt16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.Pool.VaultCons.Hybrid16.invoke_copy_v1_nt16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.Pool.VaultCons.Hybrid16.invoke_copy_two_v1_nt16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.Pool.VaultCons.Hybrid16.invoke_signed_copy_v1_nt16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.Pool.VaultCons.Hybrid16.invoke_signed_copy_owner_and_account_v1_nt16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.Pool.VaultCons.Hybrid16.invoke_signed_copy_two_v1_nt16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]

```

## VAULT-CONS-r16-transactions-03

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
7c125eeb47762ea48693d3dce84873795b5252dd8383991f672fca6fc36b4eb8  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultTransactionAccounting16.lean
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultTransactionAccounting16.lean:102:56: warning: This simp argument is unused:
  Nat.add_left_comm

Hint: Omit it from the simp argument list.
  [apply] simp [deposits16, debits16, credits16, Nat.add_assoc, Nat.add_comm]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultTransactionAccounting16.lean:102:74: warning: This simp argument is unused:
  Nat.add_comm

Hint: Omit it from the simp argument list.
  [apply] simp [deposits16, debits16, credits16, Nat.add_assoc, Nat.add_left_comm]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisRefine.Pool.VaultCons.Hybrid16.per_committed_transaction16 : ∀
  (pool system token mint pda key : solana_pubkey.Pubkey) (initial : AspisX2.account_write.AccountCopyV1)
  (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
  (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda) (distinct : token ≠ system)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (observations : AspisRefine.Pool.VaultCons.Observations1)
  (source : ∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda key initial t)
  (evidence :
    List.Forall₂ (AspisRefine.Pool.VaultCons.Hybrid16.TransactionEvidence16 pool system token mint pda key initial) ts
      observations)
  (before after : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after)
  (postInitialization : before key = initial),
  (∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.TransactionResult13 token mint key initial t) ∧
    AspisRefine.Pool.VaultCons.transactionBalances4 pool token key ts observations
'AspisRefine.Pool.VaultCons.Hybrid16.nonPool_physical_amount16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultCons.Hybrid16.custody_amount16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array]
'AspisRefine.Pool.VaultCons.Hybrid16.totals_eq16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultCons.Hybrid16.zero_dw16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultCons.Hybrid16.root_accounting16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultCons.Hybrid16.balance_equation16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultCons.Hybrid16.roots_accounting16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultCons.Hybrid16.preprocessing_amount16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_sdk_ids.system_program.id]
'AspisRefine.Pool.VaultCons.Hybrid16.committed_transaction16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultCons.Hybrid16.accounting_transactions16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultCons.Hybrid16.per_committed_transaction16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]

```

