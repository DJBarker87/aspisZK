# Round 12 full sources, statements, hypotheses and final axiom audits

## docs/research/future-version/lean/refine/AspisVaultPoolEffects12.lean

```lean
   1 import AspisVaultCustodyBytes11
   2 import AspisVaultTerminalConfig8
   3 
   4 /-! Raw primitive projections of the adopted SPL-LEGACY-EXEC21,
   5 RUNTIME-CUSTODY21 and AccountWriteBoundary rows. No endpoint equality is a
   6 contract. These concern the SAME interpretations as RuntimeFaithfulPool6.
   7 An existing initialized clean non-native account cannot be reinitialized by
   8 InitializeAccount3; TransferChecked packs only its amount (a delegated source
   9 is excluded by Initial11 and the retained custody bytes). Frozen/error cases
  10 are unchanged. Foreign programs cannot write Token-owned owner/data. Writes
  11 frame other keys even on an error; no successful write or bounds are inferred.
  12 The deployed Token image/decoder and complete physical occurrence linkage are
  13 still release obligations. -/
  14 noncomputable section
  15 namespace AspisX2
  16 open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.Pool.Faithful31
  17 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Primitive3
  18 
  19 /-- Raw amount-only byte effect for the two Token opcodes emitted by Pool,
  20 on the existing initialized clean vault domain. This includes rejected calls
  21 with no effective mutation. It supplies neither source provenance nor an
  22 account-fold or custody/state endpoint equality. -/
  23 def _root_.AspisContracts.SPL_LEGACY_EXEC21.poolAmount12
  24     (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  25   ∀ token mint pda initial, Initial11 token mint pda initial →
  26   ∀ ix before key, ix.program_id = token →
  27     (ix.data.val.head? = some (12#u8) ∨ ix.data.val.head? = some (18#u8)) →
  28     Live11 (before key) →
  29     custodyConfigurationBytes (before key) = custodyConfigurationBytes initial →
  30     72 ≤ (before key).copied_data.deref.val.length ∧
  31     (∀ infos, transferBytes4 (before key) (u ix infos before key)) ∧
  32     (∀ infos seeds, transferBytes4 (before key) (s ix infos seeds before key))
  33 
  34 /-- Validator ownership and refresh projection, including unrelated accounts
  35 and rejected invocation effects. No Pool source classification is assumed. -/
  36 def _root_.AspisContracts.RUNTIME_CUSTODY21.poolForeign12
  37     (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  38   ∀ token ix before key, (before key).copied_owner = token → ix.program_id ≠ token →
  39     (∀ infos, systemConfig5 (u ix infos before key) = systemConfig5 (before key)) ∧
  40     (∀ infos seeds, systemConfig5 (s ix infos seeds before key) = systemConfig5 (before key))
  41 
  42 /-- Unrelated-key frame of the adopted write boundary. The guarded successful
  43 write contract remains unchanged; this projection also covers rejected writes.
  44 No data, owner, lamport or range assertion about the written key is supplied. -/
  45 def _root_.AspisContracts.AccountWriteBoundary.poolFrame12 (w : WriteDataPostState) : Prop :=
  46   ∀ a start stop bytes before key, a.key ≠ key → w a start stop bytes before key = before key
  47 end AspisX2
  48 namespace AspisRefine.Pool.VaultConfig.Handlers12
  49 open Aeneas Aeneas.Std AspisX2 Primitive3 Split11
  50 
  51 /-- Round 8's stronger byte projection determines both round 11 projections.
  52 The named existing legacy-account domain provides the prefix lengths. -/
  53 theorem configuration_split12 (before after : account_write.AccountCopyV1)
  54     (bs : 72 ≤ before.copied_data.deref.val.length)
  55     (asz : 72 ≤ after.copied_data.deref.val.length)
  56     (same : configurationBytes after = configurationBytes before) :
  57     custodyConfigurationBytes after = custodyConfigurationBytes before ∧
  58     stateByte11 after = stateByte11 before := by
  59   have owner : after.copied_owner = before.copied_owner := congrArg Prod.fst same
  60   have bytes := congrArg Prod.snd same
  61   change after.copied_data.deref.val.take 64 ++ after.copied_data.deref.val.drop 72 =
  62     before.copied_data.deref.val.take 64 ++ before.copied_data.deref.val.drop 72 at bytes
  63   have ah : 64 ≤ after.copied_data.deref.val.length := by omega
  64   have bh : 64 ≤ before.copied_data.deref.val.length := by omega
  65   have head := congrArg (List.take 64) bytes
  66   have tail := congrArg (List.drop 64) bytes
  67   simp [List.take_append,ah,bh] at head
  68   simp [List.drop_append,ah,bh] at tail
  69   have st := congrArg (fun xs : List U8 => (xs.drop 36).head?) tail
  70   have cu := congrArg (fun xs : List U8 => xs.take 36 ++ xs.drop 37) tail
  71   simp only [List.drop_drop] at st cu
  72   constructor
  73   · unfold custodyConfigurationBytes
  74     apply Prod.ext owner
  75     simpa only [custodyConfigurationBytes,head,List.append_assoc] using congrArg
  76       (after.copied_data.deref.val.take 64 ++ ·) cu
  77   · exact st
  78 
  79 #print axioms configuration_split12
  80 end AspisRefine.Pool.VaultConfig.Handlers12
  81 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
59e8c701c618aac18a551cbe1907c6236069ecfc0d62fdd9776d7bd0ccdbd024  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultPoolEffects12.lean
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultPoolEffects12.lean:67:8: warning: This simp argument is unused:
  List.take_append

Hint: Omit it from the simp argument list.
  [apply] simp [ah, bh] at head

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultPoolEffects12.lean:68:8: warning: This simp argument is unused:
  List.drop_append

Hint: Omit it from the simp argument list.
  [apply] simp [ah, bh] at tail

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'AspisRefine.Pool.VaultConfig.Handlers12.configuration_split12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]

```

## docs/research/future-version/lean/refine/AspisVaultPoolSource12.lean

```lean
   1 import AspisVaultTerminalConfig8
   2 import AspisVaultCustodyBytes11
   3 import AspisVaultHandlerCalls
   4 
   5 noncomputable section
   6 namespace AspisRefine.Pool.VaultConfig.Handlers12
   7 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
   8 open Logged28 Combined30 AspisRefine.State.Log5
   9 
  10 /-- Source-only shape: no verifier entry, and every Pool CPI has builder/tag
  11 provenance. WRITEs are classified separately by round 6. -/
  12 def GoodEntries12 {R : Type} (log : List (Entry R)) : Prop :=
  13   ∀ e ∈ log, match e with
  14     | .pool c => SafeIx (instruction c)
  15     | .WRITE _ _ _ _ _ => True
  16     | .verifier _ => False
  17 
  18 theorem good_append12 {R : Type} (a b : List (Entry R)) :
  19     GoodEntries12 (a ++ b) ↔ GoodEntries12 a ∧ GoodEntries12 b := by
  20   simp only [GoodEntries12,List.mem_append,or_imp,forall_and]
  21 
  22 theorem good_pool12 {R : Type} (r : R) (calls : List (CallRecord R))
  23     (h : GoodLog (r,calls)) : GoodEntries12 (calls.map Entry.pool) := by
  24   intro e member
  25   obtain ⟨c,hc,rfl⟩ := List.mem_map.mp member
  26   exact h c hc
  27 
  28 macro "finish_write_shape12" h:ident good:ident : tactic => `(tactic|
  29   (trace_steps $h
  30    all_goals
  31      have he := Result.ok_injective $h
  32      try casesm* _ × _
  33      cases he
  34      try casesm* Unit
  35      subst_vars
  36      try simp only [List.append_assoc]
  37      first
  38      | exact $good
  39      | (apply (good_append12 _ _).mpr; exact ⟨$good,by simp [GoodEntries12]⟩)))
  40 
  41 theorem root_shape12 {R : Type} (a : solana_account_info.AccountInfo)
  42     (pw : pair_forest.RootPageWriteV1) (initial out : List (Entry R))
  43     (h : rootWrites a pw initial = .ok (.Ok (),out))
  44     (good : GoodEntries12 initial) : GoodEntries12 out := by
  45   cases pw <;> unfold rootWrites write emit at h
  46   all_goals finish_write_shape12 h good
  47 
  48 theorem initialize_writes_shape12 {R : Type} (accounts : Slice solana_account_info.AccountInfo)
  49     (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
  50     (lanes : Slice (Array U8 768#usize)) (initial out : List (Entry R))
  51     (h : initializeWrites accounts created master lanes initial = .ok (.Ok (),out))
  52     (good : GoodEntries12 initial) : GoodEntries12 out := by
  53   unfold initializeWrites write emit at h
  54   finish_write_shape12 h good
  55 
  56 theorem checkpoint_writes_shape12 {R : Type} (ca ma : solana_account_info.AccountInfo)
  57     (len : Usize) (ci : Array U8 192#usize) (mi : Array U8 384#usize)
  58     (initial out : List (Entry R))
  59     (h : checkpointWrites ca ma len ci mi initial = .ok (.Ok (),out))
  60     (good : GoodEntries12 initial) : GoodEntries12 out := by
  61   unfold checkpointWrites write emit at h
  62   finish_write_shape12 h good
  63 
  64 theorem deposit_writes_shape12 {R : Type} (accounts : Slice solana_account_info.AccountInfo)
  65     (index : Usize) (created : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
  66     (inputs : pair_forest.DepositInputsV1) (initial out : List (Entry R))
  67     (h : depositWrites accounts index created mode inputs initial = .ok (.Ok (),out))
  68     (good : GoodEntries12 initial) : GoodEntries12 out := by
  69   unfold depositWrites write emit at h
  70   trace_steps h
  71   all_goals
  72     try casesm* _ × _
  73     trace_steps h
  74     apply root_shape12 _ _ _ _ h
  75     apply (good_append12 _ _).mpr
  76     exact ⟨good,by simp [GoodEntries12]⟩
  77 
  78 /-- The three requested handlers, using their actual computed logs. AS8I here
  79 acts on an already initialized selected vault; this is not its creation claim. -/
  80 theorem initialize_shape12 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  81     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  82     (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
  83     (h : initializeTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
  84     GoodEntries12 out := by
  85   unfold initializeTrace at h
  86   trace_steps h
  87   all_goals
  88     try casesm* _ × _
  89     trace_steps h
  90     have he := Result.ok_injective h
  91     try casesm* _ × _
  92     cases he
  93     try casesm* Unit
  94     simp_all only [Aeneas.Std.lift,Result.ok.injEq]
  95     subst_vars
  96     unfold create_initialize_accounts_v1Trace at *
  97     obtain ⟨calls,source,logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
  98     simp only [List.nil_append] at logEq
  99     apply initialize_writes_shape12 _ _ _ _ _ _ (by assumption)
 100     rw [logEq]
 101     exact good_pool12 _ calls (safe_pair_forest_create_initialize_accounts_v1 inst _ _ _ _ _ _ source (by simp [GoodLog]))
 102 
 103 theorem checkpoint_shape12 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 104     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
 105     (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
 106     (h : checkpointTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
 107     GoodEntries12 out := by
 108   unfold checkpointTrace at h
 109   trace_steps h
 110   all_goals
 111     try casesm* _ × _
 112     trace_steps h
 113     have he := Result.ok_injective h
 114     try casesm* _ × _
 115     cases he
 116     try casesm* Unit
 117     simp_all only [Aeneas.Std.lift,Result.ok.injEq]
 118     subst_vars
 119     unfold create_checkpoint_account_if_needed_v1Trace at *
 120     obtain ⟨calls,source,logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
 121     simp only [List.nil_append] at logEq
 122     apply checkpoint_writes_shape12 _ _ _ _ _ _ _ (by assumption)
 123     rw [logEq]
 124     exact good_pool12 _ calls (safe_pair_forest_create_checkpoint_account_if_needed_v1 inst _ _ _ _ _ _ _ source (by simp [GoodLog]))
 125 
 126 theorem deposit_shape12 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 127     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
 128     (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
 129     (h : depositTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
 130     GoodEntries12 out := by
 131   unfold depositTrace at h
 132   repeat' (trace_steps h; casesm _ × _)
 133   all_goals trace_steps h
 134   all_goals
 135     have he := Result.ok_injective h
 136     try casesm* _ × _
 137     cases he
 138     try casesm* Unit
 139     simp_all only [Aeneas.Std.lift,Result.ok.injEq]
 140     subst_vars
 141     unfold prepare_deposit_writable_page_v1Trace settle_deposit_transfer_v1Trace at *
 142     obtain ⟨pre,prepare,preEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
 143     obtain ⟨post,settle,postEq⟩ := collect_inv _ Entry.pool _ _ _ _ (by assumption)
 144     have pg := safe_pair_forest_prepare_deposit_writable_page_v1 inst _ _ _ _ _ _ _ _ _ prepare (by simp [GoodLog])
 145     have sg := safe_pair_forest_settle_deposit_transfer_v1 inst _ _ _ _ _ _ settle (by simp [GoodLog])
 146       (deposit_plan_safe _ _ _ _ _ _ (by assumption))
 147     simp only [Prod.mk.injEq] at *
 148     repeat' casesm _ ∧ _
 149     subst_vars
 150     apply deposit_writes_shape12 _ _ _ _ _ _ _ (by assumption)
 151     try simp only [List.nil_append]
 152     exact (good_append12 _ _).mpr ⟨good_pool12 _ pre pg,good_pool12 _ post sg⟩
 153 
 154 #print axioms good_append12
 155 #print axioms good_pool12
 156 #print axioms root_shape12
 157 #print axioms initialize_writes_shape12
 158 #print axioms checkpoint_writes_shape12
 159 #print axioms deposit_writes_shape12
 160 #print axioms initialize_shape12
 161 #print axioms checkpoint_shape12
 162 #print axioms deposit_shape12
 163 end AspisRefine.Pool.VaultConfig.Handlers12
 164 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
1cc77db2e71256f3b8dec1d6298b4c5b8bf1455aabb8920021261313608edf5e  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultPoolSource12.lean
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultPoolSource12.lean:73:4: warning: Unused tactic linter: `trace_steps h` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultPoolSource12.lean:94:19: warning: This simp argument is unused:
  Aeneas.Std.lift

Hint: Omit it from the simp argument list.
  [apply] simp_all only [Result.ok.injEq]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultPoolSource12.lean:94:35: warning: This simp argument is unused:
  Result.ok.injEq

Hint: Omit it from the simp argument list.
  [apply] simp_all only [Aeneas.Std.lift]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultPoolSource12.lean:95:4: warning: Unused tactic linter: `subst_vars` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultPoolSource12.lean:139:19: warning: This simp argument is unused:
  Aeneas.Std.lift

Hint: Omit it from the simp argument list.
  [apply] simp_all only [Result.ok.injEq]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultPoolSource12.lean:133:2: warning: Unused tactic linter: `all_goals trace_steps h` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultPoolSource12.lean:136:8: warning: Unused tactic linter: `casesm* _ × _` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultPoolSource12.lean:140:4: warning: Unused tactic linter: `subst_vars` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'AspisRefine.Pool.VaultConfig.Handlers12.good_append12' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultConfig.Handlers12.good_pool12' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultConfig.Handlers12.root_shape12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.RefCell,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed]
'AspisRefine.Pool.VaultConfig.Handlers12.initialize_writes_shape12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Handlers12.checkpoint_writes_shape12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Handlers12.deposit_writes_shape12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 account_write.write_account_data_v1,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_pubkey.Pubkey.to_bytes,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Handlers12.initialize_shape12' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultConfig.Handlers12.checkpoint_shape12' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultConfig.Handlers12.deposit_shape12' depends on axioms: [propext,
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

```

## docs/research/future-version/lean/refine/AspisVaultPoolFold12.lean

```lean
   1 import AspisVaultPoolEffects12
   2 import AspisVaultPoolSource12
   3 import AspisVaultNoAdministrativeCpi
   4 import AspisStateRuntime6 -- unchanged row; contracts/RuntimeFaithfulPool6.lean facade
   5 
   6 noncomputable section
   7 namespace AspisRefine.Pool.VaultConfig.Handlers12
   8 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
   9 open Logged28 Combined30 Faithful31 Primitive3 Split11
  10 
  11 /-- Existing SDK-builder rows, factored for readability. No account-state or
  12 preservation assertion is included. These are the unchanged round-1 rows. -/
  13 def SystemBuilders12 : Prop :=
  14   AspisContracts.SdkInstructionBuilders.poolCreateAccount ∧
  15   AspisContracts.SdkInstructionBuilders.poolTransfer ∧
  16   AspisContracts.SdkInstructionBuilders.poolAllocate ∧
  17   AspisContracts.SdkInstructionBuilders.poolAssign ∧
  18   AspisContracts.SdkInstructionBuilders.poolCreateAccountWithSeed ∧
  19   AspisContracts.SdkInstructionBuilders.poolAllocateWithSeed ∧
  20   AspisContracts.SdkInstructionBuilders.poolAssignWithSeed ∧
  21   AspisContracts.SdkConstant.poolSystemTokenDistinct
  22 
  23 theorem raw_split12 (before after : account_write.AccountCopyV1)
  24     (size : 72 ≤ before.copied_data.deref.val.length)
  25     (raw : transferBytes4 before after) :
  26     custodyConfigurationBytes after = custodyConfigurationBytes before ∧
  27     stateByte11 after = stateByte11 before := by
  28   have nextSize : 72 ≤ after.copied_data.deref.val.length := by
  29     rcases raw.2 with same | ⟨amount,len,packed⟩
  30     · rw [same]; exact size
  31     · rw [packed]
  32       simp only [replaceAmount,List.length_append,List.length_take,List.length_drop,len]
  33       omega
  34   exact configuration_split12 before after size nextSize (Token4.bytes_configuration before after size raw)
  35 
  36 theorem same_data_split12 (before after : account_write.AccountCopyV1)
  37     (raw : systemConfig5 after = systemConfig5 before) :
  38     custodyConfigurationBytes after = custodyConfigurationBytes before ∧
  39     stateByte11 after = stateByte11 before := by
  40   have owner : after.copied_owner = before.copied_owner := congrArg Prod.fst raw
  41   have bytes : after.copied_data = before.copied_data := congrArg Prod.snd raw
  42   constructor
  43   · unfold custodyConfigurationBytes
  44     rw [bytes,owner]
  45   · unfold stateByte11
  46     rw [bytes]
  47 
  48 /-- Symbolic primitive result. Source provenance is supplied by the three
  49 handler shape theorems, not a top-level assumption of the requested equality. -/
  50 theorem pool_step12 {R : Type}
  51     (u : InvocationPostState) (s : SignedInvocationPostState)
  52     (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  53     (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  54     (builders : SystemBuilders12)
  55     (token mint pda : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  56     (initialization : Initial11 token mint pda initial)
  57     (before : PhysicalAccountState) (key : solana_pubkey.Pubkey)
  58     (entry : custodyConfigurationBytes (before key) = custodyConfigurationBytes initial)
  59     (live : Live11 (before key)) (c : CallRecord R) (safe : SafeIx (instruction c)) :
  60     custodyConfigurationBytes (poolEffect u s before c key) = custodyConfigurationBytes (before key) ∧
  61     stateByte11 (poolEffect u s before c key) = stateByte11 (before key) := by
  62   have own : (before key).copied_owner = token :=
  63     (congrArg Prod.fst entry).trans initialization.1
  64   have step (ix : solana_instruction.Instruction) (good : SafeIx ix) :
  65       (∀ infos, custodyConfigurationBytes (u ix infos before key) = custodyConfigurationBytes (before key) ∧
  66         stateByte11 (u ix infos before key) = stateByte11 (before key)) ∧
  67       (∀ infos seeds, custodyConfigurationBytes (s ix infos seeds before key) = custodyConfigurationBytes (before key) ∧
  68         stateByte11 (s ix infos seeds before key) = stateByte11 (before key)) := by
  69     by_cases isToken : ix.program_id = token
  70     · rcases good with system | ⟨tag,tail,bytes,tagEq⟩
  71       · obtain ⟨a,b,d,e,f,g,h,j⟩ := builders
  72         exact False.elim (system_built_not_token a b d e f g h j ix system token initialization.2.1 isToken)
  73       · have tags : ix.data.val.head? = some (12#u8) ∨ ix.data.val.head? = some (18#u8) := by
  74           rw [bytes]; rcases tagEq with rfl | rfl <;> simp
  75         obtain ⟨size,up,sp⟩ := spl token mint pda initial initialization ix before key isToken tags live entry
  76         exact ⟨fun infos => raw_split12 _ _ size (up infos),
  77           fun infos seeds => raw_split12 _ _ size (sp infos seeds)⟩
  78     · obtain ⟨up,sp⟩ := foreign token ix before key own isToken
  79       exact ⟨fun infos => same_data_split12 _ _ (up infos),
  80         fun infos seeds => same_data_split12 _ _ (sp infos seeds)⟩
  81   cases c <;> first | exact (step _ safe).1 _ | exact (step _ safe).2 _ _
  82 
  83 /-- Round 8's ordered CPI/WRITE pattern generalized to the other handlers.
  84 The WRITE key exclusion is source-derived at the root theorem below. -/
  85 theorem fold_split12 {R : Type}
  86     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  87     (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  88     (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  89     (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
  90     (builders : SystemBuilders12)
  91     (token mint pda : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  92     (initialization : Initial11 token mint pda initial)
  93     (before : PhysicalAccountState) (key : solana_pubkey.Pubkey)
  94     (entry : custodyConfigurationBytes (before key) = custodyConfigurationBytes initial)
  95     (live : Live11 (before key)) (log : List (Entry R))
  96     (shape : GoodEntries12 log)
  97     (excluded : ∀ a start stop bytes answer, Entry.WRITE a start stop bytes answer ∈ log → a.key ≠ key) :
  98     custodyConfigurationBytes (fold u s v w before log key) = custodyConfigurationBytes initial ∧
  99     stateByte11 (fold u s v w before log key) = stateByte11 (before key) := by
 100   induction log generalizing before with
 101   | nil => exact ⟨entry,rfl⟩
 102   | cons e rest ih =>
 103     have one := shape e List.mem_cons_self
 104     have tail : GoodEntries12 rest := fun x hx => shape x (List.mem_cons_of_mem _ hx)
 105     have ex : ∀ a start stop bytes answer, Entry.WRITE a start stop bytes answer ∈ rest → a.key ≠ key :=
 106       fun a lo hi b ans mem => excluded a lo hi b ans (List.mem_cons_of_mem _ mem)
 107     have step : custodyConfigurationBytes (effect u s v w before e key) = custodyConfigurationBytes (before key) ∧
 108         stateByte11 (effect u s v w before e key) = stateByte11 (before key) := by
 109       cases e with
 110       | pool c => exact pool_step12 u s spl foreign builders token mint pda initial initialization before key entry live c one
 111       | verifier c => exact False.elim one
 112       | WRITE a lo hi bytes answer =>
 113         have same := writeFrame a lo hi bytes before key (excluded a lo hi bytes answer List.mem_cons_self)
 114         change custodyConfigurationBytes (w a lo hi bytes before key) = _ ∧ stateByte11 (w a lo hi bytes before key) = _
 115         rw [same]; exact ⟨rfl,rfl⟩
 116     have nextLive : Live11 (effect u s v w before e key) := by
 117       unfold Live11 at *
 118       rw [step.2]
 119       exact live
 120     have next := ih (effect u s v w before e) (step.1.trans entry) nextLive tail ex
 121     exact ⟨next.1,next.2.trans step.2⟩
 122 
 123 #print axioms raw_split12
 124 #print axioms same_data_split12
 125 #print axioms pool_step12
 126 #print axioms fold_split12
 127 end AspisRefine.Pool.VaultConfig.Handlers12
 128 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
520d1adbfa66433523ff4da9a313b163233f33cecbc6c161566d7de8f7e575e9  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultPoolFold12.lean
'AspisRefine.Pool.VaultConfig.Handlers12.raw_split12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultConfig.Handlers12.same_data_split12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultConfig.Handlers12.pool_step12' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultConfig.Handlers12.fold_split12' depends on axioms: [propext,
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

## docs/research/future-version/lean/refine/AspisVaultPoolHandlers12.lean

```lean
   1 import AspisVaultPoolFold12
   2 
   3 /-! Pool AS8I (existing selected vault after initialization), AS8C and AS8D.
   4 This is a successful-root refinement. EntryOwner and RuntimeAtomic6 remain
   5 named and pending; no whole-transaction composition, conservation or physical
   6 deployment observation is established. RuntimeFaithfulPool6 is the other
   7 lead's unchanged definition, cited through contracts/RuntimeFaithfulPool6.lean.
   8 -/
   9 noncomputable section
  10 namespace AspisRefine.Pool.VaultConfig.Handlers12
  11 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  12 open Logged28 Combined30 Faithful31 Primitive3 Split11
  13 open AspisRefine.State.Log5
  14 local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  15 
  16 /-- One root theorem for exactly the three requested source handlers. The
  17 source constructor contains the actual handler computation, not a claim about
  18 its effects. `computed` ties that SAME log to the processor endpoint row.
  19 
  20 The freeze conclusion is stronger than the required "unchanged unless a
  21 mint-authorised Freeze/Thaw": these Pool handlers issue neither opcode, and
  22 their state byte is unchanged even when the matching mint has an authority.
  23 Initial11/Live11 concern an EXISTING selected vault; newly creating a vault is
  24 round 1's initialization obligation, not a preservation claim here. -/
  25 theorem handler_custody_freeze12
  26     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  27     (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  28     (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  29     (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
  30     (builders : SystemBuilders12)
  31     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  32     (program system token mint pda key : solana_pubkey.Pubkey)
  33     (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  34     (root : Execution21) (initial : account_write.AccountCopyV1)
  35     (initialization : Initial11 token mint pda initial)
  36     (entry : custodyConfigurationBytes (root.pre key) = custodyConfigurationBytes initial)
  37     (live : Live11 (root.pre key))
  38     (systemId : solana_sdk_ids.system_program.id = .ok system)
  39     (poolDistinct : program ≠ token) (systemDistinct : system ≠ token)
  40     (entryOwner : EntryOwner accounts root)
  41     (runtimeFaithfulPool6 : AspisContracts.RuntimeFaithfulPool6 program accounts data u s v w root)
  42     (rootSuccess : root.RootSuccess)
  43     (kind : Write6.HandlerKind) (otherHandlers : kind ≠ .terminal)
  44     (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  45     (computed : processTrace5 program accounts data [] = .ok (.Ok (),out))
  46     (source : Write6.SourceLog solana program accounts kind out) :
  47     custodyConfigurationBytes (root.post key) = custodyConfigurationBytes (root.pre key) ∧
  48     stateByte11 (root.post key) = stateByte11 (root.pre key) := by
  49   have shape : GoodEntries12 out := by
  50     cases source with
  51     | «initialize» d rent r after log h => exact initialize_shape12 solana program accounts d rent r after _ h
  52     | checkpoint d rent r after log h => exact checkpoint_shape12 solana program accounts d rent r after _ h
  53     | deposit d rent r after log h => exact deposit_shape12 solana program accounts d rent r after _ h
  54     | terminal => exact False.elim (otherHandlers rfl)
  55   have excluded a start stop bytes answer
  56       (member : Entry.WRITE a start stop bytes answer ∈ out) : a.key ≠ key :=
  57     Write6.every_write_ne_vault eqRow solana program system token key accounts kind out systemId source
  58       root entryOwner ((congrArg Prod.fst entry).trans initialization.1) poolDistinct systemDistinct a start stop bytes answer member
  59   have result := fold_split12 u s v w spl foreign writeFrame builders token mint pda initial
  60     initialization root.pre key entry live out shape excluded
  61   have endpoint := congrFun (runtimeFaithfulPool6 rootSuccess out computed) key
  62   rw [endpoint]
  63   exact ⟨result.1.trans entry.symm,result.2⟩
  64 
  65 /-- Separately conditional rollback, with the named pending RuntimeAtomic6.
  66 No failed-root physical-post=pre assertion is inferred from successful rows. -/
  67 theorem failed_custody_freeze12 (transaction : Transaction21)
  68     (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction)
  69     (failed : transaction.committed = false) (key : solana_pubkey.Pubkey) :
  70     custodyConfigurationBytes (transaction.after key) = custodyConfigurationBytes (transaction.before key) ∧
  71     stateByte11 (transaction.after key) = stateByte11 (transaction.before key) := by
  72   rw [AspisRefine.State.Runtime6.failed_transaction_unchanged transaction runtimeAtomic6 failed key]
  73   exact ⟨rfl,rfl⟩
  74 
  75 set_option pp.fullNames true
  76 set_option pp.piBinderNames true
  77 #check @handler_custody_freeze12
  78 #check @failed_custody_freeze12
  79 #print axioms handler_custody_freeze12
  80 #print axioms failed_custody_freeze12
  81 end AspisRefine.Pool.VaultConfig.Handlers12
  82 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
3800244f96ec9c9b24b436454d19523c79e89f9f0a5ffe416105f729249aa895  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultPoolHandlers12.lean
AspisRefine.Pool.VaultConfig.Handlers12.handler_custody_freeze12 : ∀ (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
  (builders : AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12)
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (program system token mint pda key : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (root : AspisRefine.Payment.Execution21) (initial : AspisX2.account_write.AccountCopyV1)
  (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
  (entry :
    AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (root.pre key) =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial)
  (live : AspisRefine.Pool.VaultConfig.Split11.Live11 (root.pre key))
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system) (poolDistinct : program ≠ token)
  (systemDistinct : system ≠ token) (entryOwner : AspisRefine.Pool.VaultConfig.Primitive3.EntryOwner accounts root)
  (runtimeFaithfulPool6 : AspisContracts.RuntimeFaithfulPool6 program accounts data u s v w root)
  (rootSuccess : root.RootSuccess) (kind : AspisRefine.Pool.VaultConfig.Write6.HandlerKind)
  (otherHandlers : kind ≠ AspisRefine.Pool.VaultConfig.Write6.HandlerKind.terminal)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (computed :
    AspisRefine.State.Log5.processTrace5 program accounts data [] =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out))
  (source : AspisRefine.Pool.VaultConfig.Write6.SourceLog solana program accounts kind out),
  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (root.post key) =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (root.pre key) ∧
    AspisRefine.Pool.VaultConfig.Split11.stateByte11 (root.post key) =
      AspisRefine.Pool.VaultConfig.Split11.stateByte11 (root.pre key)
AspisRefine.Pool.VaultConfig.Handlers12.failed_custody_freeze12 : ∀ (transaction : AspisRefine.Payment.Transaction21)
  (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction) (failed : transaction.committed = Bool.false)
  (key : solana_pubkey.Pubkey),
  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (transaction.after key) =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (transaction.before key) ∧
    AspisRefine.Pool.VaultConfig.Split11.stateByte11 (transaction.after key) =
      AspisRefine.Pool.VaultConfig.Split11.stateByte11 (transaction.before key)
'AspisRefine.Pool.VaultConfig.Handlers12.handler_custody_freeze12' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultConfig.Handlers12.failed_custody_freeze12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]

```

## docs/research/future-version/lean/refine/contracts/RuntimeFaithfulPool6.lean

```lean
   1 import AspisStateRuntime6
   2 /-! Facade for the other lead's unchanged adopted RuntimeFaithfulPool6.
   3 Definition: AspisStateRuntime6.lean, AspisContracts.RuntimeFaithfulPool6.
   4 EntryOwner and RuntimeAtomic6 remain separately named and pending. -/
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
2433c90a717082502b54bee410150ca94c1b2ccebee6050a69dece898dec0945  /home/dombarker/project-offloads/future-version-20261111/p0/vault/contracts/RuntimeFaithfulPool6.lean

```

## docs/research/future-version/lean/refine/contracts/SPL_LEGACY_EXEC21_poolAmount12.lean

```lean
   1 import AspisVaultPoolEffects12
   2 /-! Keyed facade for the unchanged adopted row projection defined in
   3 AspisVaultPoolEffects12; top-level location avoids X21 contracts-directory
   4 shadowing by the read-only re-key overlays. No axiom is declared. -/
   5 #print AspisContracts.SPL_LEGACY_EXEC21.poolAmount12
   6 #print axioms AspisContracts.SPL_LEGACY_EXEC21.poolAmount12
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
a2b20123d0cf0e103517c23e45473bfbfbfb6473ad22a20774d1773027e09ba8  /home/dombarker/project-offloads/future-version-20261111/p0/vault/contracts/SPL_LEGACY_EXEC21_poolAmount12.lean
def AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 : AspisX2.InvocationPostState →
  AspisX2.SignedInvocationPostState → Prop :=
fun u s =>
  ∀ (token mint pda : solana_pubkey.Pubkey) (initial : AspisX2.account_write.AccountCopyV1),
    AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial →
      ∀ (ix : AspisX2.solana_instruction.Instruction) (before : AspisX2.PhysicalAccountState)
        (key : solana_pubkey.Pubkey),
        ix.program_id = token →
          (↑ix.data).head? = some 12#u8 ∨ (↑ix.data).head? = some 18#u8 →
            AspisRefine.Pool.VaultConfig.Split11.Live11 (before key) →
              AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes (before key) =
                  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial →
                72 ≤ (↑(before key).copied_data.deref).length ∧
                  (∀ (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
                      AspisX2.transferBytes4 (before key) (u ix infos before key)) ∧
                    ∀ (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
                      (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))),
                      AspisX2.transferBytes4 (before key) (s ix infos seeds before key)
'AspisContracts.SPL_LEGACY_EXEC21.poolAmount12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array]

```

## docs/research/future-version/lean/refine/contracts/RUNTIME_CUSTODY21_poolForeign12.lean

```lean
   1 import AspisVaultPoolEffects12
   2 /-! Keyed facade for the unchanged adopted row projection defined in
   3 AspisVaultPoolEffects12; top-level location avoids X21 contracts-directory
   4 shadowing by the read-only re-key overlays. No axiom is declared. -/
   5 #print AspisContracts.RUNTIME_CUSTODY21.poolForeign12
   6 #print axioms AspisContracts.RUNTIME_CUSTODY21.poolForeign12
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
6ae9606b81ff5c8eb0200fd0630432a0f4bdcf4ba1bc4df2fd67e0b0c491cd2d  /home/dombarker/project-offloads/future-version-20261111/p0/vault/contracts/RUNTIME_CUSTODY21_poolForeign12.lean
def AspisContracts.RUNTIME_CUSTODY21.poolForeign12 : AspisX2.InvocationPostState →
  AspisX2.SignedInvocationPostState → Prop :=
fun u s =>
  ∀ (token : solana_pubkey.Pubkey) (ix : AspisX2.solana_instruction.Instruction) (before : AspisX2.PhysicalAccountState)
    (key : solana_pubkey.Pubkey),
    (before key).copied_owner = token →
      ix.program_id ≠ token →
        (∀ (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
            AspisX2.systemConfig5 (u ix infos before key) = AspisX2.systemConfig5 (before key)) ∧
          ∀ (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
            (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))),
            AspisX2.systemConfig5 (s ix infos seeds before key) = AspisX2.systemConfig5 (before key)
'AspisContracts.RUNTIME_CUSTODY21.poolForeign12' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]

```

## docs/research/future-version/lean/refine/contracts/AccountWriteBoundary_poolFrame12.lean

```lean
   1 import AspisVaultPoolEffects12
   2 /-! Keyed facade for the unchanged adopted row projection defined in
   3 AspisVaultPoolEffects12; top-level location avoids X21 contracts-directory
   4 shadowing by the read-only re-key overlays. No axiom is declared. -/
   5 #print AspisContracts.AccountWriteBoundary.poolFrame12
   6 #print axioms AspisContracts.AccountWriteBoundary.poolFrame12
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
634a2c3002db90a017d6d4bc91a5302f0a3c290ab8be91365f7fcfd63e573f75  /home/dombarker/project-offloads/future-version-20261111/p0/vault/contracts/AccountWriteBoundary_poolFrame12.lean
def AspisContracts.AccountWriteBoundary.poolFrame12 : AspisX2.WriteDataPostState → Prop :=
fun w =>
  ∀ (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize)
    (bytes : Aeneas.Std.Slice Aeneas.Std.U8) (before : AspisX2.PhysicalAccountState) (key : solana_pubkey.Pubkey),
    a.key ≠ key → w a start stop bytes before key = before key
'AspisContracts.AccountWriteBoundary.poolFrame12' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]

```
