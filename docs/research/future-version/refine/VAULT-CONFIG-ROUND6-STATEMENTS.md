# Round 6 — complete statements and final axiom audits

## AspisVaultEveryWrite6.lean

SHA256 `faf15879c1451c6ab54a5a532c77bcca6812a4ab87bc4928e923b94cd6b11931`; final receipt `VAULT-CONFIG-r6-every-03`.

```lean
   1 import AspisVaultWriteInitializeHandler6
   2 import AspisVaultWriteCheckpoint6
   3 import AspisVaultWriteDeposit6
   4 import AspisVaultWriteTerminal6
   5 
   6 noncomputable section
   7 namespace AspisRefine.Pool.VaultConfig.Write6
   8 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30
   9 open AspisRefine.State.Log5
  10 
  11 inductive HandlerKind where
  12   | initialize | checkpoint | deposit | terminal
  13 
  14 inductive DataRole where
  15   | master | lane | checkpoint | marker | page
  16 
  17 /-- Roles are tied to the source's account positions. Checkpoint is its own
  18 192-byte format, not a root-history page. -/
  19 def RoleIndex : HandlerKind → DataRole → Usize → Prop
  20   | .initialize, .master, i => i.val = 0
  21   | .initialize, .lane, i => 1 ≤ i.val ∧ i.val ≤ 8
  22   | .checkpoint, .master, i => i.val = 0
  23   | .checkpoint, .checkpoint, i => i.val = 9
  24   | .deposit, .lane, i => i.val = 1
  25   | .deposit, .page, i => i.val = 2 ∨ i.val = 3
  26   | .terminal, .lane, i => i.val = 2
  27   | .terminal, .page, i => i.val = 3 ∨ i.val = 4
  28   | .terminal, .marker, i => i.val = 4 ∨ i.val = 5
  29   | _, _, _ => False
  30 
  31 /-- The adopted fold domain is a successful root. Each constructor stores
  32 only an equation of a computed source log, never a WRITE property. -/
  33 inductive SourceLog {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  34     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) :
  35     HandlerKind → List (Entry R) → Prop where
  36   | initialize (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (log : List (Entry R))
  37       (h : initializeTrace inst program accounts data rent r [] = .ok ((.Ok (),s),log)) :
  38       SourceLog inst program accounts .initialize log
  39   | checkpoint (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (log : List (Entry R))
  40       (h : checkpointTrace inst program accounts data rent r [] = .ok ((.Ok (),s),log)) :
  41       SourceLog inst program accounts .checkpoint log
  42   | deposit (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (log : List (Entry R))
  43       (h : depositTrace inst program accounts data rent r [] = .ok ((.Ok (),s),log)) :
  44       SourceLog inst program accounts .deposit log
  45   | terminal (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R) (log : List (Entry R))
  46       (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log)) :
  47       SourceLog inst program accounts .terminal log
  48 
  49 /-- Source facts for EVERY WRITE constructor in each successful computed
  50 handler log. Bounds use the source-observed/created length; exact length
  51 provenance is retained by the four handler-specific theorems. -/
  52 theorem every_write_source {R : Type}
  53     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  54     (inst : processor.PoolCpiRuntimeV1 R) (program system : solana_pubkey.Pubkey)
  55     (accounts : Slice solana_account_info.AccountInfo) (kind : HandlerKind) (log : List (Entry R))
  56     (systemId : solana_sdk_ids.system_program.id = .ok system)
  57     (source : SourceLog inst program accounts kind log)
  58     (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
  59     (answer : core.result.Result Unit solana_program_error.ProgramError)
  60     (member : .WRITE a start stop bytes answer ∈ log) :
  61     ∃ (index len : Usize) (role : DataRole),
  62       RoleIndex kind role index ∧ Slice.index_usize accounts index = .ok a ∧
  63       (a.owner = program ∨ a.owner = system) ∧ Checked len start stop bytes ∧
  64       answer = .Ok () ∧ account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()) := by
  65   cases source with
  66   | «initialize» data rent r s log h =>
  67     obtain ⟨created,master,lanes,pre,writes,_,_,logEq,facts⟩ :=
  68       initialize_source_facts eqRow inst program system accounts data rent r s log systemId h
  69     rw [logEq] at member
  70     rcases List.mem_append.mp member with old | write
  71     · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
  72       cases bad
  73     · obtain ⟨slot,index,len,bound,hidx,input,owner,_,range,answerEq,success⟩ :=
  74         facts a start stop bytes answer write
  75       have same : index = slot := Result.ok_injective (hidx.symm.trans (initialize_index slot bound))
  76       have values := congrArg UScalar.val same
  77       by_cases zero : slot.val = 0
  78       · exact ⟨index,len,.master,by dsimp only [RoleIndex]; omega,input,owner,range,answerEq,success⟩
  79       · exact ⟨index,len,.lane,by dsimp only [RoleIndex]; omega,input,owner,range,answerEq,success⟩
  80   | checkpoint data rent r s log h =>
  81     obtain ⟨ma,ca,cs,ms,ci,mi,pre,masterInput,checkpointInput,masterOwner,checkpointOwner,
  82       _,rc,rm,logEq,wc,wm⟩ := checkpoint_source_facts eqRow inst program system accounts data rent r s log systemId h
  83     rw [logEq] at member
  84     simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  85     rcases member with old | checkpoint | master
  86     · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
  87       cases bad
  88     · cases checkpoint
  89       exact ⟨pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX,cs,.checkpoint,
  90         by simp [RoleIndex,pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX],checkpointInput,checkpointOwner,rc,rfl,wc⟩
  91     · cases master
  92       exact ⟨pair_forest.FOREST_MASTER_ACCOUNT_INDEX,ms,.master,
  93         by simp [RoleIndex,pair_forest.FOREST_MASTER_ACCOUNT_INDEX],masterInput,Or.inl masterOwner,rm,rfl,wm⟩
  94   | deposit data rent r s log h =>
  95     obtain ⟨la,pa,pi,ll,pl,created,laneInput,pageInput,pageIndices,laneOwner,pageOwner,_,_,facts⟩ :=
  96       deposit_source_facts eqRow inst program system accounts data rent r s log systemId h
  97     obtain ⟨which,answerEq,success⟩ := facts a start stop bytes answer member
  98     rcases which with ⟨rfl,range⟩ | ⟨rfl,range⟩
  99     · exact ⟨pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX,ll,.lane,
 100         by simp [RoleIndex,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX],laneInput,Or.inl laneOwner,range,answerEq,success⟩
 101     · exact ⟨pi,pl,.page,pageIndices,pageInput,pageOwner,range,answerEq,success⟩
 102   | terminal data slot rent r s log h =>
 103     obtain ⟨la,pa,ma,pi,mi,ll,pl,ml,created,laneInput,pageInput,markerInput,pageIndices,markerIndices,
 104       laneOwner,pageOwner,markerOwner,_,_,_,facts⟩ :=
 105       terminal_source_facts eqRow inst program system accounts data slot rent r s log systemId h
 106     obtain ⟨which,answerEq,success⟩ := facts a start stop bytes answer member
 107     rcases which with ⟨rfl,range⟩ | ⟨rfl,range⟩ | ⟨rfl,range⟩
 108     · exact ⟨2#usize,ll,.lane,rfl,laneInput,Or.inl laneOwner,range,answerEq,success⟩
 109     · exact ⟨pi,pl,.page,pageIndices,pageInput,Or.inl pageOwner,range,answerEq,success⟩
 110     · exact ⟨mi,ml,.marker,markerIndices,markerInput,markerOwner,range,answerEq,success⟩
 111 
 112 /-- The named entry-owner clause remains pending exactly as P1-ACC round 34.
 113 Canonical Pool/System/Token identities are distinct target-program facts.
 114 No prefix, endpoint or configuration-preservation premise is used. -/
 115 theorem every_write_ne_vault {R : Type}
 116     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
 117     (inst : processor.PoolCpiRuntimeV1 R) (program system token vault : solana_pubkey.Pubkey)
 118     (accounts : Slice solana_account_info.AccountInfo) (kind : HandlerKind) (log : List (Entry R))
 119     (systemId : solana_sdk_ids.system_program.id = .ok system)
 120     (source : SourceLog inst program accounts kind log)
 121     (root : AspisRefine.Payment.Execution21) (entryOwner : Primitive3.EntryOwner accounts root)
 122     (vaultOwner : (root.pre vault).copied_owner = token)
 123     (poolDistinct : program ≠ token) (systemDistinct : system ≠ token)
 124     (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
 125     (answer : core.result.Result Unit solana_program_error.ProgramError)
 126     (member : .WRITE a start stop bytes answer ∈ log) : a.key ≠ vault := by
 127   obtain ⟨index,len,role,_,input,owner,_,_,_⟩ :=
 128     every_write_source eqRow inst program system accounts kind log systemId source a start stop bytes answer member
 129   exact admitted_input_ne_vault accounts root entryOwner index a input program system token vault
 130     vaultOwner poolDistinct systemDistinct owner
 131 
 132 set_option pp.fullNames true
 133 set_option pp.piBinderNames true
 134 #check @every_write_source
 135 #check @every_write_ne_vault
 136 #print axioms every_write_source
 137 #print axioms every_write_ne_vault
 138 end AspisRefine.Pool.VaultConfig.Write6
 139 end
```

```text
@AspisRefine.Pool.VaultConfig.Write6.every_write_source : ∀ {R : Type}
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program system : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (kind : AspisRefine.Pool.VaultConfig.Write6.HandlerKind) (log : List (AspisRefine.Pool.Combined30.Entry R))
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (source : AspisRefine.Pool.VaultConfig.Write6.SourceLog inst program accounts kind log)
  (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError)
  (member : AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ log),
  ∃ index len role,
    AspisRefine.Pool.VaultConfig.Write6.RoleIndex kind role index ∧
      accounts.index_usize index = Aeneas.Std.Result.ok a ∧
        (a.owner = program ∨ a.owner = system) ∧
          AspisRefine.Pool.VaultConfig.Write6.Checked len start stop bytes ∧
            answer = Aeneas.Std.core.result.Result.Ok () ∧
              AspisX2.account_write.write_account_data_v1 a start stop bytes =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
@AspisRefine.Pool.VaultConfig.Write6.every_write_ne_vault : ∀ {R : Type}
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program system token vault : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (kind : AspisRefine.Pool.VaultConfig.Write6.HandlerKind) (log : List (AspisRefine.Pool.Combined30.Entry R))
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (source : AspisRefine.Pool.VaultConfig.Write6.SourceLog inst program accounts kind log)
  (root : AspisRefine.Payment.Execution21)
  (entryOwner : AspisRefine.Pool.VaultConfig.Primitive3.EntryOwner accounts root)
  (vaultOwner : (root.pre vault).copied_owner = token) (poolDistinct : program ≠ token)
  (systemDistinct : system ≠ token) (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize)
  (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError)
  (member : AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ log), a.key ≠ vault
'AspisRefine.Pool.VaultConfig.Write6.every_write_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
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
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultConfig.Write6.every_write_ne_vault' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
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
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]

```

## AspisVaultWriteCheckpoint6.lean

SHA256 `77821cec571c0b7a006b6f539574c45722e66a97ecf8ae62060c7c09973756f5`; final receipt `VAULT-CONFIG-r6-checkpoint-03`.

```lean
   1 import AspisVaultWriteLogRanges6
   2 import AspisVaultWriteOwnership6
   3 import AspisStateHandlerLogs5
   4 
   5 noncomputable section
   6 namespace AspisRefine.Pool.VaultConfig.Write6
   7 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30
   8 open AspisRefine.State.Log5
   9 open aspis_statement.pool_v1.pair_forest_accounts
  10 
  11 theorem checkpoint_planned_master_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  12     (program : solana_pubkey.Pubkey) (ma ca : solana_account_info.AccountInfo)
  13     (lanes : Slice solana_account_info.AccountInfo)
  14     (plan : pair_forest.PlannedPairForestCheckpointAccountsV1)
  15     (h : pair_forest.plan_pair_forest_checkpoint_accounts_v1 program ma lanes ca = .ok (.Ok plan)) :
  16     ma.owner = program := by
  17   unfold pair_forest.plan_pair_forest_checkpoint_accounts_v1 at h
  18   trace_steps h
  19   all_goals
  20     have decoded : ∃ master, pair_forest.decode_checkpoint_master_box_v1 program ma = .ok (.Ok master) := by exact ⟨_,by assumption⟩
  21     obtain ⟨master,decoded⟩ := decoded
  22     unfold pair_forest.decode_checkpoint_master_box_v1 at decoded
  23     trace_steps decoded
  24     all_goals exact decoded_master_owner eqRow program ma true _ (by assumption)
  25 
  26 /-- Every successful COMPUTED AS8C log consists of Pool calls followed by
  27 exactly the checkpoint and master WRITE. Original input owners and both
  28 source range guards are derived, not assumed. -/
  29 theorem checkpoint_source_facts {R : Type}
  30     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  31     (inst : processor.PoolCpiRuntimeV1 R) (program system : solana_pubkey.Pubkey)
  32     (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  33     (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
  34     (systemId : solana_sdk_ids.system_program.id = .ok system)
  35     (h : checkpointTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
  36     ∃ (ma ca : solana_account_info.AccountInfo) (cs ms : Usize)
  37       (ci : Array U8 192#usize) (mi : Array U8 384#usize) (pre : List (CallRecord R)),
  38       Slice.index_usize accounts pair_forest.FOREST_MASTER_ACCOUNT_INDEX = .ok ma ∧
  39       Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok ca ∧
  40       ma.owner = program ∧ (ca.owner = program ∨ ca.owner = system) ∧
  41       pair_forest.account_data_len_v1 ma = .ok (.Ok ms) ∧
  42       Checked cs 0#usize POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES (Array.to_slice ci) ∧
  43       Checked ms 0#usize POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES (Array.to_slice mi) ∧
  44       out = pre.map Entry.pool ++ [
  45         .WRITE ca 0#usize POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES (Array.to_slice ci) (.Ok ()),
  46         .WRITE ma 0#usize POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES (Array.to_slice mi) (.Ok ())] ∧
  47       account_write.write_account_data_v1 ca 0#usize POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
  48         (Array.to_slice ci) = .ok (.Ok ()) ∧
  49       account_write.write_account_data_v1 ma 0#usize POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
  50         (Array.to_slice mi) = .ok (.Ok ()) := by
  51   unfold checkpointTrace at h
  52   trace_steps h
  53   all_goals
  54     try casesm* _ × _
  55     trace_steps h
  56     have he := Result.ok_injective h
  57     try casesm* _ × _
  58     cases he
  59     try casesm* Unit
  60     simp only [Aeneas.Std.lift,Result.ok.injEq] at *
  61     subst_vars
  62     obtain ⟨ms,readMaster,fitC,fitM,wc,wm,writes⟩ :=
  63       checkpoint_suffix (R := R) _ _ _ _ _ _ _ (by assumption)
  64     unfold create_checkpoint_account_if_needed_v1Trace at *
  65     obtain ⟨pre,source,logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
  66     simp only [List.nil_append] at logEq
  67     refine ⟨_,_,_,ms,_,_,pre,by assumption,by assumption,?_,?_,readMaster,
  68       range_facts _ _ _ _ fitC,range_facts _ _ _ _ fitM,?_,wc,wm⟩
  69     · exact checkpoint_planned_master_owner eqRow program _ _ _ _ (by assumption)
  70     · exact fresh_input_owner eqRow _ program _ system _ _ systemId (by assumption)
  71     · exact writes.trans (congrArg (fun log => log ++ _) logEq)
  72 
  73 set_option pp.fullNames true
  74 set_option pp.piBinderNames true
  75 #check @checkpoint_planned_master_owner
  76 #check @checkpoint_source_facts
  77 #print axioms checkpoint_planned_master_owner
  78 #print axioms checkpoint_source_facts
  79 end AspisRefine.Pool.VaultConfig.Write6
  80 end
```

```text
AspisRefine.Pool.VaultConfig.Write6.checkpoint_planned_master_owner : ∀
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (program : solana_pubkey.Pubkey)
  (ma ca : AspisX2.solana_account_info.AccountInfo) (lanes : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (plan : AspisX2.pair_forest.PlannedPairForestCheckpointAccountsV1)
  (h :
    AspisX2.pair_forest.plan_pair_forest_checkpoint_accounts_v1 program ma lanes ca =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan)),
  ma.owner = program
@AspisRefine.Pool.VaultConfig.Write6.checkpoint_source_facts : ∀ {R : Type}
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program system : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (out : List (AspisRefine.Pool.Combined30.Entry R))
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (h :
    AspisRefine.State.Log5.checkpointTrace inst program accounts data rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), out)),
  ∃ ma ca cs ms ci mi pre,
    accounts.index_usize AspisX2.pair_forest.FOREST_MASTER_ACCOUNT_INDEX = Aeneas.Std.Result.ok ma ∧
      accounts.index_usize AspisX2.pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = Aeneas.Std.Result.ok ca ∧
        ma.owner = program ∧
          (ca.owner = program ∨ ca.owner = system) ∧
            AspisX2.pair_forest.account_data_len_v1 ma = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ms) ∧
              AspisRefine.Pool.VaultConfig.Write6.Checked cs 0#usize
                  AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
                  ci.to_slice ∧
                AspisRefine.Pool.VaultConfig.Write6.Checked ms 0#usize
                    AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
                    mi.to_slice ∧
                  out =
                      List.map AspisRefine.Pool.Combined30.Entry.pool pre ++
                        [AspisRefine.Pool.Combined30.Entry.WRITE ca 0#usize
                            AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
                            ci.to_slice (Aeneas.Std.core.result.Result.Ok ()),
                          AspisRefine.Pool.Combined30.Entry.WRITE ma 0#usize
                            AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
                            mi.to_slice (Aeneas.Std.core.result.Result.Ok ())] ∧
                    AspisX2.account_write.write_account_data_v1 ca 0#usize
                          AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
                          ci.to_slice =
                        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
                      AspisX2.account_write.write_account_data_v1 ma 0#usize
                          AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
                          mi.to_slice =
                        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisRefine.Pool.VaultConfig.Write6.checkpoint_planned_master_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.checkpoint_source_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]

```

## AspisVaultWriteDeposit6.lean

SHA256 `bc8964b991a348991004d8964766d9921388855a63a4f2086cc4a4384785f2f1`; final receipt `VAULT-CONFIG-r6-deposit-03`.

```lean
   1 import AspisVaultWriteLoads6
   2 import AspisVaultWriteLogRanges6
   3 import AspisStateHandlerLogs5
   4 
   5 noncomputable section
   6 namespace AspisRefine.Pool.VaultConfig.Write6
   7 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30
   8 open AspisRefine.State.Log5
   9 
  10 theorem deposit_page_write_index (mode : pair_forest.PairForestDepositPageModeV1)
  11     (writable : Usize) (key : solana_pubkey.Pubkey) (inputs : pair_forest.DepositInputsV1)
  12     (index : Usize) (write : pair_forest.RootPageWriteV1) (error : error.PoolV1ProgramError)
  13     (h : pair_forest.deposit_page_write_v1 mode writable key inputs = .ok (index,write,error)) :
  14     index = writable := by
  15   cases mode <;> unfold pair_forest.deposit_page_write_v1 at h
  16   all_goals
  17     trace_steps h
  18     have hi := congrArg Prod.fst (Result.ok_injective h)
  19     exact hi.symm
  20 
  21 open Lean Meta Elab Tactic in
  22 elab "name_deposit_stage6" wiName:ident crName:ident moName:ident inpName:ident iniName:ident finName:ident : tactic => withMainContext do
  23   for decl in ← getLCtx do
  24     let ty := (← instantiateMVars decl.type).consumeMData
  25     unless ty.isAppOfArity ``Eq 3 do continue
  26     let lhs := ty.getAppArgs[1]!.consumeMData
  27     unless lhs.isAppOf ``depositWrites do continue
  28     let args := lhs.getAppArgs
  29     let wi ← Term.exprToSyntax args[2]!
  30     let cr ← Term.exprToSyntax args[3]!
  31     let mo ← Term.exprToSyntax args[4]!
  32     let inp ← Term.exprToSyntax args[5]!
  33     let ini ← Term.exprToSyntax args[6]!
  34     let ret := ty.getAppArgs[2]!.getAppArgs.back!
  35     let answer ← whnf (← mkAppM ``Prod.fst #[ret])
  36     unless answer.isAppOf ``core.result.Result.Ok do continue
  37     let fin ← Term.exprToSyntax (← mkAppM ``Prod.snd #[ret])
  38     evalTactic (← `(tactic|
  39       (let $wiName := $wi
  40        let $crName := $cr
  41        let $moName := $mo
  42        let $inpName := $inp
  43        let $iniName := $ini
  44        let $finName := $fin)))
  45     return
  46   throwError "no actual deposit WRITE stage"
  47 
  48 /-- Every WRITE in the COMPUTED successful AS8D log targets its admitted
  49 lane or selected page and carries the checked range and source length read. -/
  50 theorem deposit_source_facts {R : Type}
  51     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  52     (inst : processor.PoolCpiRuntimeV1 R) (program system : solana_pubkey.Pubkey)
  53     (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  54     (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
  55     (systemId : solana_sdk_ids.system_program.id = .ok system)
  56     (h : depositTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
  57     ∃ (la pa : solana_account_info.AccountInfo) (pi ll pl : Usize) (created : Option Usize),
  58       Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la ∧
  59       Slice.index_usize accounts pi = .ok pa ∧ (pi.val = 2 ∨ pi.val = 3) ∧
  60       la.owner = program ∧ (pa.owner = program ∨ pa.owner = system) ∧
  61       pair_forest.account_data_len_v1 la = .ok (.Ok ll) ∧
  62       pair_forest.created_or_account_data_len_v1 created pa = .ok (.Ok pl) ∧
  63       ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out →
  64         (((a = la ∧ Checked ll start stop bytes) ∨ (a = pa ∧ Checked pl start stop bytes)) ∧
  65           answer = .Ok () ∧ account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())) := by
  66   unfold depositTrace at h
  67   repeat' (trace_steps h; casesm _ × _)
  68   all_goals trace_steps h
  69   all_goals
  70     have he := Result.ok_injective h
  71     try casesm* _ × _
  72     cases he
  73     try casesm* Unit
  74     simp only [Aeneas.Std.lift,Result.ok.injEq] at *
  75     subst_vars
  76     name_deposit_stage6 writtenIndex createdLength selectedMode loadedInputs initialWrites finalWrites
  77     obtain ⟨la,pi,pw,pe,pa,ll,pl,hla,hpage,hpa,hll,hpl,facts⟩ :=
  78       deposit_log_ranges accounts writtenIndex createdLength selectedMode loadedInputs initialWrites finalWrites (by assumption)
  79     obtain ⟨laneInput,laneIndex,laneOwner⟩ := deposit_loaded_lane_owner eqRow program accounts data loadedInputs (by assumption)
  80     have laneEq := Result.ok_injective (laneIndex.symm.trans hla)
  81     have laneOwned : la.owner = program := by rw [← laneEq]; exact laneOwner
  82     obtain ⟨pageInput,pageIndex,pageOwner⟩ := deposit_page_input_owner eqRow program system accounts
  83       _ _ loadedInputs.lane loadedInputs.append.root_sequence selectedMode _ _ systemId (by assumption) (by assumption)
  84     unfold prepare_deposit_writable_page_v1Trace settle_deposit_transfer_v1Trace at *
  85     obtain ⟨pre,prepareSource,preEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
  86     obtain ⟨post,settleSource,postEq⟩ := collect_inv _ Entry.pool _ initialWrites _ _ (by assumption)
  87     have preparedIndex := prepared_deposit_page_index (logged inst) program accounts _ _ selectedMode rent
  88       _ _ writtenIndex createdLength prepareSource
  89     have selected : pi = selected_deposit_page selectedMode :=
  90       (deposit_page_write_index selectedMode writtenIndex la.key loadedInputs pi pw pe hpage).trans preparedIndex
  91     have pageIndex' : Slice.index_usize accounts pi = .ok pageInput := by rw [selected]; exact pageIndex
  92     have pageEq : pageInput = pa := Result.ok_injective (pageIndex'.symm.trans hpa)
  93     have pageOwned : pa.owner = program ∨ pa.owner = system := by rw [← pageEq]; exact pageOwner
  94     have logPrefixEq : initialWrites = (pre ++ post).map Entry.pool := by
  95       rw [postEq,preEq]
  96       simp only [List.nil_append,List.map_append]
  97     refine ⟨la,pa,pi,ll,pl,createdLength,hla,hpa,?_,laneOwned,pageOwned,hll,hpl,?_⟩
  98     · rw [selected]
  99       cases selectedMode <;> simp [selected_deposit_page,pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX]
 100     · intro a start stop bytes answer member
 101       rcases facts a start stop bytes answer member with old | good
 102       · rw [logPrefixEq] at old
 103         obtain ⟨call,_,bad⟩ := List.mem_map.mp old
 104         cases bad
 105       · exact good
 106 
 107 set_option pp.fullNames true
 108 set_option pp.piBinderNames true
 109 #check @deposit_page_write_index
 110 #check @deposit_source_facts
 111 #print axioms deposit_page_write_index
 112 #print axioms deposit_source_facts
 113 end AspisRefine.Pool.VaultConfig.Write6
 114 end
```

```text
AspisVaultWriteDeposit6.lean:74:15: warning: This simp argument is unused:
  Aeneas.Std.lift

Hint: Omit it from the simp argument list.
  [apply] simp only [Result.ok.injEq] at *

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisVaultWriteDeposit6.lean:68:2: warning: Unused tactic linter: `all_goals trace_steps h` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
AspisVaultWriteDeposit6.lean:71:8: warning: Unused tactic linter: `casesm* _ × _` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
AspisVaultWriteDeposit6.lean:75:4: warning: Unused tactic linter: `subst_vars` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
AspisRefine.Pool.VaultConfig.Write6.deposit_page_write_index : ∀
  (mode : AspisX2.pair_forest.PairForestDepositPageModeV1) (writable : Aeneas.Std.Usize) (key : solana_pubkey.Pubkey)
  (inputs : AspisX2.pair_forest.DepositInputsV1) (index : Aeneas.Std.Usize)
  (write : AspisX2.pair_forest.RootPageWriteV1) (error : AspisX2.error.PoolV1ProgramError)
  (h : AspisX2.pair_forest.deposit_page_write_v1 mode writable key inputs = Aeneas.Std.Result.ok (index, write, error)),
  index = writable
@AspisRefine.Pool.VaultConfig.Write6.deposit_source_facts : ∀ {R : Type}
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program system : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (out : List (AspisRefine.Pool.Combined30.Entry R))
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (h :
    AspisRefine.State.Log5.depositTrace inst program accounts data rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), out)),
  ∃ la pa pi ll pl created,
    accounts.index_usize AspisX2.pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = Aeneas.Std.Result.ok la ∧
      accounts.index_usize pi = Aeneas.Std.Result.ok pa ∧
        (↑pi = 2 ∨ ↑pi = 3) ∧
          la.owner = program ∧
            (pa.owner = program ∨ pa.owner = system) ∧
              AspisX2.pair_forest.account_data_len_v1 la = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ll) ∧
                AspisX2.pair_forest.created_or_account_data_len_v1 created pa =
                    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok pl) ∧
                  ∀ (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize)
                    (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
                    (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
                    AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ out →
                      (a = la ∧ AspisRefine.Pool.VaultConfig.Write6.Checked ll start stop bytes ∨
                          a = pa ∧ AspisRefine.Pool.VaultConfig.Write6.Checked pl start stop bytes) ∧
                        answer = Aeneas.Std.core.result.Result.Ok () ∧
                          AspisX2.account_write.write_account_data_v1 a start stop bytes =
                            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisRefine.Pool.VaultConfig.Write6.deposit_page_write_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_pubkey.Pubkey.to_bytes]
'AspisRefine.Pool.VaultConfig.Write6.deposit_source_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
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
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]

```

## AspisVaultWriteFacts6.lean

SHA256 `a26d407fb55e6a3c2dd1ab0f23e146ebc6e7c8873f38689d5e3f01c8216d4685`; final receipt `VAULT-CONFIG-r6-facts-06`.

```lean
   1 import AspisStateWriteLogs5
   2 import AspisVaultPrimitive3
   3 import AspisPoolWithdrawalDelta
   4 import AspisPoolWriteRanges
   5 
   6 /-! Round 6. Source checks and exact WRITE suffixes. These are source-helper
   7 results; a source length is not identified with a physical prefix by naming it. -/
   8 set_option linter.unusedSimpArgs false
   9 noncomputable section
  10 namespace AspisRefine.Pool.VaultConfig.Write6
  11 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30
  12 open AspisRefine.State.Log5
  13 
  14 theorem program_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  15     (account : solana_account_info.AccountInfo) (program : solana_pubkey.Pubkey)
  16     (writable : Bool)
  17     (h : history.require_program_account account program writable = .ok (.Ok ())) :
  18     account.owner = program := by
  19   classical
  20   unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  21   by_contra different
  22   simp [history.require_program_account, core.cmp.impls.PartialEqShared.ne,
  23     core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
  24     solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey, eqRow,
  25     decide_eq_false different, Aeneas.Std.bind_tc_eq, bind_ok, Bool.not_false, ite_true] at h
  26 
  27 theorem checked_copy_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  28     (account : solana_account_info.AccountInfo) (copy : account_write.AccountCopyV1)
  29     (program : solana_pubkey.Pubkey) (size : Usize) (rent : solana_rent.Rent)
  30     (h : pair_forest.require_program_owned_zeroed_copy_v1 account copy program size rent = .ok (.Ok ())) :
  31     copy.copied_owner = program := by
  32   classical
  33   unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  34   by_contra different
  35   simp [pair_forest.require_program_owned_zeroed_copy_v1,
  36     history.require_program_account_owner_v1, core.cmp.impls.PartialEqShared.ne,
  37     core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
  38     solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey, eqRow,
  39     decide_eq_false different, Aeneas.Std.bind_tc_eq, bind_ok, Bool.not_false, ite_true,
  40     core.result.Result.Insts.CoreOpsTry.branch,
  41     core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  42     core.convert.FromSame] at h
  43 
  44 theorem zeroed_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  45     (account : solana_account_info.AccountInfo) (program : solana_pubkey.Pubkey)
  46     (size : Usize) (rent : solana_rent.Rent)
  47     (h : pair_forest.require_program_owned_zeroed account program size rent = .ok (.Ok ())) :
  48     account.owner = program := by
  49   classical
  50   unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  51   by_contra different
  52   simp [pair_forest.require_program_owned_zeroed, history.require_program_account,
  53     core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.trait_default,
  54     core.cmp.PartialEq.ne.default, solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey,
  55     eqRow, decide_eq_false different, Aeneas.Std.bind_tc_eq, bind_ok, Bool.not_false, ite_true,
  56     core.result.Result.Insts.CoreOpsTry.branch,
  57     core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  58     core.convert.FromSame] at h
  59 
  60 /-- A fresh target's ORIGINAL metadata is Pool- or System-owned. The source
  61 does not change AccountInfo.owner when the CPI returns a refreshed copy. -/
  62 theorem fresh_input_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  63     (account : solana_account_info.AccountInfo) (program expected system : solana_pubkey.Pubkey)
  64     (size : Usize) (preparation : processor.FreshPdaPreparationV1)
  65     (systemId : solana_sdk_ids.system_program.id = .ok system)
  66     (h : processor.plan_fresh_program_pda account program expected size = .ok (.Ok preparation)) :
  67     account.owner = program ∨ account.owner = system := by
  68   classical
  69   unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  70   by_cases hp : account.owner = program
  71   · exact Or.inl hp
  72   by_cases hs : account.owner = system
  73   · exact Or.inr hs
  74   exfalso
  75   unfold processor.plan_fresh_program_pda at h
  76   simp only [eqRow, systemId, decide_eq_false hp, decide_eq_false hs, bind_ok,
  77     Bool.false_eq_true, ite_false] at h
  78   accepted_steps h
  79 
  80 /-- The checked subtraction, including its no-wrap proof, is reused from
  81 write_range_checked; this result is width-generic. -/
  82 theorem range_facts (len start stop : Usize) (bytes : Slice U8)
  83     (h : pair_forest.write_range_fits_v1 len start stop (Slice.len bytes) = .ok true) :
  84     start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧ stop.val ≤ len.val := by
  85   simpa only [Slice.len, Usize.ofNatCore_val_eq] using
  86     write_range_checked len start stop (Slice.len bytes) h
  87 
  88 /-- AS8C's source order is CHECKPOINT (192), then MASTER (384).
  89 The checkpoint is a separate source type, not a root-history page. -/
  90 theorem checkpoint_suffix {R : Type}
  91     (checkpoint master : solana_account_info.AccountInfo) (size : Usize)
  92     (ci : Array U8 192#usize) (mi : Array U8 384#usize)
  93     (initial out : List (Entry R))
  94     (h : checkpointWrites checkpoint master size ci mi initial = .ok (.Ok (),out)) :
  95     ∃ masterSize,
  96       pair_forest.account_data_len_v1 master = .ok (.Ok masterSize) ∧
  97       pair_forest.write_range_fits_v1 size 0#usize
  98         aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
  99         (Slice.len (Array.to_slice ci)) = .ok true ∧
 100       pair_forest.write_range_fits_v1 masterSize 0#usize
 101         aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
 102         (Slice.len (Array.to_slice mi)) = .ok true ∧
 103       account_write.write_account_data_v1 checkpoint 0#usize
 104         aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
 105         (Array.to_slice ci) = .ok (.Ok ()) ∧
 106       account_write.write_account_data_v1 master 0#usize
 107         aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
 108         (Array.to_slice mi) = .ok (.Ok ()) ∧
 109       out = initial ++ [
 110         .WRITE checkpoint 0#usize
 111           aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
 112           (Array.to_slice ci) (.Ok ()),
 113         .WRITE master 0#usize
 114           aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
 115           (Array.to_slice mi) (.Ok ())] := by
 116   unfold checkpointWrites write emit at h
 117   simp only [Aeneas.Std.lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
 118   trace_steps h
 119   all_goals
 120     casesm* Unit
 121     have he := Result.ok_injective h
 122     cases he
 123     refine ⟨_,by assumption,by assumption,by assumption,by assumption,by assumption,?_⟩
 124     simp only [List.append_assoc]
 125     rfl
 126 
 127 set_option pp.fullNames true
 128 set_option pp.piBinderNames true
 129 #check @program_owner
 130 #check @checked_copy_owner
 131 #check @zeroed_owner
 132 #check @fresh_input_owner
 133 #check @range_facts
 134 #check @checkpoint_suffix
 135 #print axioms program_owner
 136 #print axioms checked_copy_owner
 137 #print axioms zeroed_owner
 138 #print axioms fresh_input_owner
 139 #print axioms range_facts
 140 #print axioms checkpoint_suffix
 141 end AspisRefine.Pool.VaultConfig.Write6
 142 end
```

```text
AspisRefine.Pool.VaultConfig.Write6.program_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (account : AspisX2.solana_account_info.AccountInfo) (program : solana_pubkey.Pubkey) (writable : Bool)
  (h :
    AspisX2.history.require_program_account account program writable =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  account.owner = program
AspisRefine.Pool.VaultConfig.Write6.checked_copy_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (account : AspisX2.solana_account_info.AccountInfo) (copy : AspisX2.account_write.AccountCopyV1)
  (program : solana_pubkey.Pubkey) (size : Aeneas.Std.Usize) (rent : AspisX2.solana_rent.Rent)
  (h :
    AspisX2.pair_forest.require_program_owned_zeroed_copy_v1 account copy program size rent =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  copy.copied_owner = program
AspisRefine.Pool.VaultConfig.Write6.zeroed_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (account : AspisX2.solana_account_info.AccountInfo) (program : solana_pubkey.Pubkey) (size : Aeneas.Std.Usize)
  (rent : AspisX2.solana_rent.Rent)
  (h :
    AspisX2.pair_forest.require_program_owned_zeroed account program size rent =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  account.owner = program
AspisRefine.Pool.VaultConfig.Write6.fresh_input_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (account : AspisX2.solana_account_info.AccountInfo) (program expected system : solana_pubkey.Pubkey)
  (size : Aeneas.Std.Usize) (preparation : AspisX2.processor.FreshPdaPreparationV1)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (h :
    AspisX2.processor.plan_fresh_program_pda account program expected size =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok preparation)),
  account.owner = program ∨ account.owner = system
AspisRefine.Pool.VaultConfig.Write6.range_facts : ∀ (len start stop : Aeneas.Std.Usize)
  (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (h : AspisX2.pair_forest.write_range_fits_v1 len start stop bytes.len = Aeneas.Std.Result.ok Bool.true),
  ↑start ≤ ↑stop ∧ ↑stop - ↑start = (↑bytes).length ∧ ↑stop ≤ ↑len
@AspisRefine.Pool.VaultConfig.Write6.checkpoint_suffix : ∀ {R : Type}
  (checkpoint master : AspisX2.solana_account_info.AccountInfo) (size : Aeneas.Std.Usize)
  (ci : Aeneas.Std.Array Aeneas.Std.U8 192#usize) (mi : Aeneas.Std.Array Aeneas.Std.U8 384#usize)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.checkpointWrites checkpoint master size ci mi initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  ∃ masterSize,
    AspisX2.pair_forest.account_data_len_v1 master =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok masterSize) ∧
      AspisX2.pair_forest.write_range_fits_v1 size 0#usize
            AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
            ci.to_slice.len =
          Aeneas.Std.Result.ok Bool.true ∧
        AspisX2.pair_forest.write_range_fits_v1 masterSize 0#usize
              AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
              mi.to_slice.len =
            Aeneas.Std.Result.ok Bool.true ∧
          AspisX2.account_write.write_account_data_v1 checkpoint 0#usize
                AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
                ci.to_slice =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
            AspisX2.account_write.write_account_data_v1 master 0#usize
                  AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
                  mi.to_slice =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
              out =
                initial ++
                  [AspisRefine.Pool.Combined30.Entry.WRITE checkpoint 0#usize
                      AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
                      ci.to_slice (Aeneas.Std.core.result.Result.Ok ()),
                    AspisRefine.Pool.Combined30.Entry.WRITE master 0#usize
                      AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
                      mi.to_slice (Aeneas.Std.core.result.Result.Ok ())]
'AspisRefine.Pool.VaultConfig.Write6.program_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
'AspisRefine.Pool.VaultConfig.Write6.checked_copy_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_rent.Rent.is_exempt,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
'AspisRefine.Pool.VaultConfig.Write6.zeroed_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.fresh_input_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_sdk_ids.system_program.id,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.range_facts' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Pool.VaultConfig.Write6.checkpoint_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]

```

## AspisVaultWriteIndex6.lean

SHA256 `e0f67eb9e41984ca63c4739226b77c03ffe5068f02052bc312a357c2cf90fcdb`; final receipt `VAULT-CONFIG-r6-index-03`.

```lean
   1 import AspisVaultWriteFacts6
   2 
   3 set_option linter.unusedSimpArgs false
   4 namespace AspisRefine.Pool.VaultConfig.Write6
   5 open Aeneas Aeneas.Std AspisX2
   6 
   7 theorem small_add (x y : Usize) (h : x.val + y.val ≤ 65535) :
   8     (Usize.wrapping_add x y).val = x.val + y.val := by
   9   rw [Usize.wrapping_add_val_eq]
  10   apply Nat.mod_eq_of_lt
  11   have size : 65535 < UScalar.size UScalarTy.Usize := UScalar.hSize 65535#usize
  12   omega
  13 
  14 theorem ordered_sub (x y : Usize) (h : y.val ≤ x.val) :
  15     (Usize.wrapping_sub x y).val = x.val - y.val := by
  16   rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
  17   have bound := x.hBounds
  18   have ybound := y.hBounds
  19   have sum : x.val + (2 ^ UScalarTy.Usize.numBits - y.val) =
  20       (x.val - y.val) + 2 ^ UScalarTy.Usize.numBits := by omega
  21   rw [sum,Nat.add_mod]
  22   have small : x.val - y.val < 2 ^ UScalarTy.Usize.numBits := by omega
  23   simp only [Nat.mod_self,Nat.add_zero,Nat.mod_eq_of_lt small]
  24 
  25 /-- The source's add/sub index calculation is identity on all nine slots;
  26 both wrapping operations are proved not to wrap, without PlatformWord64. -/
  27 theorem initialize_index (slot : Usize) (bound : slot.val < 9) :
  28     pair_forest.initialize_created_account_index_v1 slot = .ok slot := by
  29   unfold pair_forest.initialize_created_account_index_v1
  30   split
  31   · rename_i zero
  32     subst slot
  33     unfold pair_forest.FOREST_MASTER_ACCOUNT_INDEX
  34     rfl
  35   · simp only [Aeneas.Std.lift,bind_tc_eq,bind_ok]
  36     congr 1
  37     apply UScalar.val_eq_imp
  38     unfold pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX
  39     have add : (Usize.wrapping_add 1#usize slot).val =
  40         1 + slot.val := small_add _ _ (by scalar_tac)
  41     rw [ordered_sub _ _ (by rw [add]; scalar_tac),add]
  42     scalar_tac
  43 
  44 theorem initialize_lane_index (lane slot : Usize) (bound : lane.val < 8)
  45     (next : slot.val = lane.val + 1) :
  46     Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane = slot := by
  47   apply UScalar.val_eq_imp
  48   unfold pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX
  49   rw [small_add _ _ (by scalar_tac)]
  50   scalar_tac
  51 
  52 #print axioms initialize_lane_index
  53 #print axioms small_add
  54 #print axioms ordered_sub
  55 #print axioms initialize_index
  56 end AspisRefine.Pool.VaultConfig.Write6
```

```text
'AspisRefine.Pool.VaultConfig.Write6.initialize_lane_index' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Pool.VaultConfig.Write6.small_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Pool.VaultConfig.Write6.ordered_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Pool.VaultConfig.Write6.initialize_index' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## AspisVaultWriteInit6.lean

SHA256 `40fe1fbd1cad8dd9c97439f27f9a82d81e69ec47ef2253d848823f8a647eb771`; final receipt `VAULT-CONFIG-r6-init-02`.

```lean
   1 import AspisVaultWriteLogRanges6
   2 import AspisVaultWriteOwnership6
   3 
   4 noncomputable section
   5 namespace AspisRefine.Pool.VaultConfig.Write6
   6 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
   7 
   8 theorem initialize_lane_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
   9     (program master system : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
  10     (id : U8) (prep : processor.FreshPdaPreparationV1) (bump : U8)
  11     (systemId : solana_sdk_ids.system_program.id = .ok system)
  12     (h : pair_forest.plan_initialize_lane_v1 program master a id = .ok (.Ok (prep,bump))) :
  13     a.owner = program ∨ a.owner = system := by
  14   unfold pair_forest.plan_initialize_lane_v1 at h
  15   simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
  16   trace_steps h
  17   all_goals exact fresh_input_owner eqRow a program _ system _ _ systemId (by assumption)
  18 
  19 open Lean Meta Elab Tactic in
  20 elab "initialize_owner_facts6" eqRow:ident system:ident systemId:ident : tactic => withMainContext do
  21   let eqExpr ← Term.elabTerm eqRow none
  22   let systemExpr ← Term.elabTerm system none
  23   let systemIdExpr ← Term.elabTerm systemId none
  24   let mut proofs : Array Expr := #[]
  25   for decl in ← getLCtx do
  26     let ty := (← instantiateMVars decl.type).consumeMData
  27     unless ty.isAppOfArity ``Eq 3 do continue
  28     let lhs := ty.getAppArgs[1]!.consumeMData
  29     let rhs := ty.getAppArgs[2]!.consumeMData
  30     unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
  31     let returned := rhs.getAppArgs.back!
  32     unless returned.isAppOf ``core.result.Result.Ok do continue
  33     let value := returned.getAppArgs.back!
  34     let args := lhs.getAppArgs
  35     let f := lhs.getAppFn.constName?
  36     if f == some ``processor.plan_fresh_program_pda then
  37       proofs := proofs.push (← mkAppM ``fresh_input_owner
  38         #[eqExpr,args[0]!,args[1]!,args[2]!,systemExpr,args[3]!,value,systemIdExpr,mkFVar decl.fvarId])
  39     if f == some ``pair_forest.plan_initialize_lane_v1 then
  40       let prep ← mkAppM ``Prod.fst #[value]
  41       let bump ← mkAppM ``Prod.snd #[value]
  42       proofs := proofs.push (← mkAppM ``initialize_lane_owner
  43         #[eqExpr,args[0]!,args[1]!,systemExpr,args[2]!,args[3]!,prep,bump,systemIdExpr,mkFVar decl.fvarId])
  44   if proofs.isEmpty then throwError "no successful source owner checks"
  45   let mut goal ← getMainGoal
  46   for proof in proofs do
  47     let pending ← goal.assert `sourceOwner (← inferType proof) proof
  48     let (_,next) ← pending.intro1
  49     goal := next
  50   replaceMainGoal [goal]
  51 
  52 theorem initialize_plan_owners (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  53     (program system : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  54     (plan : pair_forest.InitializePlanV1)
  55     (systemId : solana_sdk_ids.system_program.id = .ok system)
  56     (h : pair_forest.plan_initialize_accounts_v1 program accounts = .ok (.Ok plan)) :
  57     ∀ slot : Usize, slot.val < 9 → ∀ a,
  58       Slice.index_usize accounts slot = .ok a → a.owner = program ∨ a.owner = system := by
  59   unfold pair_forest.plan_initialize_accounts_v1 at h
  60   simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
  61   trace_steps h
  62   all_goals
  63     try casesm* _ × _
  64     simp only [Aeneas.Std.lift,Result.ok.injEq] at *
  65     subst_vars
  66     simp only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX,
  67 initialize_lane_index 0#usize 1#usize (by decide) (by rfl),
  68       initialize_lane_index 1#usize 2#usize (by decide) (by rfl),
  69       initialize_lane_index 2#usize 3#usize (by decide) (by rfl),
  70       initialize_lane_index 3#usize 4#usize (by decide) (by rfl),
  71       initialize_lane_index 4#usize 5#usize (by decide) (by rfl),
  72       initialize_lane_index 5#usize 6#usize (by decide) (by rfl),
  73       initialize_lane_index 6#usize 7#usize (by decide) (by rfl),
  74       initialize_lane_index 7#usize 8#usize (by decide) (by rfl)] at *
  75     initialize_owner_facts6 eqRow system systemId
  76     clear_write_tails6
  77     intro slot bound a input
  78     have casesSlot : slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 ∨ slot.val = 3 ∨
  79         slot.val = 4 ∨ slot.val = 5 ∨ slot.val = 6 ∨ slot.val = 7 ∨ slot.val = 8 := by omega
  80     rcases casesSlot with slotValue | slotValue | slotValue | slotValue | slotValue | slotValue | slotValue | slotValue | slotValue
  81     · have slotEq : slot = 0#usize := by apply UScalar.val_eq_imp; simpa using slotValue
  82       subst slot
  83       simp_all only [Result.ok.injEq]
  84     · have slotEq : slot = 1#usize := by apply UScalar.val_eq_imp; simpa using slotValue
  85       subst slot
  86       simp_all only [Result.ok.injEq]
  87     · have slotEq : slot = 2#usize := by apply UScalar.val_eq_imp; simpa using slotValue
  88       subst slot
  89       simp_all only [Result.ok.injEq]
  90     · have slotEq : slot = 3#usize := by apply UScalar.val_eq_imp; simpa using slotValue
  91       subst slot
  92       simp_all only [Result.ok.injEq]
  93     · have slotEq : slot = 4#usize := by apply UScalar.val_eq_imp; simpa using slotValue
  94       subst slot
  95       simp_all only [Result.ok.injEq]
  96     · have slotEq : slot = 5#usize := by apply UScalar.val_eq_imp; simpa using slotValue
  97       subst slot
  98       simp_all only [Result.ok.injEq]
  99     · have slotEq : slot = 6#usize := by apply UScalar.val_eq_imp; simpa using slotValue
 100       subst slot
 101       simp_all only [Result.ok.injEq]
 102     · have slotEq : slot = 7#usize := by apply UScalar.val_eq_imp; simpa using slotValue
 103       subst slot
 104       simp_all only [Result.ok.injEq]
 105     · have slotEq : slot = 8#usize := by apply UScalar.val_eq_imp; simpa using slotValue
 106       subst slot
 107       simp_all only [Result.ok.injEq]
 108 
 109 set_option pp.fullNames true
 110 set_option pp.piBinderNames true
 111 #check @initialize_lane_owner
 112 #check @initialize_plan_owners
 113 #print axioms initialize_lane_owner
 114 #print axioms initialize_plan_owners
 115 end AspisRefine.Pool.VaultConfig.Write6
 116 end
```

```text
AspisRefine.Pool.VaultConfig.Write6.initialize_lane_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (program master system : solana_pubkey.Pubkey) (a : AspisX2.solana_account_info.AccountInfo) (id : Aeneas.Std.U8)
  (prep : AspisX2.processor.FreshPdaPreparationV1) (bump : Aeneas.Std.U8)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (h :
    AspisX2.pair_forest.plan_initialize_lane_v1 program master a id =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (prep, bump))),
  a.owner = program ∨ a.owner = system
AspisRefine.Pool.VaultConfig.Write6.initialize_plan_owners : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (program system : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (plan : AspisX2.pair_forest.InitializePlanV1)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (h :
    AspisX2.pair_forest.plan_initialize_accounts_v1 program accounts =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan))
  (slot : Aeneas.Std.Usize),
  ↑slot < 9 →
    ∀ (a : AspisX2.solana_account_info.AccountInfo),
      accounts.index_usize slot = Aeneas.Std.Result.ok a → a.owner = program ∨ a.owner = system
'AspisRefine.Pool.VaultConfig.Write6.initialize_lane_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_sdk_ids.system_program.id,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.initialize_plan_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_sdk_ids.system_program.id,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]

```

## AspisVaultWriteInitializeHandler6.lean

SHA256 `1a1c20be94e9fb8e5864103945f86265b64db7c39095d6443fa1062039227410`; final receipt `VAULT-CONFIG-r6-initialize-02`.

```lean
   1 import AspisVaultWriteInit6
   2 import AspisStateHandlerLogs5
   3 
   4 noncomputable section
   5 namespace AspisRefine.Pool.VaultConfig.Write6
   6 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30
   7 open AspisRefine.State.Log5
   8 
   9 open Lean Meta Elab Tactic in
  10 elab "select_initialize_stage6" : tactic => withMainContext do
  11   for decl in ← getLCtx do
  12     let ty := (← instantiateMVars decl.type).consumeMData
  13     unless ty.isAppOfArity ``Eq 3 do continue
  14     let lhs := ty.getAppArgs[1]!.consumeMData
  15     unless lhs.isAppOf ``initializeWrites do continue
  16     let args := lhs.getAppArgs
  17     let created ← Term.exprToSyntax args[2]!
  18     let master ← Term.exprToSyntax args[3]!
  19     let lanes ← Term.exprToSyntax args[4]!
  20     evalTactic (← `(tactic| refine ⟨$created,$master,$lanes,?_⟩))
  21     return
  22   throwError "no actual initialize WRITE stage"
  23 
  24 /-- All COMPUTED successful AS8I WRITEs, with their actual admission and
  25 length provenance. Slot 0 is master, slots 1--8 are lanes. -/
  26 theorem initialize_source_facts {R : Type}
  27     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  28     (inst : processor.PoolCpiRuntimeV1 R) (program system : solana_pubkey.Pubkey)
  29     (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  30     (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
  31     (systemId : solana_sdk_ids.system_program.id = .ok system)
  32     (h : initializeTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
  33     ∃ (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
  34       (lanes : Slice (Array U8 768#usize)) (pre : List (CallRecord R)) (writes : List (Entry R)),
  35       pair_forest.require_initialize_accounts_zeroed_v1 program accounts created rent = .ok (.Ok ()) ∧
  36       initializeWrites accounts created master lanes (pre.map Entry.pool) = .ok (.Ok (),out) ∧
  37       out = pre.map Entry.pool ++ writes ∧
  38       ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ writes →
  39         ∃ slot index len,
  40           slot.val < 9 ∧
  41           pair_forest.initialize_created_account_index_v1 slot = .ok index ∧
  42           Slice.index_usize accounts index = .ok a ∧
  43           (a.owner = program ∨ a.owner = system) ∧
  44           pair_forest.initialize_data_len_v1 accounts created slot = .ok (.Ok len) ∧
  45           Checked len start stop bytes ∧ answer = .Ok () ∧
  46           account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()) := by
  47   unfold initializeTrace at h
  48   trace_steps h
  49   all_goals
  50     try casesm* _ × _
  51     trace_steps h
  52     have he := Result.ok_injective h
  53     try casesm* _ × _
  54     cases he
  55     try casesm* Unit
  56     simp only [Aeneas.Std.lift,Result.ok.injEq] at *
  57     subst_vars
  58     have owners := initialize_plan_owners eqRow program system accounts _ systemId (by assumption)
  59     obtain ⟨writes,writeEq,facts⟩ := initialize_log_ranges (R := R) _ _ _ _ _ _ (by assumption)
  60     unfold create_initialize_accounts_v1Trace at *
  61     obtain ⟨pre,source,logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
  62     simp only [List.nil_append] at logEq
  63     select_initialize_stage6
  64     refine ⟨pre,writes,by assumption,?_,?_,?_⟩
  65     · rw [← logEq]
  66       assumption
  67     · exact writeEq.trans (congrArg (fun log => log ++ _) logEq)
  68     · intro a start stop bytes answer member
  69       obtain ⟨slot,index,len,bound,hidx,input,read,range,answerEq,success⟩ :=
  70         facts a start stop bytes answer member
  71       have same : index = slot := Result.ok_injective
  72         (hidx.symm.trans (initialize_index slot bound))
  73       have owner := owners slot bound a (by rwa [same] at input)
  74       exact ⟨slot,index,len,bound,hidx,input,owner,read,range,answerEq,success⟩
  75 
  76 set_option pp.fullNames true
  77 set_option pp.piBinderNames true
  78 #check @initialize_source_facts
  79 #print axioms initialize_source_facts
  80 end AspisRefine.Pool.VaultConfig.Write6
  81 end
```

```text
AspisVaultWriteInitializeHandler6.lean:56:15: warning: This simp argument is unused:
  Aeneas.Std.lift

Hint: Omit it from the simp argument list.
  [apply] simp only [Result.ok.injEq] at *

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisVaultWriteInitializeHandler6.lean:56:31: warning: This simp argument is unused:
  Result.ok.injEq

Hint: Omit it from the simp argument list.
  [apply] simp only [Aeneas.Std.lift] at *

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisVaultWriteInitializeHandler6.lean:57:4: warning: Unused tactic linter: `subst_vars` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
Try this:
  [apply] rwa [← logEq]

Note: This linter can be disabled with `set_option linter.tacticAnalysis.rwaSuggestion false`
@AspisRefine.Pool.VaultConfig.Write6.initialize_source_facts : ∀ {R : Type}
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program system : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (out : List (AspisRefine.Pool.Combined30.Entry R))
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (h :
    AspisRefine.State.Log5.initializeTrace inst program accounts data rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), out)),
  ∃ created master lanes pre writes,
    AspisX2.pair_forest.require_initialize_accounts_zeroed_v1 program accounts created rent =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
      AspisRefine.State.Log5.initializeWrites accounts created master lanes
            (List.map AspisRefine.Pool.Combined30.Entry.pool pre) =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out) ∧
        out = List.map AspisRefine.Pool.Combined30.Entry.pool pre ++ writes ∧
          ∀ (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize)
            (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
            (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
            AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ writes →
              ∃ slot index len,
                ↑slot < 9 ∧
                  AspisX2.pair_forest.initialize_created_account_index_v1 slot = Aeneas.Std.Result.ok index ∧
                    accounts.index_usize index = Aeneas.Std.Result.ok a ∧
                      (a.owner = program ∨ a.owner = system) ∧
                        AspisX2.pair_forest.initialize_data_len_v1 accounts created slot =
                            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok len) ∧
                          AspisRefine.Pool.VaultConfig.Write6.Checked len start stop bytes ∧
                            answer = Aeneas.Std.core.result.Result.Ok () ∧
                              AspisX2.account_write.write_account_data_v1 a start stop bytes =
                                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisRefine.Pool.VaultConfig.Write6.initialize_source_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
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
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]

```

## AspisVaultWriteLoads6.lean

SHA256 `38f6ff0d6eeffb7f1ab5caba71a34b118d0e997dee19569bf7e90ae833edc7ca`; final receipt `VAULT-CONFIG-r6-loads-01`.

```lean
   1 import AspisVaultWritePages6
   2 
   3 noncomputable section
   4 namespace AspisRefine.Pool.VaultConfig.Write6
   5 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Combined30
   6 open aspis_statement.pool_v1.pair_forest_accounts
   7 
   8 theorem deposit_lane_box_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
   9     (program master : solana_pubkey.Pubkey) (id : U8)
  10     (a : solana_account_info.AccountInfo) (lane : PoolV1PairForestLaneStateV1)
  11     (h : pair_forest.decode_deposit_lane_box_v1 program master id a = .ok (.Ok lane)) :
  12     a.owner = program := by
  13   unfold pair_forest.decode_deposit_lane_box_v1 at h
  14   trace_steps h
  15   all_goals exact decoded_lane_owner eqRow program master id a true _ (by assumption)
  16 
  17 theorem terminal_lane_box_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  18     (program master : solana_pubkey.Pubkey) (id : U8)
  19     (a : solana_account_info.AccountInfo) (lane : PoolV1PairForestLaneStateV1)
  20     (h : pair_forest.decode_terminal_lane_box_v1 program master id a = .ok (.Ok lane)) :
  21     a.owner = program := by
  22   unfold pair_forest.decode_terminal_lane_box_v1 at h
  23   trace_steps h
  24   all_goals exact invariant_lane_owner eqRow program master id a true _ (by assumption)
  25 
  26 theorem deposit_loaded_lane_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  27     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  28     (data : Slice U8) (inputs : pair_forest.DepositInputsV1)
  29     (h : pair_forest.load_deposit_inputs_v1 program accounts data = .ok (.Ok inputs)) :
  30     ∃ a, Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok a ∧
  31       a.owner = program := by
  32   unfold pair_forest.load_deposit_inputs_v1 at h
  33   trace_steps h
  34   all_goals
  35     refine ⟨_,by assumption,?_⟩
  36     exact deposit_lane_box_owner eqRow program _ _ _ _ (by assumption)
  37 
  38 theorem terminal_loaded_lane_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  39     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  40     (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
  41     (h : pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs)) :
  42     ∃ a, Slice.index_usize accounts 2#usize = .ok a ∧ a.owner = program := by
  43   unfold pair_forest.load_terminal_inputs_v1 at h
  44   trace_steps h
  45   all_goals
  46     refine ⟨_,by assumption,?_⟩
  47     exact terminal_lane_box_owner eqRow program _ _ _ _ (by assumption)
  48 
  49 theorem continue_result {A E : Type} (r : core.result.Result A E) (a : A)
  50     (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue a)) : r = .Ok a := by
  51   cases r <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch]
  52 
  53 open Lean Meta Elab Tactic in
  54 elab "restore_continue6" : tactic => withMainContext do
  55   for decl in ← getLCtx do
  56     let ty := (← instantiateMVars decl.type).consumeMData
  57     unless ty.isAppOfArity ``Eq 3 do continue
  58     let lhs := ty.getAppArgs[1]!.consumeMData
  59     let rhs := ty.getAppArgs[2]!.consumeMData
  60     unless lhs.isAppOf ``core.result.Result.Insts.CoreOpsTry.branch do continue
  61     let r := lhs.getAppArgs.back!
  62     unless r.isFVar do continue
  63     unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
  64     let value := rhs.getAppArgs.back!
  65     unless value.isAppOf ``core.ops.control_flow.ControlFlow.Continue do continue
  66     let proof ← mkAppM ``continue_result #[r,value.getAppArgs.back!,mkFVar decl.fvarId]
  67     let stx ← Term.exprToSyntax proof
  68     evalTactic (← `(tactic| have sourceResult := $stx; cases sourceResult))
  69     return
  70   throwError "no source Continue result to restore"
  71 
  72 def selected_terminal_page (layout : pair_forest.PairForestSpendLayoutV1) : Usize :=
  73   match layout.page with
  74   | .Rollover index _ => index
  75   | _ => 3#usize
  76 
  77 /-- The spend layout checks the Pool owner of the writable current or next
  78 page, including genesis and rollover. No owner fact is supplied by a caller. -/
  79 theorem terminal_page_input_owner
  80     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  81     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  82     (lane : PoolV1PairForestLaneStateV1) (withdrawal : Bool)
  83     (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
  84     (layout : pair_forest.PairForestSpendLayoutV1)
  85     (h : pair_forest.plan_pair_forest_spend_layout_v1 program accounts lane withdrawal hints = .ok (.Ok layout)) :
  86     ∃ page, Slice.index_usize accounts (selected_terminal_page layout) = .ok page ∧ page.owner = program := by
  87   unfold pair_forest.plan_pair_forest_spend_layout_v1 at h
  88   simp only [lift,bind_ok] at h
  89   layout_steps h
  90   all_goals
  91     repeat' restore_continue6
  92     have he := core.result.Result.Ok.inj (Result.ok_injective h)
  93     cases he
  94     simp only [selected_terminal_page]
  95     refine ⟨_,by assumption,?_⟩
  96     first
  97     | exact program_owner eqRow _ program true (by assumption)
  98     | exact zeroed_page_owner eqRow program _ (by assumption)
  99     | exact validated_page_owner eqRow program _ _ lane _ _ _ (by assumption)
 100 
 101 theorem terminal_page_selected_index
 102     (layout : pair_forest.PairForestSpendLayoutV1) (key : solana_pubkey.Pubkey)
 103     (root : Array aspis_core.field.M31 8#usize)
 104     (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
 105     (index : Usize) (write : pair_forest.RootPageWriteV1) (error : error.PoolV1ProgramError)
 106     (h : pair_forest.terminal_page_write_v1 layout.page key root afterstate = .ok (index,write,error)) :
 107     index = selected_terminal_page layout := by
 108   cases pageEq : layout.page <;> simp only [pair_forest.terminal_page_write_v1,pageEq] at h
 109   all_goals
 110     accepted_steps h
 111     have hi := congrArg Prod.fst (Result.ok_injective h)
 112     simpa only [selected_terminal_page,pageEq] using hi.symm
 113 
 114 set_option pp.fullNames true
 115 set_option pp.piBinderNames true
 116 #check @deposit_lane_box_owner
 117 #check @terminal_lane_box_owner
 118 #check @deposit_loaded_lane_owner
 119 #check @terminal_loaded_lane_owner
 120 #check @continue_result
 121 #check @terminal_page_input_owner
 122 #check @terminal_page_selected_index
 123 #print axioms deposit_lane_box_owner
 124 #print axioms terminal_lane_box_owner
 125 #print axioms deposit_loaded_lane_owner
 126 #print axioms terminal_loaded_lane_owner
 127 #print axioms continue_result
 128 #print axioms terminal_page_input_owner
 129 #print axioms terminal_page_selected_index
 130 end AspisRefine.Pool.VaultConfig.Write6
 131 end
```

```text
AspisVaultWriteLoads6.lean:91:4: warning: Unused tactic linter: `repeat' restore_continue6` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
AspisRefine.Pool.VaultConfig.Write6.deposit_lane_box_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (program master : solana_pubkey.Pubkey) (id : Aeneas.Std.U8) (a : AspisX2.solana_account_info.AccountInfo)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  (h :
    AspisX2.pair_forest.decode_deposit_lane_box_v1 program master id a =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok lane)),
  a.owner = program
AspisRefine.Pool.VaultConfig.Write6.terminal_lane_box_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (program master : solana_pubkey.Pubkey) (id : Aeneas.Std.U8) (a : AspisX2.solana_account_info.AccountInfo)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  (h :
    AspisX2.pair_forest.decode_terminal_lane_box_v1 program master id a =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok lane)),
  a.owner = program
AspisRefine.Pool.VaultConfig.Write6.deposit_loaded_lane_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (inputs : AspisX2.pair_forest.DepositInputsV1)
  (h :
    AspisX2.pair_forest.load_deposit_inputs_v1 program accounts data =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs)),
  ∃ a,
    accounts.index_usize AspisX2.pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = Aeneas.Std.Result.ok a ∧
      a.owner = program
AspisRefine.Pool.VaultConfig.Write6.terminal_loaded_lane_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (inputs : AspisX2.pair_forest.TerminalInputsV1)
  (h :
    AspisX2.pair_forest.load_terminal_inputs_v1 program accounts data =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs)),
  ∃ a, accounts.index_usize 2#usize = Aeneas.Std.Result.ok a ∧ a.owner = program
@AspisRefine.Pool.VaultConfig.Write6.continue_result : ∀ {A E : Type} (r : Aeneas.Std.core.result.Result A E) (a : A)
  (h :
    Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch r =
      Aeneas.Std.Result.ok (Aeneas.Std.core.ops.control_flow.ControlFlow.Continue a)),
  r = Aeneas.Std.core.result.Result.Ok a
AspisRefine.Pool.VaultConfig.Write6.terminal_page_input_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1) (withdrawal : Bool)
  (hints : AspisX2.pair_forest.PoolV1PairForestTerminalBumpHintsV1)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
  (h :
    AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 program accounts lane withdrawal hints =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout)),
  ∃ page,
    accounts.index_usize (AspisRefine.Pool.VaultConfig.Write6.selected_terminal_page layout) =
        Aeneas.Std.Result.ok page ∧
      page.owner = program
AspisRefine.Pool.VaultConfig.Write6.terminal_page_selected_index : ∀
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1) (key : solana_pubkey.Pubkey)
  (root : Aeneas.Std.Array AspisX2.aspis_core.field.M31 8#usize)
  (afterstate : AspisX2.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1) (index : Aeneas.Std.Usize)
  (write : AspisX2.pair_forest.RootPageWriteV1) (error : AspisX2.error.PoolV1ProgramError)
  (h :
    AspisX2.pair_forest.terminal_page_write_v1 layout.page key root afterstate =
      Aeneas.Std.Result.ok (index, write, error)),
  index = AspisRefine.Pool.VaultConfig.Write6.selected_terminal_page layout
'AspisRefine.Pool.VaultConfig.Write6.deposit_lane_box_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.terminal_lane_box_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.deposit_loaded_lane_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultConfig.Write6.terminal_loaded_lane_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.continue_result' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Pool.VaultConfig.Write6.terminal_page_input_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.terminal_page_selected_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_pubkey.Pubkey.to_bytes]

```

## AspisVaultWriteLogRanges6.lean

SHA256 `6f5993f770b203fcc9c8d9b681ee5f62b85f546feaa008e905ee5fb9561b8215`; final receipt `VAULT-CONFIG-r6-ranges-12`.

```lean
   1 import AspisVaultWriteIndex6
   2 import AspisPoolRootWritePhysical
   3 
   4 set_option linter.unusedSimpArgs false
   5 noncomputable section
   6 namespace AspisRefine.Pool.VaultConfig.Write6
   7 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30
   8 open AspisRefine.State.Log5
   9 
  10 /-- A source-level range witness. The supplying source length is retained;
  11 this does not assert its equality to an arbitrary physical state. -/
  12 def Checked (len start stop : Usize) (bytes : Slice U8) : Prop :=
  13   start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧ stop.val ≤ len.val
  14 
  15 /-- All page WRITE occurrences, including BOTH AppendOne writes. -/
  16 theorem page_log_ranges {R : Type}
  17     (page : solana_account_info.AccountInfo) (pw : pair_forest.RootPageWriteV1)
  18     (len : Usize) (initial out : List (Entry R))
  19     (fit : pair_forest.root_page_write_fits_v1 pw len = .ok true)
  20     (h : rootWrites page pw initial = .ok (.Ok (),out)) :
  21     ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out →
  22       .WRITE a start stop bytes answer ∈ initial ∨
  23         (a = page ∧ Checked len start stop bytes ∧ answer = .Ok () ∧
  24           account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())) := by
  25   cases pw <;> unfold rootWrites write emit at h
  26   all_goals unfold pair_forest.root_page_write_fits_v1 at fit
  27   all_goals simp only [Aeneas.Std.lift, bind_ok, root_prefix_sizes.1, root_prefix_sizes.2] at h fit
  28   all_goals trace_steps h
  29   all_goals trace_steps fit
  30   all_goals
  31     try casesm* Unit
  32     have he := Result.ok_injective h
  33     cases he
  34     simp only [List.append_assoc] at *
  35     intro a start stop bytes answer member
  36     simp only [List.mem_append, List.mem_singleton] at member
  37     rcases member with old | added
  38     · exact Or.inl old
  39     · right
  40       first
  41       | (cases added; exact ⟨rfl,range_facts _ _ _ _ (by assumption),rfl,by assumption⟩)
  42       | (rcases added with added | added <;> cases added <;>
  43           exact ⟨rfl,range_facts _ _ _ _ (by assumption),rfl,by assumption⟩)
  44 
  45 /-- AS8D: lane and page, with the exact computed page selector, source
  46 length reads, and every emitted WRITE (not only the final page write). -/
  47 theorem deposit_log_ranges {R : Type}
  48     (accounts : Slice solana_account_info.AccountInfo) (writable : Usize)
  49     (created : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
  50     (inputs : pair_forest.DepositInputsV1) (initial out : List (Entry R))
  51     (h : depositWrites accounts writable created mode inputs initial = .ok (.Ok (),out)) :
  52     ∃ la pi pw pe pa ll pl,
  53       Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la ∧
  54       pair_forest.deposit_page_write_v1 mode writable la.key inputs = .ok (pi,pw,pe) ∧
  55       Slice.index_usize accounts pi = .ok pa ∧
  56       pair_forest.account_data_len_v1 la = .ok (.Ok ll) ∧
  57       pair_forest.created_or_account_data_len_v1 created pa = .ok (.Ok pl) ∧
  58       ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out →
  59         .WRITE a start stop bytes answer ∈ initial ∨
  60           (((a = la ∧ Checked ll start stop bytes) ∨ (a = pa ∧ Checked pl start stop bytes)) ∧
  61             answer = .Ok () ∧
  62             account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())) := by
  63   unfold depositWrites write emit at h
  64   trace_steps h
  65   all_goals
  66     try casesm* _ × _
  67     try casesm* Unit
  68     simp only [Aeneas.Std.lift,Result.ok.injEq] at *
  69     subst_vars
  70     refine ⟨_,_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,by assumption,?_⟩
  71     intro a start stop bytes answer member
  72     have pageFacts := page_log_ranges (R := R) _ _ _ _ _ (by assumption) (by assumption)
  73       a start stop bytes answer member
  74     rcases pageFacts with old | page
  75     · simp only [List.mem_append,List.mem_singleton] at old
  76       rcases old with old | lane
  77       · exact Or.inl old
  78       · cases lane
  79         exact Or.inr ⟨Or.inl ⟨rfl,range_facts _ _ _ _ (by assumption)⟩,rfl,by assumption⟩
  80     · exact Or.inr ⟨Or.inr ⟨page.1,page.2.1⟩,page.2.2⟩
  81 
  82 /-- ASQ8: lane, page (one or two WRITEs), marker. The lengths and input
  83 positions are source facts and no physical state is quantified here. -/
  84 theorem terminal_log_ranges {R : Type}
  85     (accounts : Slice solana_account_info.AccountInfo)
  86     (layout : pair_forest.PairForestSpendLayoutV1)
  87     (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  88     (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
  89     (created : Option Usize) (initial out : List (Entry R))
  90     (h : terminalWrites accounts layout lane verified image created initial = .ok (.Ok (),out)) :
  91     ∃ la pi pw pe pa ma ll pl ml,
  92       Slice.index_usize accounts 2#usize = .ok la ∧
  93       pair_forest.terminal_page_write_v1 layout.page la.key lane.tree.root
  94         verified.authenticated.value.verified_afterstate = .ok (pi,pw,pe) ∧
  95       Slice.index_usize accounts pi = .ok pa ∧
  96       Slice.index_usize accounts layout.marker_index = .ok ma ∧
  97       pair_forest.account_data_len_v1 la = .ok (.Ok ll) ∧
  98       pair_forest.account_data_len_v1 pa = .ok (.Ok pl) ∧
  99       pair_forest.created_or_account_data_len_v1 created ma = .ok (.Ok ml) ∧
 100       ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out →
 101         .WRITE a start stop bytes answer ∈ initial ∨
 102           (((a = la ∧ Checked ll start stop bytes) ∨ (a = pa ∧ Checked pl start stop bytes) ∨
 103             (a = ma ∧ Checked ml start stop bytes)) ∧ answer = .Ok () ∧
 104             account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())) := by
 105   unfold terminalWrites write emit at h
 106   simp only [bind_ok, pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at h
 107   trace_steps h
 108   all_goals
 109     have he := Result.ok_injective h
 110     try casesm* _ × _
 111     cases he
 112     try casesm* Unit
 113     simp only [Aeneas.Std.lift,Result.ok.injEq] at *
 114     subst_vars
 115     refine ⟨_,_,_,_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,
 116       by assumption,by assumption,by assumption,?_⟩
 117     intro a start stop bytes answer member
 118     simp only [List.mem_append,List.mem_singleton] at member
 119     rcases member with prior | marker
 120     · have pageFacts := page_log_ranges (R := R) _ _ _ _ _ (by assumption) (by assumption)
 121         a start stop bytes answer prior
 122       rcases pageFacts with old | page
 123       · simp only [List.mem_append,List.mem_singleton] at old
 124         rcases old with old | lane
 125         · exact Or.inl old
 126         · cases lane
 127           exact Or.inr ⟨Or.inl ⟨rfl,range_facts _ _ _ _ (by assumption)⟩,rfl,by assumption⟩
 128       · exact Or.inr ⟨Or.inr (Or.inl ⟨page.1,page.2.1⟩),page.2.2⟩
 129     · cases marker
 130       exact Or.inr ⟨Or.inr (Or.inr ⟨rfl,range_facts _ _ _ _ (by assumption)⟩),rfl,by assumption⟩
 131 
 132 open Lean Meta Elab Tactic in
 133 elab "dedup_write_source6" : tactic => withMainContext do
 134   let mut seen : Array (Expr × Expr × Expr) := #[]
 135   for decl in ← getLCtx do
 136     let ty := (← instantiateMVars decl.type).consumeMData
 137     unless ty.isAppOfArity ``Eq 3 do continue
 138     let lhs := ty.getAppArgs[1]!.consumeMData
 139     let rhs := ty.getAppArgs[2]!
 140     unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
 141     let val := rhs.getAppArgs.back!
 142     for (oldLhs,oldVal,oldProof) in seen do
 143       unless oldLhs.getAppFn == lhs.getAppFn do continue
 144       unless lhs.isAppOf ``Aeneas.Std.Slice.index_usize ||
 145           lhs.isAppOf ``aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES do continue
 146       unless ← withReducible (isDefEq oldLhs lhs) do continue
 147       if ← isDefEq oldVal val then continue
 148       let oldSyn ← Term.exprToSyntax oldProof
 149       let newSyn ← Term.exprToSyntax (mkFVar decl.fvarId)
 150       evalTactic (← `(tactic|
 151         have duplicate := Result.ok_injective (($oldSyn).symm.trans $newSyn)
 152         cases duplicate))
 153       return
 154     seen := seen.push (lhs,val,mkFVar decl.fvarId)
 155   throwError "no distinct repeated source result"
 156 
 157 open Lean Meta Elab Tactic in
 158 elab "clear_write_tails6" : tactic => withMainContext do
 159   let mut goal ← getMainGoal
 160   for decl in (← getLCtx).decls.toList.reverse do
 161     let some decl := decl | continue
 162     let ty := (← instantiateMVars decl.type).consumeMData
 163     unless ty.isAppOfArity ``Eq 3 do continue
 164     let lhs := ty.getAppArgs[1]!.consumeMData
 165     if lhs.isAppOf ``Aeneas.Std.Slice.index_usize ||
 166         lhs.isAppOf ``account_write.write_account_data_v1 ||
 167         lhs.isAppOf ``pair_forest.initialize_data_len_v1 ||
 168         lhs.isAppOf ``pair_forest.write_range_fits_v1 ||
 169         lhs.isAppOf ``aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES then continue
 170     goal ← goal.tryClear decl.fvarId
 171   replaceMainGoal [goal]
 172 
 173 /-- AS8I: all nine actual WRITEs. Slot 0 is master; slots 1--8 are
 174 lanes. The created-copy length route is retained in initialize_data_len_v1. -/
 175 theorem initialize_log_ranges {R : Type}
 176     (accounts : Slice solana_account_info.AccountInfo)
 177     (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
 178     (lanes : Slice (Array U8 768#usize)) (initial out : List (Entry R))
 179     (h : initializeWrites accounts created master lanes initial = .ok (.Ok (),out)) :
 180     ∃ writes, out = initial ++ writes ∧
 181       ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ writes →
 182         ∃ slot index len,
 183           slot.val < 9 ∧
 184           pair_forest.initialize_created_account_index_v1 slot = .ok index ∧
 185           Slice.index_usize accounts index = .ok a ∧
 186           pair_forest.initialize_data_len_v1 accounts created slot = .ok (.Ok len) ∧
 187           Checked len start stop bytes ∧ answer = .Ok () ∧
 188           account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()) := by
 189   unfold initializeWrites write emit at h
 190   trace_steps h
 191   all_goals
 192     have he := Result.ok_injective h
 193     cases he
 194     try casesm* Unit
 195     have fit : pair_forest.initialize_writes_fit_v1 accounts created master lanes = .ok (.Ok true) := by assumption
 196     unfold pair_forest.initialize_writes_fit_v1 at fit
 197     simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.lift, bind_ok] at fit
 198     trace_steps fit
 199     all_goals
 200       simp only [Aeneas.Std.lift,Result.ok.injEq] at *
 201       subst_vars
 202       clear_write_tails6
 203       simp only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX,initialize_lane_index 0#usize 1#usize (by decide) (by rfl),
 204         initialize_lane_index 1#usize 2#usize (by decide) (by rfl),
 205         initialize_lane_index 2#usize 3#usize (by decide) (by rfl),
 206         initialize_lane_index 3#usize 4#usize (by decide) (by rfl),
 207         initialize_lane_index 4#usize 5#usize (by decide) (by rfl),
 208         initialize_lane_index 5#usize 6#usize (by decide) (by rfl),
 209         initialize_lane_index 6#usize 7#usize (by decide) (by rfl),
 210         initialize_lane_index 7#usize 8#usize (by decide) (by rfl)] at *
 211       simp only [List.append_assoc]
 212       refine ⟨_,rfl,?_⟩
 213       intro a start stop bytes answer member
 214       simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
 215       rcases member with member | member | member | member | member | member | member | member | member
 216       · cases member
 217         refine ⟨0#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
 218         exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
 219       · cases member
 220         refine ⟨1#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
 221         exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
 222       · cases member
 223         refine ⟨2#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
 224         exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
 225       · cases member
 226         refine ⟨3#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
 227         exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
 228       · cases member
 229         refine ⟨4#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
 230         exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
 231       · cases member
 232         refine ⟨5#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
 233         exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
 234       · cases member
 235         refine ⟨6#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
 236         exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
 237       · cases member
 238         refine ⟨7#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
 239         exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
 240       · cases member
 241         refine ⟨8#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
 242         exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
 243 
 244 set_option pp.fullNames true
 245 set_option pp.piBinderNames true
 246 #check @initialize_log_ranges
 247 #check @page_log_ranges
 248 #check @deposit_log_ranges
 249 #check @terminal_log_ranges
 250 #print axioms initialize_log_ranges
 251 #print axioms page_log_ranges
 252 #print axioms deposit_log_ranges
 253 #print axioms terminal_log_ranges
 254 end AspisRefine.Pool.VaultConfig.Write6
 255 end
```

```text
Error: index out of bounds
backtrace:
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a87745) [0x75cd67c87745]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a7e377) [0x75cd67c7e377]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(lean_array_get_panic+0x6e) [0x75cd67c7e83e]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Array.get!Internal [boxed]+0x50) [0x75cd61875780]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6b70f) [0x75cd67c6b70f]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6a4ce) [0x75cd67c6a4ce]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6b8c1) [0x75cd67c6b8c1]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6a4ce) [0x75cd67c6a4ce]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6c98e) [0x75cd67c6c98e]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6c6c7) [0x75cd67c6c6c7]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6c65d) [0x75cd67c6c65d]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/9>+0xa92) [0x75cd67c994b2]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.MVarId.withContext [boxed, λ, arity↓] spec at Lean.Elab.Tactic.withMainContext+0x87) [0x75cd63a34d57]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/5>+0xbde) [0x75cd67c93a4e]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Meta.withMVarContextImp [arity↓, private]+0x153) [0x75cd622806e3]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.MVarId.withContext [arity↓] spec at Lean.Elab.Tactic.withMainContext+0xd1) [0x75cd63a34f31]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.withMainContext [arity↓]+0x168) [0x75cd63a35538]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.withMainContext [boxed, arity↓]+0x35) [0x75cd63a35625]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(_ZN4lean5curryEPvjPP11lean_object+0x25c) [0x75cd67c8a7bc]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6b70f) [0x75cd67c6b70f]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6a4ce) [0x75cd67c6a4ce]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6b8c1) [0x75cd67c6b8c1]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6a4ce) [0x75cd67c6a4ce]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6c98e) [0x75cd67c6c98e]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6c6c7) [0x75cd67c6c6c7]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6c65d) [0x75cd67c6c65d]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/9>+0xa92) [0x75cd67c994b2]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.MVarId.withContext [boxed, λ, arity↓] spec at Lean.Elab.Tactic.withMainContext+0x87) [0x75cd63a34d57]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/5>+0xbde) [0x75cd67c93a4e]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Meta.withMVarContextImp [arity↓, private]+0x153) [0x75cd622806e3]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.MVarId.withContext [arity↓] spec at Lean.Elab.Tactic.withMainContext+0xd1) [0x75cd63a34f31]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.withMainContext [arity↓]+0x168) [0x75cd63a35538]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.withMainContext [boxed, arity↓]+0x35) [0x75cd63a35625]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(_ZN4lean5curryEPvjPP11lean_object+0x25c) [0x75cd67c8a7bc]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6b70f) [0x75cd67c6b70f]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6a4ce) [0x75cd67c6a4ce]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6b8c1) [0x75cd67c6b8c1]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6a4ce) [0x75cd67c6a4ce]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6c98e) [0x75cd67c6c98e]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a66eb7) [0x75cd67c66eb7]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6c6c7) [0x75cd67c6c6c7]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a6c50a) [0x75cd67c6c50a]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/10>+0x679) [0x75cd67c9a179]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic.eval [λ, private]+0xf3) [0x75cd63a0ccb3]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/9>+0x8fe) [0x75cd67c9931e]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.withInfoTreeContext [arity↓] spec at Lean.Elab.Tactic.evalTactic.eval+0x17c) [0x75cd63a0eaac]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic.eval [λ, private]+0x1d6) [0x75cd63a0f556]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic.eval [boxed, λ, private]+0x39) [0x75cd63a0f6a9]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/9>+0x55d) [0x75cd67c98f7d]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Term.withoutTacticIncrementality [arity↓] spec at Lean.Elab.Tactic.evalTactic.eval+0x64b) [0x75cd63a094ab]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic.eval [private]+0x3d4) [0x75cd63a10114]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic.expandEval [private]+0x1065) [0x75cd63a1e315]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic [λ]+0x13e7) [0x75cd63a21097]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic [boxed, λ]+0x31) [0x75cd63a219c1]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/3>+0x1400) [0x75cd67c904c0]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic [λ]+0x330) [0x75cd63a21e40]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic [boxed, λ]+0x27) [0x75cd63a22007]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/1>+0x13c8) [0x75cd67c8bbd8]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.profileitIOUnsafe [λ, arity↓]+0xb) [0x75cd61fefe7b]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(lean_profileit+0x83) [0x75cd67c602e3]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.profileitIOUnsafe [arity↓]+0x82) [0x75cd61fefff2]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic+0x18a) [0x75cd63a1cf3a]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Term.withNarrowedTacticReuse [λ] spec at Lean.Elab.Term.withNarrowedArgTacticReuse spec at Lean.Elab.Tactic.evalWithAnnotateState spec at Lean.Elab.Tactic.evalSepTactics.goEven+0x654) [0x75cd65091534]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Term.withNarrowedTacticReuse [boxed, λ] spec at Lean.Elab.Term.withNarrowedArgTacticReuse spec at Lean.Elab.Tactic.evalWithAnnotateState spec at Lean.Elab.Tactic.evalSepTactics.goEven+0x72) [0x75cd650944e2]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a8cd77) [0x75cd67c8cd77]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/le
[full receipt retained on host; see digest]
n4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic [λ]+0x13e7) [0x75cd63a21097]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic [boxed, λ]+0x31) [0x75cd63a219c1]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/3>+0x1400) [0x75cd67c904c0]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic [λ]+0x330) [0x75cd63a21e40]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic [boxed, λ]+0x27) [0x75cd63a22007]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/1>+0x13c8) [0x75cd67c8bbd8]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.profileitIOUnsafe [λ, arity↓]+0xb) [0x75cd61fefe7b]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(lean_profileit+0x83) [0x75cd67c602e3]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.profileitIOUnsafe [arity↓]+0x82) [0x75cd61fefff2]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic+0x18a) [0x75cd63a1cf3a]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Term.withNarrowedTacticReuse [λ] spec at Lean.Elab.Term.withNarrowedArgTacticReuse spec at Lean.Elab.Tactic.evalWithAnnotateState spec at Lean.Elab.Tactic.evalSepTactics.goEven+0x654) [0x75cd65091534]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Term.withNarrowedTacticReuse [boxed, λ] spec at Lean.Elab.Term.withNarrowedArgTacticReuse spec at Lean.Elab.Tactic.evalWithAnnotateState spec at Lean.Elab.Tactic.evalSepTactics.goEven+0x72) [0x75cd650944e2]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(+0x9a8cd77) [0x75cd67c8cd77]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/9>+0x2e5) [0x75cd67c98d05]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Term.withReuseContext [arity↓] spec at Lean.Elab.Term.withNarrowedTacticReuse spec at Lean.Elab.Term.withNarrowedArgTacticReuse spec at Lean.Elab.Tactic.evalWithAnnotateState+0x16e) [0x75cd6508869e]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Term.withNarrowedTacticReuse [boxed, λ] spec at Lean.Elab.Term.withNarrowedArgTacticReuse spec at Lean.Elab.Tactic.evalWithAnnotateState spec at Lean.Elab.Tactic.evalSepTactics.goEven+0x34) [0x75cd6508fb44]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/9>+0x55d) [0x75cd67c98f7d]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Term.withNarrowedTacticReuse spec at Lean.Elab.Term.withNarrowedArgTacticReuse spec at Lean.Elab.Tactic.evalWithAnnotateState spec at Lean.Elab.Tactic.evalSepTactics.goEven+0x76a) [0x75cd65094c5a]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalSepTactics.goEven [private]+0x113) [0x75cd65095053]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalSepTactics.goEven [boxed, private]+0x35) [0x75cd65095675]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/9>+0x843) [0x75cd67c99263]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Term.withReuseContext [arity↓] spec at Lean.Elab.Term.withNarrowedTacticReuse spec at Lean.Elab.Term.withNarrowedArgTacticReuse spec at Lean.Elab.Tactic.evalWithAnnotateState+0x16e) [0x75cd6508869e]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Term.withNarrowedTacticReuse [boxed, λ, arity↓] spec at Lean.Elab.Term.withNarrowedArgTacticReuse spec at Lean.Elab.Tactic.evalWithAnnotateState+0x67) [0x75cd650889e7]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/9>+0x55d) [0x75cd67c98f7d]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Term.withNarrowedTacticReuse [arity↓] spec at Lean.Elab.Term.withNarrowedArgTacticReuse spec at Lean.Elab.Tactic.evalWithAnnotateState+0x8a8) [0x75cd650895f8]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTacticSeq1Indented [boxed]+0x8c) [0x75cd6509690c]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/10>+0x266) [0x75cd67c99d66]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic.eval [λ, private]+0xf3) [0x75cd63a0ccb3]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/9>+0x8fe) [0x75cd67c9931e]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.withInfoTreeContext [arity↓] spec at Lean.Elab.Tactic.evalTactic.eval+0x17c) [0x75cd63a0eaac]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic.eval [λ, private]+0x1d6) [0x75cd63a0f556]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic.eval [boxed, λ, private]+0x39) [0x75cd63a0f6a9]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/9>+0x55d) [0x75cd67c98f7d]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Term.withoutTacticIncrementality [arity↓] spec at Lean.Elab.Tactic.evalTactic.eval+0x64b) [0x75cd63a094ab]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic.eval [private]+0x3d4) [0x75cd63a10114]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic.expandEval [private]+0x1065) [0x75cd63a1e315]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic [λ]+0x13e7) [0x75cd63a21097]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic [boxed, λ]+0x31) [0x75cd63a219c1]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/3>+0x1400) [0x75cd67c904c0]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic [λ]+0x330) [0x75cd63a21e40]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic [boxed, λ]+0x27) [0x75cd63a22007]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/1>+0x13c8) [0x75cd67c8bbd8]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.profileitIOUnsafe [λ, arity↓]+0xb) [0x75cd61fefe7b]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(lean_profileit+0x83) [0x75cd67c602e3]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.profileitIOUnsafe [arity↓]+0x82) [0x75cd61fefff2]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic+0x18a) [0x75cd63a1cf3a]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic [boxed]+0x35) [0x75cd63a221f5]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/9>+0x843) [0x75cd67c99263]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Term.withReuseContext [arity↓] spec at Lean.Elab.Term.withNarrowedTacticReuse spec at Lean.Elab.Term.withNarrowedArgTacticReuse spec at Lean.Elab.Tactic.evalWithAnnotateState+0x16e) [0x75cd6508869e]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Term.withNarrowedTacticReuse [boxed, λ, arity↓] spec at Lean.Elab.Term.withNarrowedArgTacticReuse spec at Lean.Elab.Tactic.evalWithAnnotateState+0x67) [0x75cd650889e7]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/9>+0x55d) [0x75cd67c98f7d]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Term.withNarrowedTacticReuse [arity↓] spec at Lean.Elab.Term.withNarrowedArgTacticReuse spec at Lean.Elab.Tactic.evalWithAnnotateState+0x8a8) [0x75cd650895f8]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTacticSeq [boxed]+0x8c) [0x75cd650c0e0c]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/10>+0x266) [0x75cd67c99d66]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic.eval [λ, private]+0xf3) [0x75cd63a0ccb3]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/9>+0x8fe) [0x75cd67c9931e]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.withInfoTreeContext [arity↓] spec at Lean.Elab.Tactic.evalTactic.eval+0x17c) [0x75cd63a0eaac]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic.eval [λ, private]+0x1d6) [0x75cd63a0f556]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic.eval [boxed, λ, private]+0x39) [0x75cd63a0f6a9]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(<apply/9>+0x55d) [0x75cd67c98f7d]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Term.withoutTacticIncrementality [arity↓] spec at Lean.Elab.Tactic.evalTactic.eval+0x64b) [0x75cd63a094ab]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic.eval [private]+0x3d4) [0x75cd63a10114]
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/../lib/lean/libleanshared.so(Lean.Elab.Tactic.evalTactic.expandEval [private]+0x1065) [0x75cd63a1e315]
@AspisRefine.Pool.VaultConfig.Write6.initialize_log_ranges : ∀ {R : Type}
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (created : AspisX2.pair_forest.InitializeCreatedV1) (master : Aeneas.Std.Array Aeneas.Std.U8 384#usize)
  (lanes : Aeneas.Std.Slice (Aeneas.Std.Array Aeneas.Std.U8 768#usize))
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.initializeWrites accounts created master lanes initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  ∃ writes,
    out = initial ++ writes ∧
      ∀ (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize)
        (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
        (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
        AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ writes →
          ∃ slot index len,
            ↑slot < 9 ∧
              AspisX2.pair_forest.initialize_created_account_index_v1 slot = Aeneas.Std.Result.ok index ∧
                accounts.index_usize index = Aeneas.Std.Result.ok a ∧
                  AspisX2.pair_forest.initialize_data_len_v1 accounts created slot =
                      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok len) ∧
                    AspisRefine.Pool.VaultConfig.Write6.Checked len start stop bytes ∧
                      answer = Aeneas.Std.core.result.Result.Ok () ∧
                        AspisX2.account_write.write_account_data_v1 a start stop bytes =
                          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
@AspisRefine.Pool.VaultConfig.Write6.page_log_ranges : ∀ {R : Type} (page : AspisX2.solana_account_info.AccountInfo)
  (pw : AspisX2.pair_forest.RootPageWriteV1) (len : Aeneas.Std.Usize)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (fit : AspisX2.pair_forest.root_page_write_fits_v1 pw len = Aeneas.Std.Result.ok Bool.true)
  (h :
    AspisRefine.Pool.Combined30.rootWrites page pw initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out))
  (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
  AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ out →
    AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ initial ∨
      a = page ∧
        AspisRefine.Pool.VaultConfig.Write6.Checked len start stop bytes ∧
          answer = Aeneas.Std.core.result.Result.Ok () ∧
            AspisX2.account_write.write_account_data_v1 a start stop bytes =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
@AspisRefine.Pool.VaultConfig.Write6.deposit_log_ranges : ∀ {R : Type}
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (writable : Aeneas.Std.Usize)
  (created : Option Aeneas.Std.Usize) (mode : AspisX2.pair_forest.PairForestDepositPageModeV1)
  (inputs : AspisX2.pair_forest.DepositInputsV1) (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.State.Log5.depositWrites accounts writable created mode inputs initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  ∃ la pi pw pe pa ll pl,
    accounts.index_usize AspisX2.pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = Aeneas.Std.Result.ok la ∧
      AspisX2.pair_forest.deposit_page_write_v1 mode writable la.key inputs = Aeneas.Std.Result.ok (pi, pw, pe) ∧
        accounts.index_usize pi = Aeneas.Std.Result.ok pa ∧
          AspisX2.pair_forest.account_data_len_v1 la = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ll) ∧
            AspisX2.pair_forest.created_or_account_data_len_v1 created pa =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok pl) ∧
              ∀ (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize)
                (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
                (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
                AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ out →
                  AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ initial ∨
                    (a = la ∧ AspisRefine.Pool.VaultConfig.Write6.Checked ll start stop bytes ∨
                        a = pa ∧ AspisRefine.Pool.VaultConfig.Write6.Checked pl start stop bytes) ∧
                      answer = Aeneas.Std.core.result.Result.Ok () ∧
                        AspisX2.account_write.write_account_data_v1 a start stop bytes =
                          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
@AspisRefine.Pool.VaultConfig.Write6.terminal_log_ranges : ∀ {R : Type}
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  (verified : AspisX2.pair_forest.TerminalVerifiedV1) (image : Aeneas.Std.Array Aeneas.Std.U8 208#usize)
  (created : Option Aeneas.Std.Usize) (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.Pool.Combined30.terminalWrites accounts layout lane verified image created initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  ∃ la pi pw pe pa ma ll pl ml,
    accounts.index_usize 2#usize = Aeneas.Std.Result.ok la ∧
      AspisX2.pair_forest.terminal_page_write_v1 layout.page la.key lane.tree.root
            verified.authenticated.value.verified_afterstate =
          Aeneas.Std.Result.ok (pi, pw, pe) ∧
        accounts.index_usize pi = Aeneas.Std.Result.ok pa ∧
          accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok ma ∧
            AspisX2.pair_forest.account_data_len_v1 la = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ll) ∧
              AspisX2.pair_forest.account_data_len_v1 pa = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok pl) ∧
                AspisX2.pair_forest.created_or_account_data_len_v1 created ma =
                    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ml) ∧
                  ∀ (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize)
                    (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
                    (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
                    AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ out →
                      AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ initial ∨
                        (a = la ∧ AspisRefine.Pool.VaultConfig.Write6.Checked ll start stop bytes ∨
                            a = pa ∧ AspisRefine.Pool.VaultConfig.Write6.Checked pl start stop bytes ∨
                              a = ma ∧ AspisRefine.Pool.VaultConfig.Write6.Checked ml start stop bytes) ∧
                          answer = Aeneas.Std.core.result.Result.Ok () ∧
                            AspisX2.account_write.write_account_data_v1 a start stop bytes =
                              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisRefine.Pool.VaultConfig.Write6.initialize_log_ranges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.page_log_ranges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultConfig.Write6.deposit_log_ranges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.terminal_log_ranges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]

```

## AspisVaultWriteOwnership6.lean

SHA256 `a980569ae1005e3b18fbad7382103267617449f860da9e720aecaf781b08290d`; final receipt `VAULT-CONFIG-r6-owners-01`.

```lean
   1 import AspisVaultWriteIndex6
   2 
   3 set_option linter.unusedSimpArgs false
   4 noncomputable section
   5 namespace AspisRefine.Pool.VaultConfig.Write6
   6 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
   7 open aspis_statement.pool_v1.pair_forest_accounts
   8 
   9 theorem decoded_master_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  10     (program : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
  11     (writable : Bool) (master : PoolV1PairForestMasterV1)
  12     (h : pair_forest.decode_master_account program a writable = .ok (.Ok master)) :
  13     a.owner = program := by
  14   unfold pair_forest.decode_master_account at h
  15   obtain ⟨guard,hguard,h⟩ := bind_ok_inv _ _ _ h
  16   cases guard with
  17   | Ok u => cases u; exact program_owner eqRow a program writable hguard
  18   | Err e =>
  19     simp [core.result.Result.Insts.CoreOpsTry.branch,
  20       core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  21       core.convert.FromSame,bind_tc_eq] at h
  22 
  23 theorem decoded_lane_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  24     (program master : solana_pubkey.Pubkey) (id : U8)
  25     (a : solana_account_info.AccountInfo) (writable : Bool)
  26     (lane : PoolV1PairForestLaneStateV1)
  27     (h : pair_forest.decode_lane_account program master id a writable = .ok (.Ok lane)) :
  28     a.owner = program := by
  29   unfold pair_forest.decode_lane_account at h
  30   obtain ⟨guard,hguard,h⟩ := bind_ok_inv _ _ _ h
  31   cases guard with
  32   | Ok u => cases u; exact program_owner eqRow a program writable hguard
  33   | Err e =>
  34     simp [core.result.Result.Insts.CoreOpsTry.branch,
  35       core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  36       core.convert.FromSame,bind_tc_eq] at h
  37 
  38 theorem invariant_lane_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  39     (program master : solana_pubkey.Pubkey) (id : U8)
  40     (a : solana_account_info.AccountInfo) (writable : Bool)
  41     (lane : PoolV1PairForestLaneStateV1)
  42     (h : pair_forest.decode_lane_account_from_program_invariant_v1 program master id a writable = .ok (.Ok lane)) :
  43     a.owner = program := by
  44   unfold pair_forest.decode_lane_account_from_program_invariant_v1 at h
  45   obtain ⟨guard,hguard,h⟩ := bind_ok_inv _ _ _ h
  46   cases guard with
  47   | Ok u => cases u; exact program_owner eqRow a program writable hguard
  48   | Err e =>
  49     simp [core.result.Result.Insts.CoreOpsTry.branch,
  50       core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  51       core.convert.FromSame,bind_tc_eq] at h
  52 
  53 theorem marker_input_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  54     (program system : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
  55     (prep : nullifier.NullifierMarkerPreparationV1)
  56     (systemId : solana_sdk_ids.system_program.id = .ok system)
  57     (h : nullifier.classify_nullifier_marker_account_v1 program a = .ok (.Ok prep)) :
  58     a.owner = program ∨ a.owner = system := by
  59   classical
  60   unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  61   by_cases hp : a.owner = program
  62   · exact Or.inl hp
  63   by_cases hs : a.owner = system
  64   · exact Or.inr hs
  65   exfalso
  66   unfold nullifier.classify_nullifier_marker_account_v1 at h
  67   simp only [eqRow,systemId,decide_eq_false hp,decide_eq_false hs,bind_ok,
  68     Bool.false_eq_true,ite_false] at h
  69   accepted_steps h
  70 
  71 /-- Exact pending entry-owner clause remains Primitive3.EntryOwner, whose
  72 definition is the verbatim P1-ACC round-34 formula. Pool/System original
  73 metadata excludes the Token-owned canonical vault by that clause. -/
  74 theorem admitted_input_ne_vault
  75     (accounts : Slice solana_account_info.AccountInfo)
  76     (root : AspisRefine.Payment.Execution21)
  77     (entryOwner : Primitive3.EntryOwner accounts root)
  78     (i : Usize) (a : solana_account_info.AccountInfo)
  79     (input : Slice.index_usize accounts i = .ok a)
  80     (program system token vault : solana_pubkey.Pubkey)
  81     (vaultOwner : (root.pre vault).copied_owner = token)
  82     (poolDistinct : program ≠ token) (systemDistinct : system ≠ token)
  83     (owner : a.owner = program ∨ a.owner = system) : a.key ≠ vault := by
  84   apply Primitive3.input_key_ne_vault accounts root entryOwner i a input vault token vaultOwner
  85   rcases owner with owner | owner
  86   · rwa [owner]
  87   · rwa [owner]
  88 
  89 set_option pp.fullNames true
  90 set_option pp.piBinderNames true
  91 #check @decoded_master_owner
  92 #check @decoded_lane_owner
  93 #check @invariant_lane_owner
  94 #check @marker_input_owner
  95 #check @admitted_input_ne_vault
  96 #print axioms decoded_master_owner
  97 #print axioms decoded_lane_owner
  98 #print axioms invariant_lane_owner
  99 #print axioms marker_input_owner
 100 #print axioms admitted_input_ne_vault
 101 end AspisRefine.Pool.VaultConfig.Write6
 102 end
```

```text
AspisRefine.Pool.VaultConfig.Write6.decoded_master_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (program : solana_pubkey.Pubkey) (a : AspisX2.solana_account_info.AccountInfo) (writable : Bool)
  (master : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
  (h :
    AspisX2.pair_forest.decode_master_account program a writable =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok master)),
  a.owner = program
AspisRefine.Pool.VaultConfig.Write6.decoded_lane_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (program master : solana_pubkey.Pubkey) (id : Aeneas.Std.U8) (a : AspisX2.solana_account_info.AccountInfo)
  (writable : Bool) (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  (h :
    AspisX2.pair_forest.decode_lane_account program master id a writable =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok lane)),
  a.owner = program
AspisRefine.Pool.VaultConfig.Write6.invariant_lane_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (program master : solana_pubkey.Pubkey) (id : Aeneas.Std.U8) (a : AspisX2.solana_account_info.AccountInfo)
  (writable : Bool) (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  (h :
    AspisX2.pair_forest.decode_lane_account_from_program_invariant_v1 program master id a writable =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok lane)),
  a.owner = program
AspisRefine.Pool.VaultConfig.Write6.marker_input_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (program system : solana_pubkey.Pubkey) (a : AspisX2.solana_account_info.AccountInfo)
  (prep : AspisX2.nullifier.NullifierMarkerPreparationV1)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (h :
    AspisX2.nullifier.classify_nullifier_marker_account_v1 program a =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok prep)),
  a.owner = program ∨ a.owner = system
AspisRefine.Pool.VaultConfig.Write6.admitted_input_ne_vault : ∀
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (root : AspisRefine.Payment.Execution21)
  (entryOwner : AspisRefine.Pool.VaultConfig.Primitive3.EntryOwner accounts root) (i : Aeneas.Std.Usize)
  (a : AspisX2.solana_account_info.AccountInfo) (input : accounts.index_usize i = Aeneas.Std.Result.ok a)
  (program system token vault : solana_pubkey.Pubkey) (vaultOwner : (root.pre vault).copied_owner = token)
  (poolDistinct : program ≠ token) (systemDistinct : system ≠ token) (owner : a.owner = program ∨ a.owner = system),
  a.key ≠ vault
'AspisRefine.Pool.VaultConfig.Write6.decoded_master_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.decoded_lane_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.invariant_lane_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.marker_input_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.admitted_input_ne_vault' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]

```

## AspisVaultWritePages6.lean

SHA256 `d1396dc9a4af94a97064aef88db2e8ef9f0570e886a7a55ee916128a07120f26`; final receipt `VAULT-CONFIG-r6-pages-01`.

```lean
   1 import AspisVaultWriteOwnership6
   2 import AspisPoolLayoutChecks
   3 import AspisCombinedLog30
   4 
   5 set_option linter.unusedSimpArgs false
   6 noncomputable section
   7 namespace AspisRefine.Pool.VaultConfig.Write6
   8 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Combined30
   9 open aspis_statement.pool_v1.pair_forest_accounts
  10 
  11 theorem validated_page_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  12     (program : solana_pubkey.Pubkey) (laneAccount page : solana_account_info.AccountInfo)
  13     (lane : PoolV1PairForestLaneStateV1) (writable : Bool) (hint : Option U8)
  14     (header : history.RootPageHeaderV1)
  15     (h : pair_forest.validate_lane_current_page program laneAccount page lane writable hint = .ok (.Ok header)) :
  16     page.owner = program := by
  17   unfold pair_forest.validate_lane_current_page at h
  18   obtain ⟨location,hlocation,h⟩ := bind_ok_inv _ _ _ h
  19   obtain ⟨guard,hguard,h⟩ := bind_ok_inv _ _ _ h
  20   cases guard with
  21   | Ok u => cases u; exact program_owner eqRow page program writable hguard
  22   | Err e =>
  23     simp [core.result.Result.Insts.CoreOpsTry.branch,
  24       core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  25       core.convert.FromSame,bind_tc_eq] at h
  26 
  27 theorem zeroed_page_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  28     (program : solana_pubkey.Pubkey) (page : solana_account_info.AccountInfo)
  29     (h : pair_forest.account_is_zeroed_program_page page program = .ok (.Ok true)) :
  30     page.owner = program := by
  31   classical
  32   unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  33   by_contra different
  34   simp [pair_forest.account_is_zeroed_program_page, core.cmp.impls.PartialEqShared.ne,
  35     core.cmp.PartialEq.ne.default, eqRow,different,bind_tc_eq] at h
  36 
  37 def selected_deposit_page (mode : pair_forest.PairForestDepositPageModeV1) : Usize :=
  38   match mode with
  39   | .FreshRollover _ _ _ => 3#usize
  40   | _ => pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX
  41 
  42 /-- Selection authenticates the original page metadata, including the fresh
  43 System-owned alternatives, before the optional creation/read-back CPI. -/
  44 theorem deposit_page_input_owner
  45     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  46     (program system : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  47     (la current : solana_account_info.AccountInfo) (lane : PoolV1PairForestLaneStateV1)
  48     (sequence : U64) (mode : pair_forest.PairForestDepositPageModeV1) (tokenStart count : Usize)
  49     (systemId : solana_sdk_ids.system_program.id = .ok system)
  50     (currentInput : Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok current)
  51     (h : pair_forest.select_deposit_page_mode_v1 program accounts la current lane sequence = .ok (.Ok (mode,tokenStart,count))) :
  52     ∃ page, Slice.index_usize accounts (selected_deposit_page mode) = .ok page ∧
  53       (page.owner = program ∨ page.owner = system) := by
  54   unfold pair_forest.select_deposit_page_mode_v1 at h
  55   trace_steps h
  56   all_goals
  57     have he := Result.ok_injective h
  58     try casesm* _ × _
  59     cases he
  60     simp only [selected_deposit_page]
  61     first
  62     | (refine ⟨current,currentInput,?_⟩
  63        exact fresh_input_owner eqRow current program _ system _ _ systemId (by assumption))
  64     | (refine ⟨current,currentInput,Or.inl ?_⟩
  65        exact validated_page_owner eqRow program la current lane _ _ _ (by assumption))
  66     | (refine ⟨_,by assumption,?_⟩
  67        exact fresh_input_owner eqRow _ program _ system _ _ systemId (by assumption))
  68 
  69 theorem prepared_deposit_page_index {R : Type}
  70     (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
  71     (accounts : Slice solana_account_info.AccountInfo) (la current : solana_account_info.AccountInfo)
  72     (mode : pair_forest.PairForestDepositPageModeV1) (rent : solana_rent.Rent)
  73     (r s : R) (index : Usize) (created : Option Usize)
  74     (h : pair_forest.prepare_deposit_writable_page_v1 inst program accounts la current mode rent r =
  75       .ok (.Ok (index,created),s)) : index = selected_deposit_page mode := by
  76   unfold pair_forest.prepare_deposit_writable_page_v1 at h
  77   trace_steps h
  78   all_goals
  79     have he := Result.ok_injective h
  80     try casesm* _ × _
  81     cases he
  82     rfl
  83 
  84 set_option pp.fullNames true
  85 set_option pp.piBinderNames true
  86 #check @validated_page_owner
  87 #check @zeroed_page_owner
  88 #check @deposit_page_input_owner
  89 #check @prepared_deposit_page_index
  90 #print axioms validated_page_owner
  91 #print axioms zeroed_page_owner
  92 #print axioms deposit_page_input_owner
  93 #print axioms prepared_deposit_page_index
  94 end AspisRefine.Pool.VaultConfig.Write6
  95 end
```

```text
AspisRefine.Pool.VaultConfig.Write6.validated_page_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (program : solana_pubkey.Pubkey) (laneAccount page : AspisX2.solana_account_info.AccountInfo)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1) (writable : Bool)
  (hint : Option Aeneas.Std.U8) (header : AspisX2.history.RootPageHeaderV1)
  (h :
    AspisX2.pair_forest.validate_lane_current_page program laneAccount page lane writable hint =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok header)),
  page.owner = program
AspisRefine.Pool.VaultConfig.Write6.zeroed_page_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (program : solana_pubkey.Pubkey) (page : AspisX2.solana_account_info.AccountInfo)
  (h :
    AspisX2.pair_forest.account_is_zeroed_program_page page program =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok Bool.true)),
  page.owner = program
AspisRefine.Pool.VaultConfig.Write6.deposit_page_input_owner : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (program system : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (la current : AspisX2.solana_account_info.AccountInfo)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1) (sequence : Aeneas.Std.U64)
  (mode : AspisX2.pair_forest.PairForestDepositPageModeV1) (tokenStart count : Aeneas.Std.Usize)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (currentInput :
    accounts.index_usize AspisX2.pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = Aeneas.Std.Result.ok current)
  (h :
    AspisX2.pair_forest.select_deposit_page_mode_v1 program accounts la current lane sequence =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (mode, tokenStart, count))),
  ∃ page,
    accounts.index_usize (AspisRefine.Pool.VaultConfig.Write6.selected_deposit_page mode) = Aeneas.Std.Result.ok page ∧
      (page.owner = program ∨ page.owner = system)
@AspisRefine.Pool.VaultConfig.Write6.prepared_deposit_page_index : ∀ {R : Type}
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (la current : AspisX2.solana_account_info.AccountInfo) (mode : AspisX2.pair_forest.PairForestDepositPageModeV1)
  (rent : AspisX2.solana_rent.Rent) (r s : R) (index : Aeneas.Std.Usize) (created : Option Aeneas.Std.Usize)
  (h :
    AspisX2.pair_forest.prepare_deposit_writable_page_v1 inst program accounts la current mode rent r =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (index, created), s)),
  index = AspisRefine.Pool.VaultConfig.Write6.selected_deposit_page mode
'AspisRefine.Pool.VaultConfig.Write6.validated_page_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.zeroed_page_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.deposit_page_input_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.Pool.VaultConfig.Write6.prepared_deposit_page_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]

```

## AspisVaultWriteTerminal6.lean

SHA256 `9ba7088f9dd0b49cd522603db90403a2fa43220aeb7e17350d378ed32224001e`; final receipt `VAULT-CONFIG-r6-terminal-02`.

```lean
   1 import AspisVaultWriteLoads6
   2 import AspisVaultWriteLogRanges6
   3 import AspisStateMarkerAdmission
   4 import AspisPoolHandlerSourceChecks
   5 import AspisPoolWriteKeyDisjoint
   6 
   7 noncomputable section
   8 namespace AspisRefine.Pool.VaultConfig.Write6
   9 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30
  10 
  11 /-- Source phase equations, including the loader omitted from the earlier
  12 terminal_stages projection. All endpoints belong to this computed log. -/
  13 theorem terminal_source_stages {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  14     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  15     (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
  16     (hostOut : Unit) (out : List (Entry R))
  17     (h : terminalTrace inst program accounts data slot rent r () [] = .ok ((.Ok (),s,hostOut),out)) :
  18     ∃ inputs layout marker plan created r1 verified host1 master image l1 l2 l3,
  19       pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
  20       prepareTrace inst program accounts inputs rent r [] = .ok ((.Ok (layout,marker,plan,created),r1),l1) ∧
  21       verifyTrace program accounts inputs layout slot () l1 = .ok ((.Ok verified,host1),l2) ∧
  22       settleTrace inst r1 accounts master layout.token_start plan l2 = .ok ((.Ok (),s),l3) ∧
  23       terminalWrites accounts layout inputs.lane verified image created l3 = .ok (.Ok (),out) := by
  24   unfold terminalTrace at h
  25   repeat' (trace_steps h; casesm _ × _)
  26   all_goals trace_steps h
  27   all_goals
  28     have he := Result.ok_injective h
  29     cases he
  30     try casesm* Unit
  31     exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,by assumption⟩
  32 
  33 /-- Every WRITE in the COMPUTED successful ASQ8 log: lane, current/next
  34 page, and marker. The verifier record and both Pool-call portions contain
  35 no WRITE constructors. Both AppendOne writes are included. -/
  36 theorem terminal_source_facts {R : Type}
  37     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  38     (inst : processor.PoolCpiRuntimeV1 R) (program system : solana_pubkey.Pubkey)
  39     (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8) (slot : U64)
  40     (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
  41     (systemId : solana_sdk_ids.system_program.id = .ok system)
  42     (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),out)) :
  43     ∃ (la pa ma : solana_account_info.AccountInfo) (pi markerIndex ll pl ml : Usize) (created : Option Usize),
  44       Slice.index_usize accounts 2#usize = .ok la ∧
  45       Slice.index_usize accounts pi = .ok pa ∧
  46       Slice.index_usize accounts markerIndex = .ok ma ∧
  47       (pi.val = 3 ∨ pi.val = 4) ∧ (markerIndex.val = 4 ∨ markerIndex.val = 5) ∧
  48       la.owner = program ∧ pa.owner = program ∧ (ma.owner = program ∨ ma.owner = system) ∧
  49       pair_forest.account_data_len_v1 la = .ok (.Ok ll) ∧
  50       pair_forest.account_data_len_v1 pa = .ok (.Ok pl) ∧
  51       pair_forest.created_or_account_data_len_v1 created ma = .ok (.Ok ml) ∧
  52       ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out →
  53         (((a = la ∧ Checked ll start stop bytes) ∨ (a = pa ∧ Checked pl start stop bytes) ∨
  54           (a = ma ∧ Checked ml start stop bytes)) ∧ answer = .Ok () ∧
  55           account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())) := by
  56   unfold run at h
  57   trace_steps h
  58   all_goals
  59     have he := Result.ok_injective h
  60     try casesm* _ × _
  61     cases he
  62     obtain ⟨inputs,layout,marker,plan,created,r1,verified,host1,master,image,l1,l2,l3,hload,hp,hv,hs,hw⟩ :=
  63       terminal_source_stages inst program accounts data slot rent r _ _ _ (by assumption)
  64     unfold prepareTrace at hp
  65     obtain ⟨pre,hprep,hl1⟩ := collect_inv _ Entry.pool [] l1 _ r1 hp
  66     simp only [List.nil_append] at hl1
  67     have layoutSource := prepare_layout_call (logged inst) program accounts inputs rent (r,[]) (r1,pre)
  68       layout marker plan created hprep
  69     obtain ⟨markerInput,markerPrep,markerPosition,markerClassified⟩ :=
  70       AspisRefine.State.prepare_has_classifier (logged inst) program accounts inputs rent (r,[]) (r1,pre)
  71         layout marker plan created hprep
  72     have markerOwner := marker_input_owner eqRow program system markerInput markerPrep systemId markerClassified
  73     obtain ⟨pageInput,pagePosition,pageOwner⟩ := terminal_page_input_owner eqRow program accounts inputs.lane
  74       inputs.withdrawal inputs.hints layout layoutSource
  75     obtain ⟨laneInput,lanePosition,laneOwner⟩ := terminal_loaded_lane_owner eqRow program accounts data inputs hload
  76     obtain ⟨la,pi,pw,pe,pa,ma,ll,pl,ml,hla,hpage,hpa,hma,hll,hpl,hml,facts⟩ :=
  77       terminal_log_ranges accounts layout inputs.lane verified image created l3 _ hw
  78     have laneEq := Result.ok_injective (lanePosition.symm.trans hla)
  79     have laneOwned : la.owner = program := by rw [← laneEq]; exact laneOwner
  80     have selected := terminal_page_selected_index layout la.key inputs.lane.tree.root
  81       verified.authenticated.value.verified_afterstate pi pw pe hpage
  82     have pagePosition' : Slice.index_usize accounts pi = .ok pageInput := by rw [selected]; exact pagePosition
  83     have pageEq := Result.ok_injective (pagePosition'.symm.trans hpa)
  84     have pageOwned : pa.owner = program := by rw [← pageEq]; exact pageOwner
  85     have markerEq := Result.ok_injective (markerPosition.symm.trans hma)
  86     have markerOwned : ma.owner = program ∨ ma.owner = system := by rw [← markerEq]; exact markerOwner
  87     have pageIndices := terminal_page_index_source program accounts inputs.lane inputs.withdrawal inputs.hints layout
  88       layoutSource la.key verified.authenticated.value.verified_afterstate pi pw pe hpage
  89     have layoutChecks := spend_layout_checks program accounts inputs.lane inputs.withdrawal inputs.hints layout layoutSource
  90     obtain ⟨ix,infos,p,d,hi,hl2⟩ := verifyTrace_log _ _ _ _ _ _ _ _ _ _ hv
  91     unfold settleTrace at hs
  92     obtain ⟨post,hsettle,hl3⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
  93     refine ⟨la,pa,ma,pi,layout.marker_index,ll,pl,ml,created,hla,hpa,hma,pageIndices.1,
  94       layoutChecks.2.1,laneOwned,pageOwned,markerOwned,hll,hpl,hml,?_⟩
  95     intro a start stop bytes answer member
  96     rcases facts a start stop bytes answer member with old | good
  97     · rw [hl3,hl2,hl1] at old
  98       simp only [List.mem_append,List.mem_singleton] at old
  99       rcases old with (old | bad) | old
 100       · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
 101         cases bad
 102       · cases bad
 103       · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
 104         cases bad
 105     · exact good
 106 
 107 set_option pp.fullNames true
 108 set_option pp.piBinderNames true
 109 #check @terminal_source_stages
 110 #check @terminal_source_facts
 111 #print axioms terminal_source_stages
 112 #print axioms terminal_source_facts
 113 end AspisRefine.Pool.VaultConfig.Write6
 114 end
```

```text
@AspisRefine.Pool.VaultConfig.Write6.terminal_source_stages : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (hostOut : Unit) (out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.Pool.Combined30.terminalTrace inst program accounts data slot rent r () [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s, hostOut), out)),
  ∃ inputs layout marker plan created r1 verified host1 master image l1 l2 l3,
    AspisX2.pair_forest.load_terminal_inputs_v1 program accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      AspisRefine.Pool.Combined30.prepareTrace inst program accounts inputs rent r [] =
          Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (layout, marker, plan, created), r1), l1) ∧
        AspisRefine.Pool.Combined30.verifyTrace program accounts inputs layout slot () l1 =
            Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok verified, host1), l2) ∧
          AspisRefine.Pool.Combined30.settleTrace inst r1 accounts master layout.token_start plan l2 =
              Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), l3) ∧
            AspisRefine.Pool.Combined30.terminalWrites accounts layout inputs.lane verified image created l3 =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)
@AspisRefine.Pool.VaultConfig.Write6.terminal_source_facts : ∀ {R : Type}
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program system : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (out : List (AspisRefine.Pool.Combined30.Entry R))
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (h :
    AspisRefine.Pool.Combined30.run inst program accounts data slot rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), out)),
  ∃ la pa ma pi markerIndex ll pl ml created,
    accounts.index_usize 2#usize = Aeneas.Std.Result.ok la ∧
      accounts.index_usize pi = Aeneas.Std.Result.ok pa ∧
        accounts.index_usize markerIndex = Aeneas.Std.Result.ok ma ∧
          (↑pi = 3 ∨ ↑pi = 4) ∧
            (↑markerIndex = 4 ∨ ↑markerIndex = 5) ∧
              la.owner = program ∧
                pa.owner = program ∧
                  (ma.owner = program ∨ ma.owner = system) ∧
                    AspisX2.pair_forest.account_data_len_v1 la =
                        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ll) ∧
                      AspisX2.pair_forest.account_data_len_v1 pa =
                          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok pl) ∧
                        AspisX2.pair_forest.created_or_account_data_len_v1 created ma =
                            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ml) ∧
                          ∀ (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize)
                            (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
                            (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
                            AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer ∈ out →
                              (a = la ∧ AspisRefine.Pool.VaultConfig.Write6.Checked ll start stop bytes ∨
                                  a = pa ∧ AspisRefine.Pool.VaultConfig.Write6.Checked pl start stop bytes ∨
                                    a = ma ∧ AspisRefine.Pool.VaultConfig.Write6.Checked ml start stop bytes) ∧
                                answer = Aeneas.Std.core.result.Result.Ok () ∧
                                  AspisX2.account_write.write_account_data_v1 a start stop bytes =
                                    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisRefine.Pool.VaultConfig.Write6.terminal_source_stages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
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
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
'AspisRefine.Pool.VaultConfig.Write6.terminal_source_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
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
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]

```

