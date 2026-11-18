# X21 emitted write/read-order excerpts

Source: W/x21env/joint/src/AspisX2/Funs.lean; SHA256 `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc`, pin 25693841f3e. Line numbers are in that source, not the historical checked-out host-record copy. Read-only source inspection; no emission regeneration.

## Lines 18655–18681

```lean
18655     Source: 'programs/aspis-pool/src/pair_forest.rs', lines 1450:0-1482:1 -/
18656 def pair_forest.write_root_page_v1
18657   (page : solana_account_info.AccountInfo)
18658   (write : pair_forest.RootPageWriteV1) :
18659   Result (core.result.Result Unit solana_program_error.ProgramError)
18660   := do
18661   match write with
18662   | pair_forest.RootPageWriteV1.TwoRootPrefix «prefix» =>
18663     let s ← lift (Array.to_slice «prefix»)
18664     let i ← history.ROOT_PAGE_TWO_ROOT_PREFIX_BYTES
18665     account_write.write_account_data_v1 page 0#usize i s
18666   | pair_forest.RootPageWriteV1.AppendOne append =>
18667     let s ← lift (Array.to_slice append.root_bytes)
18668     let r ←
18669       account_write.write_account_data_v1 page append.root_start
18670         append.root_end s
18671     match r with
18672     | core.result.Result.Ok _ =>
18673       let s1 ← lift (Array.to_slice append.filled_bytes)
18674       account_write.write_account_data_v1 page append.filled_start
18675         append.filled_end s1
18676     | core.result.Result.Err _ => ok r
18677   | pair_forest.RootPageWriteV1.OneRootPrefix «prefix» =>
18678     let s ← lift (Array.to_slice «prefix»)
18679     let i ← history.ROOT_PAGE_ONE_ROOT_PREFIX_BYTES
18680     account_write.write_account_data_v1 page 0#usize i s
18681 
```

## Lines 18778–18832

```lean
18778       error.PoolV1ProgramError.InvalidFreshAccount)
18779 
18780 /-- [aspis_pool::pair_forest::write_deposit_accounts_v1]:
18781     Source: 'programs/aspis-pool/src/pair_forest.rs', lines 1310:0-1345:1 -/
18782 def pair_forest.write_deposit_accounts_v1
18783   (accounts : Slice solana_account_info.AccountInfo)
18784   (writable_page_index : Std.Usize) (created_page_data_len : Option Std.Usize)
18785   (mode : pair_forest.PairForestDepositPageModeV1)
18786   (inputs : pair_forest.DepositInputsV1) :
18787   Result (core.result.Result Unit solana_program_error.ProgramError)
18788   := do
18789   let ai ←
18790     Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX
18791   let (page_index, page_write, page_error) ←
18792     pair_forest.deposit_page_write_v1 mode writable_page_index ai.key inputs
18793   let ai1 ← Slice.index_usize accounts page_index
18794   let r ← pair_forest.account_data_len_v1 ai
18795   match r with
18796   | core.result.Result.Ok len =>
18797     let r1 ←
18798       pair_forest.created_or_account_data_len_v1 created_page_data_len ai1
18799     match r1 with
18800     | core.result.Result.Ok len1 =>
18801       let s ← lift (Array.to_slice inputs.next_lane_image)
18802       let i := Slice.len s
18803       let i1 ←
18804         aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES
18805       let b ← pair_forest.write_range_fits_v1 len 0#usize i1 i
18806       if b
18807       then
18808         let b1 ← pair_forest.root_page_write_fits_v1 page_write len1
18809         if b1
18810         then
18811           let s1 ← lift (Array.to_slice inputs.next_lane_image)
18812           let r2 ← account_write.write_account_data_v1 ai 0#usize i1 s1
18813           match r2 with
18814           | core.result.Result.Ok _ =>
18815             pair_forest.write_root_page_v1 ai1 page_write
18816           | core.result.Result.Err _ => ok r2
18817         else
18818           let pe ←
18819             core.convert.IntoFrom.into
18820               solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
18821               page_error
18822           ok (core.result.Result.Err pe)
18823       else
18824         let pe ←
18825           core.convert.IntoFrom.into
18826             solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
18827             error.PoolV1ProgramError.InvalidAccountType
18828         ok (core.result.Result.Err pe)
18829     | core.result.Result.Err err => ok (core.result.Result.Err err)
18830   | core.result.Result.Err err => ok (core.result.Result.Err err)
18831 
18832 /-- [aspis_pool::vault::exact_five_accounts]:
```

## Lines 19422–19456

```lean
19422 def pair_forest.settle_deposit_transfer_v1
19423   {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
19424   (runtime : R) (accounts : Slice solana_account_info.AccountInfo)
19425   (token_start : Std.Usize) (transfer_plan : vault.LegacyDepositTransferPlanV1)
19426   :
19427   Result ((core.result.Result Unit solana_program_error.ProgramError) × R)
19428   := do
19429   let i ← lift (Std.Usize.wrapping_add token_start 5#usize)
19430   let token_accounts ←
19431     core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
19432       solana_account_info.AccountInfo) accounts
19433       { start := token_start, «end» := i }
19434   let (r, _) ← vault.exact_transfer_account_infos_v1 token_accounts
19435   match r with
19436   | core.result.Result.Ok infos =>
19437     let s ← lift (Array.to_slice infos)
19438     let (r1, runtime1) ←
19439       processorPoolCpiRuntimeV1Inst.invoke_copy_two_v1 runtime
19440         transfer_plan.instruction s 0#usize 2#usize
19441     let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
19442     match cf with
19443     | core.ops.control_flow.ControlFlow.Continue val =>
19444       let (source_after, vault_after) := val
19445       let s1 := alloc.vec.Vec.deref source_after.copied_data
19446       let s2 := alloc.vec.Vec.deref vault_after.copied_data
19447       let r2 ←
19448         vault.validate_exact_deposit_delta_v1 token_accounts transfer_plan s1
19449           s2
19450       ok (r2, runtime1)
19451     | core.ops.control_flow.ControlFlow.Break residual =>
19452       let r2 ←
19453         core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
19454           Unit (core.convert.FromSame solana_program_error.ProgramError)
19455           residual
19456       ok (r2, runtime1)
```

## Lines 20412–20466

```lean
20412 def pair_forest.process_pair_forest_deposit_with_runtime_v1
20413   {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
20414   (program_id : solana_pubkey.Pubkey)
20415   (accounts : Slice solana_account_info.AccountInfo)
20416   (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) :
20417   Result ((core.result.Result Unit solana_program_error.ProgramError) × R)
20418   := do
20419   let r ←
20420     pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data
20421   match r with
20422   | core.result.Result.Ok inputs =>
20423     let ai ←
20424       Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX
20425     let ai1 ←
20426       Slice.index_usize accounts
20427         pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX
20428     let r1 ←
20429       pair_forest.select_deposit_page_mode_v1 program_id accounts ai ai1
20430         inputs.lane inputs.append.root_sequence
20431     match r1 with
20432     | core.result.Result.Ok selected =>
20433       let (mode, token_start, expected_accounts) := selected
20434       let r2 ←
20435         pair_forest.plan_deposit_transfer_v1 program_id accounts inputs
20436           token_start expected_accounts
20437       match r2 with
20438       | core.result.Result.Ok plan =>
20439         let (r3, runtime1) ←
20440           pair_forest.prepare_deposit_writable_page_v1
20441             processorPoolCpiRuntimeV1Inst program_id accounts ai ai1 mode rent
20442             runtime
20443         match r3 with
20444         | core.result.Result.Ok prepared =>
20445           let (writable_page_index, created_page_data_len) := prepared
20446           let (r4, runtime2) ←
20447             pair_forest.settle_deposit_transfer_v1
20448               processorPoolCpiRuntimeV1Inst runtime1 accounts token_start plan
20449           match r4 with
20450           | core.result.Result.Ok _ =>
20451             let r5 ←
20452               pair_forest.write_deposit_accounts_v1 accounts
20453                 writable_page_index created_page_data_len mode inputs
20454             ok (r5, runtime2)
20455           | core.result.Result.Err _ => ok (r4, runtime2)
20456         | core.result.Result.Err err =>
20457           ok (core.result.Result.Err err, runtime1)
20458       | core.result.Result.Err err => ok (core.result.Result.Err err, runtime)
20459     | core.result.Result.Err err => ok (core.result.Result.Err err, runtime)
20460   | core.result.Result.Err err => ok (core.result.Result.Err err, runtime)
20461 
20462 /-- [aspis_pool::pair_forest::plan_pair_forest_spend_layout_v1]:
20463     Source: 'programs/aspis-pool/src/pair_forest.rs', lines 1681:0-1792:1 -/
20464 def pair_forest.plan_pair_forest_spend_layout_v1
20465   (program_id : solana_pubkey.Pubkey)
20466   (accounts : Slice solana_account_info.AccountInfo)
```

## Lines 25700–25752

```lean
25700 def pair_forest.settle_terminal_withdrawal_v1
25701   {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
25702   (runtime : R) (accounts : Slice solana_account_info.AccountInfo)
25703   (master_account : solana_account_info.AccountInfo) (token_start : Std.Usize)
25704   (withdrawal_plan : Option vault.LegacyWithdrawalTransferPlanV1) :
25705   Result ((core.result.Result Unit solana_program_error.ProgramError) × R)
25706   := do
25707   match withdrawal_plan with
25708   | none => ok (core.result.Result.Ok (), runtime)
25709   | some plan =>
25710     let i ← lift (Std.Usize.wrapping_add token_start 5#usize)
25711     let token_accounts ←
25712       core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
25713         solana_account_info.AccountInfo) accounts
25714         { start := token_start, «end» := i }
25715     let (r, _) ←
25716       vault.exact_withdrawal_transfer_account_infos_v1 token_accounts
25717     match r with
25718     | core.result.Result.Ok infos =>
25719       let s ←
25720         solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref
25721           master_account.key
25722       let s1 ←
25723         lift (Array.to_slice (Array.make 1#usize [ plan.authority_bump ]))
25724       let seeds ←
25725         lift (Array.to_slice
25726           (Array.make 3#usize [ vault.POOL_V1_VAULT_AUTHORITY_SEED, s, s1 ]))
25727       let s2 ← lift (Array.to_slice infos)
25728       let s3 ← lift (Array.to_slice (Array.make 1#usize [ seeds ]))
25729       let (r1, runtime1) ←
25730         processorPoolCpiRuntimeV1Inst.invoke_signed_copy_two_v1 runtime
25731           plan.instruction s2 s3 0#usize 2#usize
25732       let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
25733       match cf with
25734       | core.ops.control_flow.ControlFlow.Continue val =>
25735         let (vault_after, destination_after) := val
25736         let s4 := alloc.vec.Vec.deref vault_after.copied_data
25737         let s5 := alloc.vec.Vec.deref destination_after.copied_data
25738         let r2 ←
25739           vault.validate_exact_withdrawal_delta_v1 token_accounts plan s4 s5
25740         let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
25741         match cf1 with
25742         | core.ops.control_flow.ControlFlow.Continue _ =>
25743           ok (core.result.Result.Ok (), runtime1)
25744         | core.ops.control_flow.ControlFlow.Break residual =>
25745           let r3 ←
25746             core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
25747               Unit (core.convert.FromSame solana_program_error.ProgramError)
25748               residual
25749           ok (r3, runtime1)
25750       | core.ops.control_flow.ControlFlow.Break residual =>
25751         let r2 ←
25752           core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
```

## Lines 25796–25879

```lean
25796 def pair_forest.write_terminal_accounts_v1
25797   (accounts : Slice solana_account_info.AccountInfo)
25798   (layout : pair_forest.PairForestSpendLayoutV1)
25799   (lane :
25800   aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
25801   (verified : pair_forest.TerminalVerifiedV1)
25802   (marker_image : Array Std.U8 208#usize)
25803   (created_marker_data_len : Option Std.Usize) :
25804   Result (core.result.Result Unit solana_program_error.ProgramError)
25805   := do
25806   let ai ← Slice.index_usize accounts 2#usize
25807   let pvpftrv ←
25808     pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value
25809       verified.authenticated
25810   let (page_index, page_write, page_error) ←
25811     pair_forest.terminal_page_write_v1 layout.page ai.key lane.tree.root
25812       pvpftrv.verified_afterstate
25813   let ai1 ← Slice.index_usize accounts page_index
25814   let ai2 ← Slice.index_usize accounts layout.marker_index
25815   let r ← pair_forest.account_data_len_v1 ai
25816   match r with
25817   | core.result.Result.Ok len =>
25818     let r1 ← pair_forest.account_data_len_v1 ai1
25819     match r1 with
25820     | core.result.Result.Ok len1 =>
25821       let r2 ←
25822         pair_forest.created_or_account_data_len_v1 created_marker_data_len ai2
25823       match r2 with
25824       | core.result.Result.Ok len2 =>
25825         let s ← lift (Array.to_slice verified.next_lane_image)
25826         let i := Slice.len s
25827         let i1 ←
25828           aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES
25829         let b ← pair_forest.write_range_fits_v1 len 0#usize i1 i
25830         if b
25831         then
25832           let b1 ← pair_forest.root_page_write_fits_v1 page_write len1
25833           if b1
25834           then
25835             let s1 ← lift (Array.to_slice marker_image)
25836             let i2 := Slice.len s1
25837             let b2 ←
25838               pair_forest.write_range_fits_v1 len2 0#usize
25839                 aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
25840                 i2
25841             if b2
25842             then
25843               let s2 ← lift (Array.to_slice verified.next_lane_image)
25844               let r3 ← account_write.write_account_data_v1 ai 0#usize i1 s2
25845               match r3 with
25846               | core.result.Result.Ok _ =>
25847                 let r4 ← pair_forest.write_root_page_v1 ai1 page_write
25848                 match r4 with
25849                 | core.result.Result.Ok _ =>
25850                   let s3 ← lift (Array.to_slice marker_image)
25851                   account_write.write_account_data_v1 ai2 0#usize
25852                     aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
25853                     s3
25854                 | core.result.Result.Err _ => ok r4
25855               | core.result.Result.Err _ => ok r3
25856             else
25857               let pe ←
25858                 core.convert.IntoFrom.into
25859                   solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
25860                   error.PoolV1ProgramError.InvalidNullifierMarkerAccount
25861               ok (core.result.Result.Err pe)
25862           else
25863             let pe ←
25864               core.convert.IntoFrom.into
25865                 solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
25866                 page_error
25867             ok (core.result.Result.Err pe)
25868         else
25869           let pe ←
25870             core.convert.IntoFrom.into
25871               solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
25872               error.PoolV1ProgramError.InvalidAccountType
25873           ok (core.result.Result.Err pe)
25874       | core.result.Result.Err err => ok (core.result.Result.Err err)
25875     | core.result.Result.Err err => ok (core.result.Result.Err err)
25876   | core.result.Result.Err err => ok (core.result.Result.Err err)
25877 
25878 /-- [aspis_pool::pair_forest::verify_terminal_v1]:
25879     Source: 'programs/aspis-pool/src/pair_forest.rs', lines 2453:0-2512:1 -/
```

## Lines 27152–27206

```lean
27152 def pair_forest.process_pair_forest_terminal_with_host_v1
27153   {R : Type _} {H : Type _} (processorPoolCpiRuntimeV1Inst :
27154   processor.PoolCpiRuntimeV1 R) (PairForestTerminalHostV1Inst :
27155   pair_forest.PairForestTerminalHostV1 H) (program_id : solana_pubkey.Pubkey)
27156   (accounts : Slice solana_account_info.AccountInfo)
27157   (instruction_data : Slice Std.U8) (current_slot : Std.U64)
27158   (rent : solana_rent.Rent) (runtime : R) (host : H) :
27159   Result ((core.result.Result Unit solana_program_error.ProgramError) × R ×
27160     H)
27161   := do
27162   let r ←
27163     pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data
27164   match r with
27165   | core.result.Result.Ok inputs =>
27166     let (r1, runtime1) ←
27167       pair_forest.prepare_terminal_marker_v1 processorPoolCpiRuntimeV1Inst
27168         program_id accounts inputs rent runtime
27169     match r1 with
27170     | core.result.Result.Ok prepared =>
27171       let (layout, ready_marker, withdrawal_plan, created_marker_data_len) :=
27172         prepared
27173       let (r2, host1) ←
27174         pair_forest.verify_terminal_v1 PairForestTerminalHostV1Inst program_id
27175           accounts inputs layout current_slot host
27176       match r2 with
27177       | core.result.Result.Ok verified =>
27178         let ai ← Slice.index_usize accounts 0#usize
27179         let (r3, runtime2) ←
27180           pair_forest.settle_terminal_withdrawal_v1
27181             processorPoolCpiRuntimeV1Inst runtime1 accounts ai
27182             layout.token_start withdrawal_plan
27183         match r3 with
27184         | core.result.Result.Ok _ =>
27185           let a ←
27186             nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker
27187               ready_marker
27188           let r4 ←
27189             pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane
27190               verified a created_marker_data_len
27191           match r4 with
27192           | core.result.Result.Ok _ =>
27193             let s ← lift (Array.to_slice verified.result_bytes)
27194             let host2 ← PairForestTerminalHostV1Inst.set_return_data host1 s
27195             ok (core.result.Result.Ok (), runtime2, host2)
27196           | core.result.Result.Err _ => ok (r4, runtime2, host1)
27197         | core.result.Result.Err _ => ok (r3, runtime2, host1)
27198       | core.result.Result.Err err =>
27199         ok (core.result.Result.Err err, runtime1, host1)
27200     | core.result.Result.Err err =>
27201       ok (core.result.Result.Err err, runtime1, host)
27202   | core.result.Result.Err err =>
27203     ok (core.result.Result.Err err, runtime, host)
27204 
27205 /-- [aspis_pool::pair_forest::process_pair_forest_terminal_v1]:
27206     Source: 'programs/aspis-pool/src/pair_forest.rs', lines 2699:0-2717:1 -/
```

## Lines 27569–27688

```lean
27569 def pair_forest.write_initialize_accounts_v1
27570   (accounts : Slice solana_account_info.AccountInfo)
27571   (created : pair_forest.InitializeCreatedV1)
27572   (master_image : Array Std.U8 384#usize)
27573   (lane_images : Slice (Array Std.U8 768#usize)) :
27574   Result (core.result.Result Unit solana_program_error.ProgramError)
27575   := do
27576   let r ←
27577     pair_forest.initialize_writes_fit_v1 accounts created master_image
27578       lane_images
27579   match r with
27580   | core.result.Result.Ok b =>
27581     if b
27582     then
27583       let ai ←
27584         Slice.index_usize accounts pair_forest.FOREST_MASTER_ACCOUNT_INDEX
27585       let s ← lift (Array.to_slice master_image)
27586       let r1 ←
27587         account_write.write_account_data_v1 ai 0#usize
27588           aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
27589           s
27590       match r1 with
27591       | core.result.Result.Ok _ =>
27592         let i ←
27593           lift (Std.Usize.wrapping_add
27594             pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 0#usize)
27595         let ai1 ← Slice.index_usize accounts i
27596         let a ← Slice.index_usize lane_images 0#usize
27597         let s1 ← lift (Array.to_slice a)
27598         let i1 ←
27599           aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES
27600         let r2 ← account_write.write_account_data_v1 ai1 0#usize i1 s1
27601         match r2 with
27602         | core.result.Result.Ok _ =>
27603           let i2 ←
27604             lift (Std.Usize.wrapping_add
27605               pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 1#usize)
27606           let ai2 ← Slice.index_usize accounts i2
27607           let a1 ← Slice.index_usize lane_images 1#usize
27608           let s2 ← lift (Array.to_slice a1)
27609           let r3 ← account_write.write_account_data_v1 ai2 0#usize i1 s2
27610           match r3 with
27611           | core.result.Result.Ok _ =>
27612             let i3 ←
27613               lift (Std.Usize.wrapping_add
27614                 pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 2#usize)
27615             let ai3 ← Slice.index_usize accounts i3
27616             let a2 ← Slice.index_usize lane_images 2#usize
27617             let s3 ← lift (Array.to_slice a2)
27618             let r4 ← account_write.write_account_data_v1 ai3 0#usize i1 s3
27619             match r4 with
27620             | core.result.Result.Ok _ =>
27621               let i4 ←
27622                 lift (Std.Usize.wrapping_add
27623                   pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 3#usize)
27624               let ai4 ← Slice.index_usize accounts i4
27625               let a3 ← Slice.index_usize lane_images 3#usize
27626               let s4 ← lift (Array.to_slice a3)
27627               let r5 ← account_write.write_account_data_v1 ai4 0#usize i1 s4
27628               match r5 with
27629               | core.result.Result.Ok _ =>
27630                 let i5 ←
27631                   lift (Std.Usize.wrapping_add
27632                     pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 4#usize)
27633                 let ai5 ← Slice.index_usize accounts i5
27634                 let a4 ← Slice.index_usize lane_images 4#usize
27635                 let s5 ← lift (Array.to_slice a4)
27636                 let r6 ←
27637                   account_write.write_account_data_v1 ai5 0#usize i1 s5
27638                 match r6 with
27639                 | core.result.Result.Ok _ =>
27640                   let i6 ←
27641                     lift (Std.Usize.wrapping_add
27642                       pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 5#usize)
27643                   let ai6 ← Slice.index_usize accounts i6
27644                   let a5 ← Slice.index_usize lane_images 5#usize
27645                   let s6 ← lift (Array.to_slice a5)
27646                   let r7 ←
27647                     account_write.write_account_data_v1 ai6 0#usize i1 s6
27648                   match r7 with
27649                   | core.result.Result.Ok _ =>
27650                     let i7 ←
27651                       lift (Std.Usize.wrapping_add
27652                         pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 6#usize)
27653                     let ai7 ← Slice.index_usize accounts i7
27654                     let a6 ← Slice.index_usize lane_images 6#usize
27655                     let s7 ← lift (Array.to_slice a6)
27656                     let r8 ←
27657                       account_write.write_account_data_v1 ai7 0#usize i1 s7
27658                     match r8 with
27659                     | core.result.Result.Ok _ =>
27660                       let i8 ←
27661                         lift (Std.Usize.wrapping_add
27662                           pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 7#usize)
27663                       let ai8 ← Slice.index_usize accounts i8
27664                       let a7 ← Slice.index_usize lane_images 7#usize
27665                       let s8 ← lift (Array.to_slice a7)
27666                       let r9 ←
27667                         account_write.write_account_data_v1 ai8 0#usize i1 s8
27668                       match r9 with
27669                       | core.result.Result.Ok _ =>
27670                         ok (core.result.Result.Ok ())
27671                       | core.result.Result.Err _ => ok r9
27672                     | core.result.Result.Err _ => ok r8
27673                   | core.result.Result.Err _ => ok r7
27674                 | core.result.Result.Err _ => ok r6
27675               | core.result.Result.Err _ => ok r5
27676             | core.result.Result.Err _ => ok r4
27677           | core.result.Result.Err _ => ok r3
27678         | core.result.Result.Err _ => ok r2
27679       | core.result.Result.Err _ => ok r1
27680     else
27681       let pe ←
27682         core.convert.IntoFrom.into
27683           solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
27684           error.PoolV1ProgramError.InvalidFreshAccount
27685       ok (core.result.Result.Err pe)
27686   | core.result.Result.Err err => ok (core.result.Result.Err err)
27687 
27688 /-- [aspis_pool::pair_forest::require_initialize_account_zeroed_v1]:
```

## Lines 29094–29198

```lean
29094 def pair_forest.process_pair_forest_initialize_with_runtime_v1
29095   {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
29096   (program_id : solana_pubkey.Pubkey)
29097   (accounts : Slice solana_account_info.AccountInfo)
29098   (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) :
29099   Result ((core.result.Result Unit solana_program_error.ProgramError) × R)
29100   := do
29101   let r ←
29102     pair_forest.require_exact_account_count accounts
29103       pair_forest.POOL_V1_PAIR_FOREST_INITIALIZE_ACCOUNT_COUNT
29104   let cf ← core.result.Result.Insts.CoreOpsTry.branch r
29105   match cf with
29106   | core.ops.control_flow.ControlFlow.Continue _ =>
29107     let r1 ← processor.require_unique_accounts accounts
29108     let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
29109     match cf1 with
29110     | core.ops.control_flow.ControlFlow.Continue _ =>
29111       let r2 ←
29112         pair_forest.decode_forest_initialization_box_v1 instruction_data
29113       let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
29114       match cf2 with
29115       | core.ops.control_flow.ControlFlow.Continue val =>
29116         let ai ←
29117           Slice.index_usize accounts
29118             pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX
29119         let ai1 ←
29120           Slice.index_usize accounts
29121             pair_forest.FOREST_INIT_TOKEN_PROGRAM_ACCOUNT_INDEX
29122         let ai2 ←
29123           Slice.index_usize accounts
29124             pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX
29125         let ai3 ←
29126           Slice.index_usize accounts
29127             pair_forest.FOREST_INIT_SYSTEM_ACCOUNT_INDEX
29128         let r3 ← processor.require_payer_and_system_program ai2 ai3
29129         let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
29130         match cf3 with
29131         | core.ops.control_flow.ControlFlow.Continue _ =>
29132           let r4 ← processor.require_token_program_account ai1
29133           let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
29134           match cf4 with
29135           | core.ops.control_flow.ControlFlow.Continue _ =>
29136             let r5 ← pair_forest.require_forest_mint_account val ai
29137             let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
29138             match cf5 with
29139             | core.ops.control_flow.ControlFlow.Continue _ =>
29140               let r6 ←
29141                 pair_forest.plan_initialize_accounts_v1 program_id accounts
29142               match r6 with
29143               | core.result.Result.Ok plan =>
29144                 let r7 ←
29145                   pair_forest.forest_master_image_box_v1 plan.expected_master
29146                     val plan.master_bump
29147                 match r7 with
29148                 | core.result.Result.Ok image =>
29149                   let r8 ←
29150                     pair_forest.genesis_lane_images_v1 plan.expected_master
29151                       plan.lane_bumps
29152                   match r8 with
29153                   | core.result.Result.Ok images =>
29154                     let (r9, runtime1) ←
29155                       pair_forest.create_initialize_accounts_v1
29156                         processorPoolCpiRuntimeV1Inst program_id accounts plan
29157                         runtime
29158                     match r9 with
29159                     | core.result.Result.Ok created =>
29160                       let r10 ←
29161                         pair_forest.require_initialize_accounts_zeroed_v1
29162                           program_id accounts created rent
29163                       match r10 with
29164                       | core.result.Result.Ok _ =>
29165                         let s := alloc.vec.Vec.deref images
29166                         let r11 ←
29167                           pair_forest.write_initialize_accounts_v1 accounts
29168                             created image s
29169                         ok (r11, runtime1)
29170                       | core.result.Result.Err _ => ok (r10, runtime1)
29171                     | core.result.Result.Err err =>
29172                       ok (core.result.Result.Err err, runtime1)
29173                   | core.result.Result.Err err =>
29174                     ok (core.result.Result.Err err, runtime)
29175                 | core.result.Result.Err err =>
29176                   ok (core.result.Result.Err err, runtime)
29177               | core.result.Result.Err err =>
29178                 ok (core.result.Result.Err err, runtime)
29179             | core.ops.control_flow.ControlFlow.Break residual =>
29180               let r6 ←
29181                 core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
29182                   Unit (core.convert.FromSame
29183                   solana_program_error.ProgramError) residual
29184               ok (r6, runtime)
29185           | core.ops.control_flow.ControlFlow.Break residual =>
29186             let r5 ←
29187               core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
29188                 Unit (core.convert.FromSame solana_program_error.ProgramError)
29189                 residual
29190             ok (r5, runtime)
29191         | core.ops.control_flow.ControlFlow.Break residual =>
29192           let r4 ←
29193             core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
29194               Unit (core.convert.FromSame solana_program_error.ProgramError)
29195               residual
29196           ok (r4, runtime)
29197       | core.ops.control_flow.ControlFlow.Break residual =>
29198         let r3 ←
```

## Lines 29318–29373

```lean
29318 def pair_forest.write_checkpoint_accounts_v1
29319   (checkpoint : solana_account_info.AccountInfo)
29320   (master : solana_account_info.AccountInfo) (checkpoint_data_len : Std.Usize)
29321   (checkpoint_image : Array Std.U8 192#usize)
29322   (next_master_image : Array Std.U8 384#usize) :
29323   Result (core.result.Result Unit solana_program_error.ProgramError)
29324   := do
29325   let r ← pair_forest.account_data_len_v1 master
29326   let cf ← core.result.Result.Insts.CoreOpsTry.branch r
29327   match cf with
29328   | core.ops.control_flow.ControlFlow.Continue val =>
29329     let s ← lift (Array.to_slice checkpoint_image)
29330     let i := Slice.len s
29331     let b ←
29332       pair_forest.write_range_fits_v1 checkpoint_data_len 0#usize
29333         aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
29334         i
29335     if b
29336     then
29337       let s1 ← lift (Array.to_slice next_master_image)
29338       let i1 := Slice.len s1
29339       let b1 ←
29340         pair_forest.write_range_fits_v1 val 0#usize
29341           aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
29342           i1
29343       if b1
29344       then
29345         let s2 ← lift (Array.to_slice checkpoint_image)
29346         let r1 ←
29347           account_write.write_account_data_v1 checkpoint 0#usize
29348             aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
29349             s2
29350         match r1 with
29351         | core.result.Result.Ok _ =>
29352           let s3 ← lift (Array.to_slice next_master_image)
29353           account_write.write_account_data_v1 master 0#usize
29354             aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
29355             s3
29356         | core.result.Result.Err _ => ok r1
29357       else
29358         let pe ←
29359           core.convert.IntoFrom.into
29360             solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
29361             error.PoolV1ProgramError.InvalidAccountType
29362         ok (core.result.Result.Err pe)
29363     else
29364       let pe ←
29365         core.convert.IntoFrom.into
29366           solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
29367           error.PoolV1ProgramError.InvalidFreshAccount
29368       ok (core.result.Result.Err pe)
29369   | core.ops.control_flow.ControlFlow.Break residual =>
29370     core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
29371       Unit (core.convert.FromSame solana_program_error.ProgramError) residual
29372 
29373 /-- [aspis_pool::pair_forest::checkpoint_zeroed_data_len_v1]:
```

## Lines 29404–29566

```lean
29404 def pair_forest.process_pair_forest_checkpoint_with_runtime_v1
29405   {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
29406   (program_id : solana_pubkey.Pubkey)
29407   (accounts : Slice solana_account_info.AccountInfo)
29408   (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) :
29409   Result ((core.result.Result Unit solana_program_error.ProgramError) × R)
29410   := do
29411   let r ←
29412     pair_forest.decode_pair_forest_checkpoint_instruction_v1 instruction_data
29413   let cf ← core.result.Result.Insts.CoreOpsTry.branch r
29414   match cf with
29415   | core.ops.control_flow.ControlFlow.Continue _ =>
29416     let r1 ←
29417       pair_forest.require_exact_account_count accounts
29418         pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_COUNT
29419     let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
29420     match cf1 with
29421     | core.ops.control_flow.ControlFlow.Continue _ =>
29422       let r2 ← processor.require_unique_accounts accounts
29423       let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
29424       match cf2 with
29425       | core.ops.control_flow.ControlFlow.Continue _ =>
29426         let ai ←
29427           Slice.index_usize accounts pair_forest.FOREST_MASTER_ACCOUNT_INDEX
29428         let i ←
29429           lift (Std.Usize.wrapping_add
29430             pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX
29431             aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT)
29432         let lanes ←
29433           core.slice.index.Slice.index
29434             (core.slice.index.SliceIndexRangeUsizeSlice
29435             solana_account_info.AccountInfo) accounts
29436             {
29437               start := pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX,
29438               «end» := i
29439             }
29440         let ai1 ←
29441           Slice.index_usize accounts
29442             pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX
29443         let ai2 ←
29444           Slice.index_usize accounts
29445             pair_forest.FOREST_CHECKPOINT_PAYER_ACCOUNT_INDEX
29446         let ai3 ←
29447           Slice.index_usize accounts
29448             pair_forest.FOREST_CHECKPOINT_SYSTEM_ACCOUNT_INDEX
29449         let r3 ← processor.require_payer_and_system_program ai2 ai3
29450         let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
29451         match cf3 with
29452         | core.ops.control_flow.ControlFlow.Continue _ =>
29453           let r4 ←
29454             pair_forest.plan_pair_forest_checkpoint_accounts_v1 program_id ai
29455               lanes ai1
29456           let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
29457           match cf4 with
29458           | core.ops.control_flow.ControlFlow.Continue val =>
29459             let r5 ←
29460               processor.plan_fresh_program_pda ai1 program_id val.checkpoint
29461                 aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
29462             let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
29463             match cf5 with
29464             | core.ops.control_flow.ControlFlow.Continue val1 =>
29465               let (r6, runtime1) ←
29466                 pair_forest.create_checkpoint_account_if_needed_v1
29467                   processorPoolCpiRuntimeV1Inst program_id accounts val val1
29468                   runtime
29469               match r6 with
29470               | core.result.Result.Ok created =>
29471                 let r7 ←
29472                   pair_forest.checkpoint_zeroed_data_len_v1 program_id ai1
29473                     created rent
29474                 match r7 with
29475                 | core.result.Result.Ok len =>
29476                   let r8 ←
29477                     pair_forest.write_checkpoint_accounts_v1 ai1 ai len
29478                       val.checkpoint_image val.next_master_image
29479                   ok (r8, runtime1)
29480                 | core.result.Result.Err err =>
29481                   ok (core.result.Result.Err err, runtime1)
29482               | core.result.Result.Err err =>
29483                 ok (core.result.Result.Err err, runtime1)
29484             | core.ops.control_flow.ControlFlow.Break residual =>
29485               let r6 ←
29486                 core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
29487                   Unit (core.convert.FromSame
29488                   solana_program_error.ProgramError) residual
29489               ok (r6, runtime)
29490           | core.ops.control_flow.ControlFlow.Break residual =>
29491             let r5 ←
29492               core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
29493                 Unit (core.convert.FromSame solana_program_error.ProgramError)
29494                 residual
29495             ok (r5, runtime)
29496         | core.ops.control_flow.ControlFlow.Break residual =>
29497           let r4 ←
29498             core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
29499               Unit (core.convert.FromSame solana_program_error.ProgramError)
29500               residual
29501           ok (r4, runtime)
29502       | core.ops.control_flow.ControlFlow.Break residual =>
29503         let r3 ←
29504           core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
29505             Unit (core.convert.FromSame solana_program_error.ProgramError)
29506             residual
29507         ok (r3, runtime)
29508     | core.ops.control_flow.ControlFlow.Break residual =>
29509       let r2 ←
29510         core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
29511           Unit (core.convert.FromSame solana_program_error.ProgramError)
29512           residual
29513       ok (r2, runtime)
29514   | core.ops.control_flow.ControlFlow.Break residual =>
29515     let r1 ←
29516       core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
29517         Unit (core.convert.FromSame solana_program_error.ProgramError) residual
29518     ok (r1, runtime)
29519 
29520 /-- [aspis_pool::processor::{impl aspis_pool::processor::PoolCpiRuntimeV1 for aspis_pool::processor::SolanaPoolCpiRuntimeV1}::invoke_signed_copy_two_v1]:
29521     Source: 'programs/aspis-pool/src/processor.rs', lines 234:4-243:5 -/
29522 def
29523   processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1
29524   (self : processor.SolanaPoolCpiRuntimeV1)
29525   (instruction : solana_instruction.Instruction)
29526   (account_infos : Slice solana_account_info.AccountInfo)
29527   (signer_seeds : Slice (Slice (Slice Std.U8))) (first : Std.Usize)
29528   (second : Std.Usize) :
29529   Result ((core.result.Result (account_write.AccountCopyV1 ×
29530     account_write.AccountCopyV1) solana_program_error.ProgramError) ×
29531     processor.SolanaPoolCpiRuntimeV1)
29532   := do
29533   let r ←
29534     account_write.invoke_signed_copy_two_v1 instruction account_infos
29535       signer_seeds first second
29536   ok (r, self)
29537 
29538 /-- [aspis_pool::processor::{impl aspis_pool::processor::PoolCpiRuntimeV1 for aspis_pool::processor::SolanaPoolCpiRuntimeV1}::invoke_signed_copy_owner_and_account_v1]:
29539     Source: 'programs/aspis-pool/src/processor.rs', lines 216:4-231:5 -/
29540 def
29541   processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1
29542   (self : processor.SolanaPoolCpiRuntimeV1)
29543   (instruction : solana_instruction.Instruction)
29544   (account_infos : Slice solana_account_info.AccountInfo)
29545   (signer_seeds : Slice (Slice (Slice Std.U8))) (owner_index : Std.Usize)
29546   (index : Std.Usize) :
29547   Result ((core.result.Result (solana_pubkey.Pubkey ×
29548     account_write.AccountCopyV1) solana_program_error.ProgramError) ×
29549     processor.SolanaPoolCpiRuntimeV1)
29550   := do
29551   let r ←
29552     account_write.invoke_signed_copy_owner_and_account_v1 instruction
29553       account_infos signer_seeds owner_index index
29554   ok (r, self)
29555 
29556 /-- [aspis_pool::processor::{impl aspis_pool::processor::PoolCpiRuntimeV1 for aspis_pool::processor::SolanaPoolCpiRuntimeV1}::invoke_signed_copy_v1]:
29557     Source: 'programs/aspis-pool/src/processor.rs', lines 205:4-213:5 -/
29558 def
29559   processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1
29560   (self : processor.SolanaPoolCpiRuntimeV1)
29561   (instruction : solana_instruction.Instruction)
29562   (account_infos : Slice solana_account_info.AccountInfo)
29563   (signer_seeds : Slice (Slice (Slice Std.U8))) (index : Std.Usize) :
29564   Result ((core.result.Result account_write.AccountCopyV1
29565     solana_program_error.ProgramError) × processor.SolanaPoolCpiRuntimeV1)
29566   := do
```
