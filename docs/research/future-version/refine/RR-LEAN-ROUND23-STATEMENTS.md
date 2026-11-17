# Round 23 verbatim interface and theorem packet

All declarations are new; namespace `AspisRR.Repaired` (nested namespaces shown
in the source). Tape is the independent private execution index, not the
final record's log. JointCall contains the old record plus that DATA index.
No factorisation assumption is introduced. The source code supplying the
joint law and the observer instrumentation must be independently fixed.

Every revised carrier, Prop, consumer and guard is reproduced below, including
all hypotheses and proofs. Line numbers are source line numbers; SHA256 covers
the exact original file bytes, without line numbers. These are MODEL interface
and deterministic consequence theorems, not source refinements or an RR bound.

## Declaration locations

| Declaration | File:line | SHA256 |
|---|---|---|
| `canonicalFinal` | `AspisRR23CanonicalCap.lean:20` | `6274519b8fa30787d2c78f478f73725432d94e210ae639ecc93481f3925e636f` |
| `finalTable_eq_applyTrace` | `AspisRR23CanonicalCap.lean:23` | `6274519b8fa30787d2c78f478f73725432d94e210ae639ecc93481f3925e636f` |
| `simulator_scan_empty` | `AspisRR23CanonicalCap.lean:34` | `6274519b8fa30787d2c78f478f73725432d94e210ae639ecc93481f3925e636f` |
| `adversary_weight_cap` | `AspisRR23CanonicalCap.lean:69` | `6274519b8fa30787d2c78f478f73725432d94e210ae639ecc93481f3925e636f` |
| `simulator_weight_gate` | `AspisRR23CanonicalCap.lean:80` | `6274519b8fa30787d2c78f478f73725432d94e210ae639ecc93481f3925e636f` |
| `JointCall` | `AspisRR23Carriers.lean:18` | `4f62fbf5c184eca46fa8cf2b93a67e57b0cfa1574b02c23a645c5ac7ff3ca889` |
| `Simulator` | `AspisRR23Carriers.lean:21` | `4f62fbf5c184eca46fa8cf2b93a67e57b0cfa1574b02c23a645c5ac7ff3ca889` |
| `records` | `AspisRR23Carriers.lean:23` | `4f62fbf5c184eca46fa8cf2b93a67e57b0cfa1574b02c23a645c5ac7ff3ca889` |
| `JointLaw` | `AspisRR23Carriers.lean:29` | `4f62fbf5c184eca46fa8cf2b93a67e57b0cfa1574b02c23a645c5ac7ff3ca889` |
| `record_probability` | `AspisRR23Carriers.lean:35` | `4f62fbf5c184eca46fa8cf2b93a67e57b0cfa1574b02c23a645c5ac7ff3ca889` |
| `record_supported` | `AspisRR23Carriers.lean:40` | `4f62fbf5c184eca46fa8cf2b93a67e57b0cfa1574b02c23a645c5ac7ff3ca889` |
| `PriorInventory` | `AspisRR23Carriers.lean:47` | `4f62fbf5c184eca46fa8cf2b93a67e57b0cfa1574b02c23a645c5ac7ff3ca889` |
| `HistoryInvariant` | `AspisRR23Carriers.lean:53` | `4f62fbf5c184eca46fa8cf2b93a67e57b0cfa1574b02c23a645c5ac7ff3ca889` |
| `CommitmentId` | `AspisRR23Carriers.lean:62` | `4f62fbf5c184eca46fa8cf2b93a67e57b0cfa1574b02c23a645c5ac7ff3ca889` |
| `CompletionEvent` | `AspisRR23Carriers.lean:67` | `4f62fbf5c184eca46fa8cf2b93a67e57b0cfa1574b02c23a645c5ac7ff3ca889` |
| `CompletionTrace` | `AspisRR23Carriers.lean:71` | `4f62fbf5c184eca46fa8cf2b93a67e57b0cfa1574b02c23a645c5ac7ff3ca889` |
| `CompletionObserver` | `AspisRR23Completion.lean:13` | `9a637478aa0b46ef5fc6660b185c26001373eb65f7d2bc17c973fa113d4e980c` |
| `OpenedObserver` | `AspisRR23Completion.lean:14` | `9a637478aa0b46ef5fc6660b185c26001373eb65f7d2bc17c973fa113d4e980c` |
| `S2` | `AspisRR23Completion.lean:15` | `9a637478aa0b46ef5fc6660b185c26001373eb65f7d2bc17c973fa113d4e980c` |
| `S2_records` | `AspisRR23Completion.lean:24` | `9a637478aa0b46ef5fc6660b185c26001373eb65f7d2bc17c973fa113d4e980c` |
| `installed` | `AspisRR23Completion.lean:34` | `9a637478aa0b46ef5fc6660b185c26001373eb65f7d2bc17c973fa113d4e980c` |
| `completeEntry` | `AspisRR23Completion.lean:41` | `9a637478aa0b46ef5fc6660b185c26001373eb65f7d2bc17c973fa113d4e980c` |
| `completionStep` | `AspisRR23Completion.lean:44` | `9a637478aa0b46ef5fc6660b185c26001373eb65f7d2bc17c973fa113d4e980c` |
| `LeafOnlyProgramming` | `AspisRR23Completion.lean:52` | `9a637478aa0b46ef5fc6660b185c26001373eb65f7d2bc17c973fa113d4e980c` |
| `OpenedSetBound` | `AspisRR23Completion.lean:64` | `9a637478aa0b46ef5fc6660b185c26001373eb65f7d2bc17c973fa113d4e980c` |
| `ImmutableCompletion` | `AspisRR23Completion.lean:72` | `9a637478aa0b46ef5fc6660b185c26001373eb65f7d2bc17c973fa113d4e980c` |
| `S2Plus` | `AspisRR23Completion.lean:88` | `9a637478aa0b46ef5fc6660b185c26001373eb65f7d2bc17c973fa113d4e980c` |
| `S2Plus_implies_S2` | `AspisRR23Completion.lean:96` | `9a637478aa0b46ef5fc6660b185c26001373eb65f7d2bc17c973fa113d4e980c` |
| `S2Plus_installs` | `AspisRR23Completion.lean:102` | `9a637478aa0b46ef5fc6660b185c26001373eb65f7d2bc17c973fa113d4e980c` |
| `S2Plus_combined_readback` | `AspisRR23Completion.lean:114` | `9a637478aa0b46ef5fc6660b185c26001373eb65f7d2bc17c973fa113d4e980c` |
| `wrong_programmed_spec_fails` | `AspisRR23CompletionGuards.lean:10` | `baa8d94b18e17c695626c6baf24de46a6f93be64b1ef454ff74f11b8d4baa34d` |
| `outside_opened_leaf_fails` | `AspisRR23CompletionGuards.lean:17` | `baa8d94b18e17c695626c6baf24de46a6f93be64b1ef454ff74f11b8d4baa34d` |
| `excess_opened_set_fails` | `AspisRR23CompletionGuards.lean:29` | `baa8d94b18e17c695626c6baf24de46a6f93be64b1ef454ff74f11b8d4baa34d` |
| `install_without_prior_save_fails` | `AspisRR23CompletionGuards.lean:40` | `baa8d94b18e17c695626c6baf24de46a6f93be64b1ef454ff74f11b8d4baa34d` |
| `abort_completion_components` | `AspisRR23CompletionGuards.lean:55` | `baa8d94b18e17c695626c6baf24de46a6f93be64b1ef454ff74f11b8d4baa34d` |
| `ChronologicalProviderFixed` | `AspisRR23Execution.lean:14` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `ConditionalTableLawFixed` | `AspisRR23Execution.lean:22` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `OperationalRealizationFixed` | `AspisRR23Execution.lean:28` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `provider_read_origin_fixed` | `AspisRR23Execution.lean:32` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `conditional_posterior_fixed` | `AspisRR23Execution.lean:44` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `operational_reply_law_fixed` | `AspisRR23Execution.lean:57` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `abortOperation` | `AspisRR23Execution.lean:72` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `abort_provider` | `AspisRR23Execution.lean:74` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `abort_operational` | `AspisRR23Execution.lean:79` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `missingReadCode` | `AspisRR23Execution.lean:83` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `missing_read_fails_provider_fixed` | `AspisRR23Execution.lean:87` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `wrongConflictSimulator` | `AspisRR23Execution.lean:94` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `wrong_conflict_fails_law_fixed` | `AspisRR23Execution.lean:97` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `extraReadOperation` | `AspisRR23Execution.lean:104` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `extra_read_fails_operational_fixed` | `AspisRR23Execution.lean:107` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `empty_tape_fails_law_fixed` | `AspisRR23Execution.lean:113` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `abort_joint_execution` | `AspisRR23Execution.lean:121` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `joint_erased_conditional_law` | `AspisRR23Execution.lean:128` | `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61` |
| `missing_cache_fails_inventory` | `AspisRR23InventoryGuards.lean:11` | `a1b738f06282a7f214671b75a174046481ef6a7c2b6de85aeb22dcf1f71f0ae2` |
| `missing_external_guess_fails_inventory` | `AspisRR23InventoryGuards.lean:18` | `a1b738f06282a7f214671b75a174046481ef6a7c2b6de85aeb22dcf1f71f0ae2` |
| `missing_cached_value_fails_inventory` | `AspisRR23InventoryGuards.lean:25` | `a1b738f06282a7f214671b75a174046481ef6a7c2b6de85aeb22dcf1f71f0ae2` |
| `outside_draw_fails_small_charge` | `AspisRR23InventoryGuards.lean:37` | `a1b738f06282a7f214671b75a174046481ef6a7c2b6de85aeb22dcf1f71f0ae2` |
| `wrong_private_run_fails_joint_law` | `AspisRR23InventoryGuards.lean:52` | `a1b738f06282a7f214671b75a174046481ef6a7c2b6de85aeb22dcf1f71f0ae2` |
| `opening_start_exact` | `AspisRR23InventoryGuards.lean:60` | `a1b738f06282a7f214671b75a174046481ef6a7c2b6de85aeb22dcf1f71f0ae2` |
| `empty_attempts_no_prefix` | `AspisRR23InventoryGuards.lean:63` | `a1b738f06282a7f214671b75a174046481ef6a7c2b6de85aeb22dcf1f71f0ae2` |
| `digest_only_prefix` | `AspisRR23InventoryGuards.lean:66` | `a1b738f06282a7f214671b75a174046481ef6a7c2b6de85aeb22dcf1f71f0ae2` |
| `retry_precommit_retained` | `AspisRR23InventoryGuards.lean:69` | `a1b738f06282a7f214671b75a174046481ef6a7c2b6de85aeb22dcf1f71f0ae2` |
| `emptyFinal` | `AspisRR23JointGuards.lean:12` | `ec18382a467301863c7f5aa182845c8cfcf4f1061f597a40e1ac02e6f0922066` |
| `empty_decoder_satisfier` | `AspisRR23JointGuards.lean:14` | `ec18382a467301863c7f5aa182845c8cfcf4f1061f597a40e1ac02e6f0922066` |
| `empty_poles_satisfier` | `AspisRR23JointGuards.lean:20` | `ec18382a467301863c7f5aa182845c8cfcf4f1061f597a40e1ac02e6f0922066` |
| `abort_joint_fixed` | `AspisRR23JointGuards.lean:28` | `ec18382a467301863c7f5aa182845c8cfcf4f1061f597a40e1ac02e6f0922066` |
| `abort_record_props` | `AspisRR23JointGuards.lean:60` | `ec18382a467301863c7f5aa182845c8cfcf4f1061f597a40e1ac02e6f0922066` |
| `log_laundering_not_admissible` | `AspisRR23ObserverGuards.lean:11` | `570571e4ac2906fcad072b2e9a65c9309b2436cc3eacda0e10ce5dcaa62948d9` |
| `empty_draws_not_admissible` | `AspisRR23ObserverGuards.lean:21` | `570571e4ac2906fcad072b2e9a65c9309b2436cc3eacda0e10ce5dcaa62948d9` |
| `erased_completion_not_admissible` | `AspisRR23ObserverGuards.lean:33` | `570571e4ac2906fcad072b2e9a65c9309b2436cc3eacda0e10ce5dcaa62948d9` |
| `empty_poles_not_admissible` | `AspisRR23ObserverGuards.lean:40` | `570571e4ac2906fcad072b2e9a65c9309b2436cc3eacda0e10ce5dcaa62948d9` |
| `erased_pole_reads_not_admissible` | `AspisRR23ObserverGuards.lean:49` | `570571e4ac2906fcad072b2e9a65c9309b2436cc3eacda0e10ce5dcaa62948d9` |
| `reply_projection_not_admissible` | `AspisRR23ObserverGuards.lean:58` | `570571e4ac2906fcad072b2e9a65c9309b2436cc3eacda0e10ce5dcaa62948d9` |
| `absent_paths_not_admissible` | `AspisRR23ObserverGuards.lean:65` | `570571e4ac2906fcad072b2e9a65c9309b2436cc3eacda0e10ce5dcaa62948d9` |
| `erased_selection_not_admissible` | `AspisRR23ObserverGuards.lean:72` | `570571e4ac2906fcad072b2e9a65c9309b2436cc3eacda0e10ce5dcaa62948d9` |
| `source_observers_admissible` | `AspisRR23ObserverGuards.lean:84` | `570571e4ac2906fcad072b2e9a65c9309b2436cc3eacda0e10ce5dcaa62948d9` |
| `source_paths_admissible` | `AspisRR23ObserverGuards.lean:94` | `570571e4ac2906fcad072b2e9a65c9309b2436cc3eacda0e10ce5dcaa62948d9` |
| `parsed_observer_admissible` | `AspisRR23ObserverGuards.lean:100` | `570571e4ac2906fcad072b2e9a65c9309b2436cc3eacda0e10ce5dcaa62948d9` |
| `emitted_poles_admissible` | `AspisRR23ObserverGuards.lean:103` | `570571e4ac2906fcad072b2e9a65c9309b2436cc3eacda0e10ce5dcaa62948d9` |
| `openingStartAddress` | `AspisRR23Observers.lean:15` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `AttemptPublic` | `AspisRR23Observers.lean:23` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `attemptPrefix` | `AspisRR23Observers.lean:27` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `FinalObservation` | `AspisRR23Observers.lean:32` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `OwnFrame` | `AspisRR23Observers.lean:36` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `frameAddress` | `AspisRR23Observers.lean:46` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `PathAnnotation` | `AspisRR23Observers.lean:56` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `SourceCall` | `AspisRR23Observers.lean:63` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `SourceObserver` | `AspisRR23Observers.lean:77` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `DrawsObserver` | `AspisRR23Observers.lean:78` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `ScopeObserver` | `AspisRR23Observers.lean:79` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `ChronologyObserver` | `AspisRR23Observers.lean:80` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `PublicationObserver` | `AspisRR23Observers.lean:81` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `PathsObserver` | `AspisRR23Observers.lean:82` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `sourceFootprint` | `AspisRR23Observers.lean:84` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `DrawsAdmissible` | `AspisRR23Observers.lean:89` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `ScopeAdmissible` | `AspisRR23Observers.lean:92` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `CompletionAdmissible` | `AspisRR23Observers.lean:95` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `ChronologyAdmissible` | `AspisRR23Observers.lean:100` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `PublicationAdmissible` | `AspisRR23Observers.lean:105` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `SourcePathsAdmissible` | `AspisRR23Observers.lean:110` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `FinalObserver` | `AspisRR23Observers.lean:114` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `DecoderAdmissible` | `AspisRR23Observers.lean:116` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `PoleObserver` | `AspisRR23Observers.lean:121` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `PoleSetAdmissible` | `AspisRR23Observers.lean:123` | `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad` |
| `source` | `AspisRR23OperandGap.lean:19` | `64493161034c7320224aa17a8db220e878727f9c3830621f93141badda9b89b5` |
| `record` | `AspisRR23OperandGap.lean:26` | `64493161034c7320224aa17a8db220e878727f9c3830621f93141badda9b89b5` |
| `drawn` | `AspisRR23OperandGap.lean:29` | `64493161034c7320224aa17a8db220e878727f9c3830621f93141badda9b89b5` |
| `fixed_scope` | `AspisRR23OperandGap.lean:32` | `64493161034c7320224aa17a8db220e878727f9c3830621f93141badda9b89b5` |
| `fixed_draws` | `AspisRR23OperandGap.lean:45` | `64493161034c7320224aa17a8db220e878727f9c3830621f93141badda9b89b5` |
| `fixed_empty_paths` | `AspisRR23OperandGap.lean:62` | `64493161034c7320224aa17a8db220e878727f9c3830621f93141badda9b89b5` |
| `input_overlap_mass_one` | `AspisRR23OperandGap.lean:74` | `64493161034c7320224aa17a8db220e878727f9c3830621f93141badda9b89b5` |
| `footprint_alias` | `AspisRR23OperandGap.lean:84` | `64493161034c7320224aa17a8db220e878727f9c3830621f93141badda9b89b5` |
| `operand_overlap_outside_collision` | `AspisRR23OperandGap.lean:94` | `64493161034c7320224aa17a8db220e878727f9c3830621f93141badda9b89b5` |
| `parsedRoots` | `AspisRR23ParsedAttachment.lean:16` | `c9255eea6385791bdfcdf8b0645b954b32aa101d4a1d9e13466866cdea96ed43` |
| `transcriptSite` | `AspisRR23ParsedAttachment.lean:17` | `c9255eea6385791bdfcdf8b0645b954b32aa101d4a1d9e13466866cdea96ed43` |
| `finalObserver` | `AspisRR23ParsedAttachment.lean:20` | `c9255eea6385791bdfcdf8b0645b954b32aa101d4a1d9e13466866cdea96ed43` |
| `selected_iff` | `AspisRR23ParsedAttachment.lean:27` | `c9255eea6385791bdfcdf8b0645b954b32aa101d4a1d9e13466866cdea96ed43` |
| `attached_site_selected` | `AspisRR23ParsedAttachment.lean:41` | `c9255eea6385791bdfcdf8b0645b954b32aa101d4a1d9e13466866cdea96ed43` |
| `final_simulator_hit_collision` | `AspisRR23ParsedSeparation.lean:20` | `2ea6c6ab88475e0693c80d8b656cfc70782eb0190515b8a93ccc4fcda47f3203` |
| `abortRecord` | `AspisRR23Satisfiers.lean:17` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `abortSimulator` | `AspisRR23Satisfiers.lean:19` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `abortCode` | `AspisRR23Satisfiers.lean:20` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `abortSource` | `AspisRR23Satisfiers.lean:23` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `abortObserver` | `AspisRR23Satisfiers.lean:25` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `emptyInventory` | `AspisRR23Satisfiers.lean:27` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `emptyKnowledge` | `AspisRR23Satisfiers.lean:28` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `emptyReachable` | `AspisRR23Satisfiers.lean:29` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `empty_domain_inhabited` | `AspisRR23Satisfiers.lean:31` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `empty_history_certified` | `AspisRR23Satisfiers.lean:34` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `abort_joint_law` | `AspisRR23Satisfiers.lean:39` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `abort_S2Plus` | `AspisRR23Satisfiers.lean:47` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `abort_scope_order_publication` | `AspisRR23Satisfiers.lean:68` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `abort_fresh_causal_paths` | `AspisRR23Satisfiers.lean:87` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `abort_record_six` | `AspisRR23Satisfiers.lean:109` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `changed_saved_label_fails` | `AspisRR23Satisfiers.lean:116` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `distinct_instances_allow_root_alias` | `AspisRR23Satisfiers.lean:128` | `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df` |
| `no_selected_decode` | `AspisRR23SelectedCap.lean:17` | `db379a15999c271df0ddd4ec9d15f586c471c07447dcf217dd966a927a057053` |
| `queryCap` | `AspisRR23SelectedCap.lean:52` | `db379a15999c271df0ddd4ec9d15f586c471c07447dcf217dd966a927a057053` |
| `adversary_query_cap` | `AspisRR23SelectedCap.lean:57` | `db379a15999c271df0ddd4ec9d15f586c471c07447dcf217dd966a927a057053` |
| `simulator_query_cap` | `AspisRR23SelectedCap.lean:68` | `db379a15999c271df0ddd4ec9d15f586c471c07447dcf217dd966a927a057053` |
| `singletonSimulator` | `AspisRR23TargetGuards.lean:12` | `4a2aef0f0ed816db8d5ad2e0d5fd1f3bf97fa8aaa928afbca9718c7570c0ab67` |
| `outside_read_fails_scope` | `AspisRR23TargetGuards.lean:14` | `4a2aef0f0ed816db8d5ad2e0d5fd1f3bf97fa8aaa928afbca9718c7570c0ab67` |
| `guessed_draw_fails_fresh` | `AspisRR23TargetGuards.lean:24` | `4a2aef0f0ed816db8d5ad2e0d5fd1f3bf97fa8aaa928afbca9718c7570c0ab67` |
| `twoRunSimulator` | `AspisRR23TargetGuards.lean:39` | `4a2aef0f0ed816db8d5ad2e0d5fd1f3bf97fa8aaa928afbca9718c7570c0ab67` |
| `history_draw_fails_causal` | `AspisRR23TargetGuards.lean:42` | `4a2aef0f0ed816db8d5ad2e0d5fd1f3bf97fa8aaa928afbca9718c7570c0ab67` |
| `excess_openings_fail` | `AspisRR23TargetGuards.lean:57` | `4a2aef0f0ed816db8d5ad2e0d5fd1f3bf97fa8aaa928afbca9718c7570c0ab67` |
| `excess_poles_fail` | `AspisRR23TargetGuards.lean:70` | `4a2aef0f0ed816db8d5ad2e0d5fd1f3bf97fa8aaa928afbca9718c7570c0ab67` |
| `first_pole_fails_order` | `AspisRR23TargetGuards.lean:80` | `4a2aef0f0ed816db8d5ad2e0d5fd1f3bf97fa8aaa928afbca9718c7570c0ab67` |
| `wrong_publication_fails` | `AspisRR23TargetGuards.lean:92` | `4a2aef0f0ed816db8d5ad2e0d5fd1f3bf97fa8aaa928afbca9718c7570c0ab67` |
| `wrong_source_root_fails` | `AspisRR23TargetGuards.lean:104` | `4a2aef0f0ed816db8d5ad2e0d5fd1f3bf97fa8aaa928afbca9718c7570c0ab67` |
| `missing_decoder_path_fails` | `AspisRR23TargetGuards.lean:124` | `4a2aef0f0ed816db8d5ad2e0d5fd1f3bf97fa8aaa928afbca9718c7570c0ab67` |
| `S6PrimeFixed` | `AspisRR23Targets.lean:14` | `badfe0d0ca111f7bb01bf2aea474a0207017e8bf70233ee662b48767414409c1` |
| `DrawHit` | `AspisRR23Targets.lean:21` | `badfe0d0ca111f7bb01bf2aea474a0207017e8bf70233ee662b48767414409c1` |
| `DrawsFresh` | `AspisRR23Targets.lean:28` | `badfe0d0ca111f7bb01bf2aea474a0207017e8bf70233ee662b48767414409c1` |
| `DrawsCausal` | `AspisRR23Targets.lean:40` | `badfe0d0ca111f7bb01bf2aea474a0207017e8bf70233ee662b48767414409c1` |
| `S2PlusFixed` | `AspisRR23Targets.lean:49` | `badfe0d0ca111f7bb01bf2aea474a0207017e8bf70233ee662b48767414409c1` |
| `PoleSetBoundFixed` | `AspisRR23Targets.lean:54` | `badfe0d0ca111f7bb01bf2aea474a0207017e8bf70233ee662b48767414409c1` |
| `PoleAfterCommitFixed` | `AspisRR23Targets.lean:58` | `badfe0d0ca111f7bb01bf2aea474a0207017e8bf70233ee662b48767414409c1` |
| `S4Fixed` | `AspisRR23Targets.lean:64` | `badfe0d0ca111f7bb01bf2aea474a0207017e8bf70233ee662b48767414409c1` |
| `SourcePathsFixed` | `AspisRR23Targets.lean:68` | `badfe0d0ca111f7bb01bf2aea474a0207017e8bf70233ee662b48767414409c1` |
| `DecoderPathsFixed` | `AspisRR23Targets.lean:78` | `badfe0d0ca111f7bb01bf2aea474a0207017e8bf70233ee662b48767414409c1` |

## AspisRR23CanonicalCap.lean

Path: `docs/research/future-version/lean/refine/AspisRR23CanonicalCap.lean:1`.
SHA256 `6274519b8fa30787d2c78f478f73725432d94e210ae639ecc93481f3925e636f`.

```lean
   1 import AspisRRKSSelectedScan
   2 import AspisRR23SelectedCap
   3 
   4 /-! Actual KS ledger gate, using the fixed path Props on the canonical KS
   5 selection. This is a deterministic statement, not a mixed probability bound.
   6 It does not infer a uniform law for programmed entries. -/
   7 set_option autoImplicit false
   8 noncomputable section
   9 namespace AspisRR.Repaired.KSCanonicalCap
  10 open FS FS2 R0C.V3 AspisV8PairedCommitment
  11 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  12 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  13 open AspisV8R19.AdaptiveFirstReadLaw
  14 open AspisR1 AspisR1.DecodedFirstReadUnionBound AspisPerStep.WeightedFirstRead
  15 open AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.ReadScope
  16 variable {Tape : Type}
  17 attribute [local instance] Classical.propDecidable
  18 
  19 /-- The final selection is the KS library scan, not an arbitrary observer. -/
  20 def canonicalFinal (h : History) (parsed : (FinalObserver Tape)) : (FinalObserver Tape) :=
  21   fun r => { parsed r with selected := selected AspisRows40.FinalStarts.decFinal h.table r.log }
  22 
  23 theorem finalTable_eq_applyTrace {I A : Type} [DecidableEq I]
  24     (t : Table I A) (log : List (I × A)) :
  25     AspisRR.LazyContext.finalTable t log = applyTrace t log := by
  26   induction log generalizing t with
  27   | nil => rfl
  28   | cons av rest ih =>
  29     exact ih (put t av.1 av.2)
  30 
  31 /-- Selected-cap separation now empties the ACTUAL KS scan on the call log.
  32 The fixed DecoderPathsFixed premise is exposed on canonicalFinal. Its source
  33 instance is still owed; replacing its old selected domain silently is invalid. -/
  34 theorem simulator_scan_empty {O : Type} (iv : State) (Q : Nat)
  35     (S : (Simulator Tape)) (drawn : (DrawsObserver Tape)) (path : (PathsObserver Tape))
  36     (source : SourcePathsFixed S drawn path)
  37     (x : Public) (h : History) (ow : (JointCall Tape) × ℚ)
  38     (supported : ow ∈ S x h) (positive : 0 < ow.2)
  39     (H : Bytes → State) (r : View Bytes State O)
  40     (consistent : ∀ q ∈ r.1, q.2 = H q.1)
  41     (budget : firstReads emptyTable r.1 ≤ Q)
  42     (outside : ¬ BinCombinedMerkleCollision.Coll iv Q r)
  43     (complete : (h.log ++ ow.1.log).Sublist r.1)
  44     (parsed : (FinalObserver Tape))
  45     (decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1) (canonicalFinal h parsed))
  46     (fresh : ∀ root ∈ (parsed ow.1).roots, root ∉ (drawn x h ow.1).roots) :
  47     scan AspisRows40.FinalStarts.decFinal 0 h.table ow.1.log = [] := by
  48   have impossible : ∀ s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table ow.1.log, False := by
  49     intro s member
  50     obtain ⟨pre,eq,idx,tab,freshAddress,decoded⟩ := scan_spec _ _ _ _ s member
  51     have idx' : s.index = pre.length := by simpa using idx
  52     have position : ow.1.log[s.index]? = some (s.address,s.answer) := by
  53       rw [eq,idx']
  54       simp
  55     have chosen : s.index ∈ (canonicalFinal h parsed ow.1).selected := by
  56       exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,member,rfl⟩)
  57     have absent := SelectedCap.no_selected_decode iv Q S drawn path source x h ow
  58       supported positive H r consistent budget outside complete (canonicalFinal h parsed)
  59       decoder fresh s.index (s.address,s.answer) chosen position
  60     have before : AspisRR.LazyContext.finalTable h.table (ow.1.log.take s.index) = s.before := by
  61       rw [eq,idx', List.take_left,finalTable_eq_applyTrace,← tab]
  62     rw [before] at absent
  63     exact decoded absent
  64   cases hs : scan AspisRows40.FinalStarts.decFinal 0 h.table ow.1.log with
  65   | nil => rfl
  66   | cons s rest => exact False.elim (impossible s (by rw [hs]; exact List.mem_cons_self))
  67 
  68 /-- The adversary's actual KS weight has its ordinary capMax charge. -/
  69 theorem adversary_weight_cap (t : Table Bytes State) (log : List (Bytes × State)) :
  70     decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 t log ≤
  71       (log.length : ℚ) * AspisPerStep.RowStarts.capMax := by
  72   apply (decoderFirstWeight_le_count_mul _ AspisCharge40.charge40 _
  73     AspisRowStarts40.charge40_le_capMax t log).trans
  74   apply mul_le_mul_of_nonneg_right _ AspisPerStep.RowStarts.capMax_nonneg
  75   exact_mod_cast (AspisR1.DecoderQueryAccounting.starts_le_queries
  76     AspisRows40.FinalStarts.decFinal t log)
  77 
  78 /-- Full KS weight of the S call, at the chronological table, is zero outside
  79 Coll and has its ordinary cap inside Coll. No parallel RR cap ledger remains. -/
  80 theorem simulator_weight_gate {O : Type} (iv : State) (Q : Nat)
  81     (S : (Simulator Tape)) (drawn : (DrawsObserver Tape)) (path : (PathsObserver Tape))
  82     (source : SourcePathsFixed S drawn path)
  83     (x : Public) (h : History) (ow : (JointCall Tape) × ℚ)
  84     (supported : ow ∈ S x h) (positive : 0 < ow.2)
  85     (H : Bytes → State) (r : View Bytes State O)
  86     (consistent : ∀ q ∈ r.1, q.2 = H q.1)
  87     (budget : firstReads emptyTable r.1 ≤ Q)
  88     (complete : (h.log ++ ow.1.log).Sublist r.1)
  89     (parsed : (FinalObserver Tape))
  90     (decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1) (canonicalFinal h parsed))
  91     (fresh : ∀ root ∈ (parsed ow.1).roots, root ∉ (drawn x h ow.1).roots) :
  92     decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 h.table ow.1.log ≤
  93       if BinCombinedMerkleCollision.Coll iv Q r then
  94         (ow.1.log.length : ℚ) * AspisPerStep.RowStarts.capMax else 0 := by
  95   by_cases collision : BinCombinedMerkleCollision.Coll iv Q r
  96   · rw [if_pos collision]
  97     exact adversary_weight_cap _ _
  98   · rw [if_neg collision, ← ledger_eq _ _ 0 h.table ow.1.log,
  99       simulator_scan_empty iv Q S drawn path source x h ow supported positive
 100         H r consistent budget collision complete parsed decoder fresh]
 101     exact le_refl _
 102 
 103 #check @simulator_scan_empty
 104 #print axioms simulator_scan_empty
 105 #check @adversary_weight_cap
 106 #print axioms adversary_weight_cap
 107 #check @simulator_weight_gate
 108 #print axioms simulator_weight_gate
 109 #print axioms finalTable_eq_applyTrace
 110 end AspisRR.Repaired.KSCanonicalCap
 111 end
```

## AspisRR23Carriers.lean

Path: `docs/research/future-version/lean/refine/AspisRR23Carriers.lean:1`.
SHA256 `4f62fbf5c184eca46fa8cf2b93a67e57b0cfa1574b02c23a645c5ac7ff3ca889`.

```lean
   1 import AspisRRObligationRemainingFixed
   2 import AspisRRProviderConsequences
   3 
   4 /-! Round 23 replacement carriers. Tape is the independently instrumented
   5 private execution (including consumed entropy and internal events), fixed by
   6 source instrumentation, not chosen as a representative of a record fibre.
   7 JointCall contains DATA only. The same code must supply JointLaw and the
   8 chronological/operational joins. No factorisation through the erased log. -/
   9 set_option autoImplicit false
  10 noncomputable section
  11 namespace AspisRR.Repaired
  12 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  13 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  14 open AspisV8R19.OracleResampling AspisV8PairedCommitment
  15 open AspisRR.ReadScope
  16 variable {Tape : Type}
  17 
  18 structure JointCall (Tape : Type) extends AspisRR.CallRecord where
  19   privateRun : Tape
  20 
  21 abbrev Simulator (Tape : Type) := Public → History → Law (JointCall Tape)
  22 
  23 def records (S : Simulator Tape) : AspisRR.Simulator :=
  24   fun x h => (S x h).map (fun ow => (ow.1.toCallRecord, ow.2))
  25 
  26 /-- Joint run/record law, with a positive finite tape and all bounded tests.
  27 The independent source code returns BOTH the private execution and record.
  28 This is a named conformance obligation, not a source implementation. -/
  29 def JointLaw (S : Simulator Tape) (n : Nat)
  30     (code : Fin n → Public → History → Program Bytes State (JointCall Tape)) : Prop :=
  31   0 < n ∧ (∀ x h, IsLaw (S x h)) ∧ ∀ x h (f : JointCall Tape → ℚ),
  32     ((S x h).map (fun ow => ow.2 * f ow.1)).sum =
  33       mean (fun t : Fin n => lazyMean (code t x h) h.table (fun r => f r.2))
  34 
  35 theorem record_probability (S : Simulator Tape) (x : Public) (h : History)
  36     (E : AspisRR.CallRecord → Prop) :
  37     probability (records S x h) E = probability (S x h) (fun r => E r.toCallRecord) := by
  38   simp [records, probability, List.map_map, Function.comp_def]
  39 
  40 theorem record_supported (S : Simulator Tape) (x : Public) (h : History)
  41     (ow : JointCall Tape × ℚ) (supported : ow ∈ S x h) :
  42     (ow.1.toCallRecord,ow.2) ∈ records S x h :=
  43   List.mem_map.mpr ⟨ow,supported,rfl⟩
  44 
  45 /-- Finite pre-call inventory DATA. knowledge includes external guesses fixed
  46 before invocation; it is not reconstructed from just History.log. -/
  47 structure PriorInventory where
  48   tableSupport : Finset Bytes
  49   knowledge : Finset Bytes
  50 
  51 /-- Exact finite support and conservative knowledge inventory, on the SAME
  52 reachable domain passed to S1. outside-domain mass is charged separately. -/
  53 def HistoryInvariant (inventory : History → PriorInventory)
  54     (externalKnowledge : History → Finset Bytes) (h : History) : Prop :=
  55   (∀ a ∈ externalKnowledge h, a ∈ (inventory h).knowledge) ∧
  56   (∀ a, h.table a ≠ none ↔ a ∈ (inventory h).tableSupport) ∧
  57   (∀ a ∈ (inventory h).tableSupport, a ∈ (inventory h).knowledge ∧
  58     ∀ v, h.table a = some v → bytes v ∈ (inventory h).knowledge) ∧
  59   (∀ av ∈ h.log, av.1 ∈ (inventory h).knowledge ∧ bytes av.2 ∈ (inventory h).knowledge)
  60 
  61 /-- Source-fixed commitment identity; roots may collide across these ids. -/
  62 structure CommitmentId where
  63   attempt : Nat
  64   tree : Fin 3
  65   deriving DecidableEq
  66 
  67 inductive CompletionEvent where
  68   | save (instanceId : CommitmentId) (root : State) (position : Nat) (label : State)
  69   | install (instanceId : CommitmentId) (root : State) (position : Nat) (address : Bytes) (label : State)
  70   | read (address : Bytes) (label : State)
  71 abbrev CompletionTrace := List CompletionEvent
  72 
  73 #print axioms record_probability
  74 #print axioms record_supported
  75 end AspisRR.Repaired
  76 end
```

## AspisRR23Completion.lean

Path: `docs/research/future-version/lean/refine/AspisRR23Completion.lean:1`.
SHA256 `9a637478aa0b46ef5fc6660b185c26001373eb65f7d2bc17c973fa113d4e980c`.

```lean
   1 import AspisRR23Carriers
   2 
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Repaired
   6 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   7 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   8 open AspisV8R19.OracleResampling AspisV8PairedCommitment
   9 open AspisRR.ReadScope
  10 variable {Tape : Type}
  11 open AspisR1 BinMerkle32Leaf
  12 
  13 abbrev CompletionObserver (Tape : Type) := Public → History → JointCall Tape → CompletionTrace
  14 abbrev OpenedObserver (Tape : Type) := Public → History → JointCall Tape → Finset Bytes
  15 def S2 (S : Simulator Tape) (spec : Public → History → Law (List (Bytes × State))) : Prop :=
  16   ∀ x h,
  17     (S x h).map (fun ow => (ow.1.programmed,ow.2)) = spec x h ∧
  18     ∀ ow ∈ S x h, 0 < ow.2 →
  19       (∀ a v, h.table a = some v → ow.1.table a = some v) ∧
  20       (∀ av ∈ ow.1.programmed, av ∈ ow.1.log ∧
  21         (h.table av.1 = none ∨ ow.1.conflict = true))
  22 
  23 
  24 theorem S2_records (S : Simulator Tape)
  25     (spec : Public → History → Law (List (Bytes × State))) (hs : S2 S spec) :
  26     AspisRR.S2 (records S) spec := by
  27   intro x h
  28   refine ⟨?_, ?_⟩
  29   · simpa [records, List.map_map, Function.comp_def] using (hs x h).1
  30   · intro ow member positive
  31     obtain ⟨jw,hm,eq⟩ := List.mem_map.mp member
  32     subst ow
  33     exact (hs x h).2 jw hm positive
  34 def installed (tr : CompletionTrace) : List (Bytes × State) :=
  35   tr.filterMap fun e => match e with
  36     | .install _ _ _ a v => some (a,v)
  37     | _ => none
  38 
  39 /-- Complete only a missing entry. A conflicting attempted installation
  40 retains the cached answer and is reported by CallRecord.conflict. -/
  41 def completeEntry (tab : (Bytes → Option State)) (a : Bytes) (v : State) : (Bytes → Option State) :=
  42   fun b => if b = a then (tab a).or (some v) else tab b
  43 
  44 def completionStep (tab : (Bytes → Option State)) : CompletionEvent → (Bytes → Option State)
  45   | .save _ _ _ _ => tab
  46   | .install _ _ _ a v => completeEntry tab a v
  47   | .read a v => completeEntry tab a v
  48 
  49 /-- (a) Only this call's opened salted-leaf addresses can be programmed;
  50 parents, roots and transcript derivations remain ordinary reads. Retains the
  51 original exact list/joint-law spec; an arbitrary spec is not a uniform law. -/
  52 def LeafOnlyProgramming (S : (Simulator Tape))
  53     (spec : Public → History → Law (List (Bytes × State)))
  54     (opened : (OpenedObserver Tape)) (trace : (CompletionObserver Tape)) : Prop :=
  55   S2 S spec ∧ ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
  56     installed (trace x h ow.1) = ow.1.programmed ∧
  57     ∀ av ∈ ow.1.programmed,
  58       av.1 ∈ opened x h ow.1 ∧
  59       ∃ (tag : BinMerkle32Path.Byte) (payload salt : Bytes),
  60         salt.length = 32 ∧ av.1 = leafInput tag payload salt
  61 
  62 /-- (b) Per-call opened-address bound. Root-specific index pullback, notably
  63 u/4 for the folded tree, must also be tracked before applying coverage. -/
  64 def OpenedSetBound (S : (Simulator Tape)) (opened : (OpenedObserver Tape))
  65     (q leavesPerQuery : Nat) : Prop :=
  66   ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
  67     (opened x h ow.1).card ≤ q * leavesPerQuery
  68 
  69 /-- (c) Labels fixed at commitment, installed once at opening, never
  70  overwritten. Incoming table entries are preserved by the S2 conjunct above.
  71 Conflicting calls are charged, rather than asserted to install over a cache. -/
  72 def ImmutableCompletion (S : (Simulator Tape)) (trace : (CompletionObserver Tape)) : Prop :=
  73   ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
  74     (∀ pre post id root pos a v,
  75       trace x h ow.1 = pre ++ .install id root pos a v :: post →
  76       .save id root pos v ∈ pre) ∧
  77     (∀ id root pos v w, .save id root pos v ∈ trace x h ow.1 →
  78       .save id root pos w ∈ trace x h ow.1 → v = w) ∧
  79     ((installed (trace x h ow.1)).map Prod.fst).Nodup ∧
  80     (∀ av ∈ ow.1.programmed, ow.1.conflict = false →
  81       ow.1.table av.1 = some av.2) ∧
  82     ow.1.table = (trace x h ow.1).foldl completionStep h.table
  83 
  84 /-- S2+ (exactly three conjuncts): leaf-only programming; |O_j| ≤ q times
  85 leaves per query; immutable completion and saved-label chronology.
  86 This remains OPEN on the privacy/source side. It contains no KS or acceptance
  87 bound and no coupling to the ordinary ROM. -/
  88 def S2Plus (S : (Simulator Tape))
  89     (spec : Public → History → Law (List (Bytes × State)))
  90     (opened : (OpenedObserver Tape)) (trace : (CompletionObserver Tape))
  91     (q leavesPerQuery : Nat) : Prop :=
  92   LeafOnlyProgramming S spec opened trace ∧
  93   OpenedSetBound S opened q leavesPerQuery ∧
  94   ImmutableCompletion S trace
  95 
  96 theorem S2Plus_implies_S2 (S : (Simulator Tape))
  97     (spec : Public → History → Law (List (Bytes × State)))
  98     (opened : (OpenedObserver Tape)) (trace : (CompletionObserver Tape)) (q l : Nat)
  99     (hs : S2Plus S spec opened trace q l) : S2 S spec := hs.1.1
 100 
 101 /-- Unlike old S2, S2+ really requires the nonconflicting installed value. -/
 102 theorem S2Plus_installs (S : (Simulator Tape))
 103     (spec : Public → History → Law (List (Bytes × State)))
 104     (opened : (OpenedObserver Tape)) (trace : (CompletionObserver Tape)) (q l : Nat)
 105     (hs : S2Plus S spec opened trace q l)
 106     (x : Public) (h : History) (ow : JointCall Tape × ℚ)
 107     (hm : ow ∈ S x h) (hp : 0 < ow.2) (av : Bytes × State)
 108     (ha : av ∈ ow.1.programmed) (hc : ow.1.conflict = false) :
 109     ow.1.table av.1 = some av.2 :=
 110   (hs.2.2 x h ow hm hp).2.2.2.1 av ha hc
 111 
 112 /-- The existing read-back split now takes S2+, rather than the inadequate
 113 S2 interface. This still concerns the complete log, not a commitment cut. -/
 114 theorem S2Plus_combined_readback (S : (Simulator Tape))
 115     (spec : Public → History → Law (List (Bytes × State)))
 116     (opened : (OpenedObserver Tape)) (trace : (CompletionObserver Tape)) (q l : Nat)
 117     (hs2 : S2Plus S spec opened trace q l)
 118     (x : Public) (h : History) (ow : JointCall Tape × ℚ)
 119     (hm : ow ∈ S x h) (hp : 0 < ow.2)
 120     (tag : BinMerkle32Path.Byte) (width : Nat) (packed salt : Bytes) (label : State)
 121     (hw : packed.length = width) (hs : salt.length = 32)
 122     (programmed : (leafInput tag packed salt,label) ∈ ow.1.programmed)
 123     (suffix : List (Bytes × State)) :
 124     BinMerkleLeafRecovery.lookupLeaf
 125       (BinMerkleRecordedLog.leaves tag width (h.log ++ ow.1.log ++ suffix)) label =
 126         some (packed,salt) ∨
 127       ProgrammedReadback.LabelCollision (h.log ++ ow.1.log ++ suffix) :=
 128   ProgrammedReadback.S2_combined_readback (records S) spec
 129     (S2_records S spec hs2.1.1) x h (ow.1.toCallRecord,ow.2)
 130     (record_supported S x h ow hm) hp
 131     tag width packed salt label hw hs programmed suffix
 132 
 133 #print axioms S2_records
 134 #print axioms S2Plus_implies_S2
 135 #print axioms S2Plus_installs
 136 #print axioms S2Plus_combined_readback
 137 end AspisRR.Repaired
 138 end
```

## AspisRR23CompletionGuards.lean

Path: `docs/research/future-version/lean/refine/AspisRR23CompletionGuards.lean:1`.
SHA256 `baa8d94b18e17c695626c6baf24de46a6f93be64b1ef454ff74f11b8d4baa34d`.

```lean
   1 import AspisRR23JointGuards
   2 
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Repaired
   6 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   7 open AspisRR.ReadScope
   8 variable {Tape : Type}
   9 
  10 theorem wrong_programmed_spec_fails (S : Simulator Tape)
  11     (spec : Public → History → Law (List (Bytes × State))) (x : Public) (h : History)
  12     (different : (S x h).map (fun ow => (ow.1.programmed,ow.2)) ≠ spec x h) :
  13     ¬ S2 S spec := by
  14   intro good
  15   exact different (good x h).1
  16 
  17 theorem outside_opened_leaf_fails (source : SourceObserver Tape)
  18     (trace : CompletionObserver Tape) (opened : OpenedObserver Tape)
  19     (attached : CompletionAdmissible source trace opened)
  20     (spec : Public → History → Law (List (Bytes × State)))
  21     (x : Public) (h : History) (r : JointCall Tape) (av : Bytes × State)
  22     (programmed : av ∈ r.programmed) (outside : av.1 ∉ (source x h r).opened) :
  23     ¬ LeafOnlyProgramming (singletonSimulator r) spec opened trace := by
  24   intro good
  25   have allowed := ((good.2 x h (r,1) (List.mem_singleton_self _) (by norm_num)).2 av programmed).1
  26   rw [attached.2] at allowed
  27   exact outside allowed
  28 
  29 theorem excess_opened_set_fails (source : SourceObserver Tape)
  30     (trace : CompletionObserver Tape) (opened : OpenedObserver Tape)
  31     (attached : CompletionAdmissible source trace opened)
  32     (x : Public) (h : History) (r : JointCall Tape) (q l : Nat)
  33     (excess : q*l < (source x h r).opened.card) :
  34     ¬ OpenedSetBound (singletonSimulator r) opened q l := by
  35   intro good
  36   have bound := good x h (r,1) (List.mem_singleton_self _) (by norm_num)
  37   rw [attached.2] at bound
  38   exact (not_le_of_gt excess) bound
  39 
  40 theorem install_without_prior_save_fails (source : SourceObserver Tape)
  41     (trace : CompletionObserver Tape) (opened : OpenedObserver Tape)
  42     (attached : CompletionAdmissible source trace opened)
  43     (x : Public) (h : History) (r : JointCall Tape) (pre post : CompletionTrace)
  44     (id : CommitmentId) (root value : State) (pos : Nat) (address : Bytes)
  45     (event : (source x h r).completion = pre ++ .install id root pos address value :: post)
  46     (missing : .save id root pos value ∉ pre) :
  47     ¬ ImmutableCompletion (singletonSimulator r) trace := by
  48   intro good
  49   have reached : trace x h r = pre ++ .install id root pos address value :: post := by
  50     rw [attached.1]
  51     exact event
  52   exact missing ((good x h (r,1) (List.mem_singleton_self _) (by norm_num)).1
  53     pre post id root pos address value reached)
  54 
  55 theorem abort_completion_components (tape : Tape) :
  56     S2 (abortSimulator tape) (fun _ _ => [([],1)]) ∧
  57     LeafOnlyProgramming (abortSimulator tape) (fun _ _ => [([],1)])
  58       (fun _ _ _ => ∅) (fun _ _ _ => []) ∧
  59     OpenedSetBound (abortSimulator tape) (fun _ _ _ => ∅) 22 3 ∧
  60     ImmutableCompletion (abortSimulator tape) (fun _ _ _ => []) :=
  61   ⟨(abort_S2Plus tape).1.1,(abort_S2Plus tape).1,
  62     (abort_S2Plus tape).2.1,(abort_S2Plus tape).2.2⟩
  63 
  64 #print axioms wrong_programmed_spec_fails
  65 #print axioms outside_opened_leaf_fails
  66 #print axioms excess_opened_set_fails
  67 #print axioms install_without_prior_save_fails
  68 #print axioms abort_completion_components
  69 end AspisRR.Repaired
  70 end
```

## AspisRR23Execution.lean

Path: `docs/research/future-version/lean/refine/AspisRR23Execution.lean:1`.
SHA256 `3523615e5a4bab3fecd400d7d45a8ef8995c2219b82cdf87bac2824ac92b1a61`.

```lean
   1 import AspisRR23Satisfiers
   2 
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Repaired
   6 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   7 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   8 open AspisV8R19.OracleResampling AspisV8PairedCommitment
   9 open AspisRR.ReadScope
  10 variable {Tape : Type}
  11 
  12 /-- Same independent instrumented code as JointLaw; all ordinary reads,
  13 including failed/cached work, occur in this exact chronological record. -/
  14 def ChronologicalProviderFixed (n c : Nat)
  15     (code : Fin n → Public → History → Program Bytes State (JointCall Tape)) : Prop :=
  16   0 < n ∧ ∀ t x h H,
  17     let r := eval (complete h.table H) (code t x h)
  18     r.2.log = r.1 ∧
  19     r.2.table = AspisRR.LazyContext.finalTable h.table r.1 ∧ r.1.length ≤ c
  20 
  21 /-- JointLaw tests private execution as well as every record coordinate. -/
  22 def ConditionalTableLawFixed (S : Simulator Tape) (n : Nat)
  23     (code : Fin n → Public → History → Program Bytes State (JointCall Tape)) : Prop :=
  24   JointLaw S n code
  25 
  26 /-- Publication erases private execution only AFTER interpreting the same code;
  27 this preserves the complete chronological read trace. -/
  28 def OperationalRealizationFixed (n : Nat)
  29     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
  30     (sim : Fin n → Public → History → Program Bytes State Reply) : Prop :=
  31   0 < n ∧ ∀ t x h, sim t x h = bind (code t x h) (fun r => .done r.reply)
  32 theorem provider_read_origin_fixed (n c : Nat)
  33     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
  34     (provider : ChronologicalProviderFixed n c code)
  35     (t : Fin n) (x : Public) (h : History) (H : Bytes → State)
  36     (av : Bytes × State)
  37     (entry : av ∈ (eval (complete h.table H) (code t x h)).2.log) :
  38     av ∈ (eval (complete h.table H) (code t x h)).1 ∧
  39       av.2 = complete h.table H av.1 := by
  40   have logged := (provider.2 t x h H).1
  41   rw [logged] at entry
  42   exact ⟨entry, FS.eval_consistent _ _ av entry⟩
  43 
  44 theorem conditional_posterior_fixed (S : (Simulator Tape)) (n : Nat)
  45     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
  46     (law : ConditionalTableLawFixed S n code) (x : Public) (h : History)
  47     (gate : (JointCall Tape) → Bool) (score : (JointCall Tape) → ℚ) :
  48     ((S x h).map (fun ow => ow.2 * (if gate ow.1 then score ow.1 else 0))).sum /
  49       ((S x h).map (fun ow => ow.2 * (if gate ow.1 then (1 : ℚ) else 0))).sum =
  50     (mean (fun t : Fin n => lazyMean (code t x h) h.table
  51       (fun r => if gate r.2 then score r.2 else 0))) /
  52     (mean (fun t : Fin n => lazyMean (code t x h) h.table
  53       (fun r => if gate r.2 then (1 : ℚ) else 0))) := by
  54   rw [law.2.2 x h (fun r => if gate r then score r else 0),
  55     law.2.2 x h (fun r => if gate r then (1 : ℚ) else 0)]
  56 
  57 theorem operational_reply_law_fixed (S : (Simulator Tape)) (n : Nat)
  58     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
  59     (sim : Fin n → Public → History → Program Bytes State Reply)
  60     (law : ConditionalTableLawFixed S n code)
  61     (realization : OperationalRealizationFixed n code sim)
  62     (x : Public) (h : History) (f : Reply → ℚ) :
  63     ((S x h).map (fun ow => ow.2 * f ow.1.reply)).sum =
  64       mean (fun t : Fin n => lazyMean (sim t x h) h.table (fun r => f r.2)) := by
  65   rw [law.2.2 x h (fun r => f r.reply)]
  66   apply mean_congr
  67   intro t
  68   rw [realization.2 t x h, AspisRR.LazyContext.bind_law]
  69   rfl
  70 
  71 
  72 def abortOperation (_ : Fin 1) (_ : Public) (_ : History) : Program Bytes State Reply := .done none
  73 
  74 theorem abort_provider (tape : Tape) : ChronologicalProviderFixed 1 0 (abortCode tape) := by
  75   refine ⟨by omega,?_⟩
  76   intro t x h H
  77   simp [abortCode, abortRecord, AspisRR.Fixed.abortRecord, eval, AspisRR.LazyContext.finalTable]
  78 
  79 theorem abort_operational (tape : Tape) :
  80     OperationalRealizationFixed 1 (abortCode tape) abortOperation :=
  81   ⟨by omega, fun _ _ _ => rfl⟩
  82 
  83 def missingReadCode (tape : Tape) (a : Bytes) :
  84     Fin 1 → Public → History → Program Bytes State (JointCall Tape) :=
  85   fun _ _ h => .ask a (fun _ => .done (abortRecord tape h))
  86 
  87 theorem missing_read_fails_provider_fixed (tape : Tape) (a : Bytes)
  88     (x : Public) (h : History) (H : Bytes → State) :
  89     ¬ ChronologicalProviderFixed 1 1 (missingReadCode tape a) := by
  90   intro provider
  91   have logged := (provider.2 0 x h H).1
  92   simp [missingReadCode, eval, abortRecord, AspisRR.Fixed.abortRecord] at logged
  93 
  94 def wrongConflictSimulator (tape : Tape) : Simulator Tape := fun _ h =>
  95   [({ abortRecord tape h with conflict := true },1)]
  96 
  97 theorem wrong_conflict_fails_law_fixed (tape : Tape) (x : Public) (h : History) :
  98     ¬ ConditionalTableLawFixed (wrongConflictSimulator tape) 1 (abortCode tape) := by
  99   intro law
 100   have conflict := law.2.2 x h (fun r => if r.conflict then 1 else 0)
 101   norm_num [wrongConflictSimulator, abortCode, abortRecord,
 102     AspisRR.Fixed.abortRecord, lazyMean, mean] at conflict
 103 
 104 def extraReadOperation (a : Bytes) : Fin 1 → Public → History → Program Bytes State Reply :=
 105   fun _ _ _ => .ask a (fun _ => .done none)
 106 
 107 theorem extra_read_fails_operational_fixed (tape : Tape) (a : Bytes) (x : Public) (h : History) :
 108     ¬ OperationalRealizationFixed 1 (abortCode tape) (extraReadOperation a) := by
 109   intro realization
 110   have mismatch := realization.2 0 x h
 111   cases mismatch
 112 
 113 theorem empty_tape_fails_law_fixed (S : Simulator Tape)
 114     (code : Fin 0 → Public → History → Program Bytes State (JointCall Tape)) :
 115     ¬ ConditionalTableLawFixed S 0 code := by
 116   intro law
 117   exact (Nat.lt_irrefl 0) law.1
 118 
 119 /-- Whole joint-record posterior retains all run coordinates; public
 120 projection occurs only in operational_reply_law_fixed, never in observers. -/
 121 theorem abort_joint_execution (tape : Tape) :
 122     ChronologicalProviderFixed 1 0 (abortCode tape) ∧
 123     ConditionalTableLawFixed (abortSimulator tape) 1 (abortCode tape) ∧
 124     OperationalRealizationFixed 1 (abortCode tape) abortOperation :=
 125   ⟨abort_provider tape,abort_joint_law tape,abort_operational tape⟩
 126 /-- The old record-law consumers receive the exact pushforward of the joint
 127 law, interpreted by the record projection of the SAME code. -/
 128 theorem joint_erased_conditional_law (S : Simulator Tape) (n : Nat)
 129     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
 130     (law : ConditionalTableLawFixed S n code) :
 131     AspisRR.Obligations.ConditionalTableLaw (records S) n
 132       (fun t x h => bind (code t x h) (fun r => .done r.toCallRecord)) := by
 133   intro x h f
 134   have eq := law.2.2 x h (fun r => f r.toCallRecord)
 135   simp only [records, List.map_map, Function.comp_def] at ⊢
 136   rw [eq]
 137   apply mean_congr
 138   intro t
 139   rw [AspisRR.LazyContext.bind_law]
 140   rfl
 141 
 142 #print axioms joint_erased_conditional_law
 143 #print axioms provider_read_origin_fixed
 144 #print axioms conditional_posterior_fixed
 145 #print axioms operational_reply_law_fixed
 146 #print axioms abort_provider
 147 #print axioms abort_operational
 148 #print axioms missing_read_fails_provider_fixed
 149 #print axioms wrong_conflict_fails_law_fixed
 150 #print axioms extra_read_fails_operational_fixed
 151 #print axioms empty_tape_fails_law_fixed
 152 #print axioms abort_joint_execution
 153 end AspisRR.Repaired
 154 end
```

## AspisRR23InventoryGuards.lean

Path: `docs/research/future-version/lean/refine/AspisRR23InventoryGuards.lean:1`.
SHA256 `a1b738f06282a7f214671b75a174046481ef6a7c2b6de85aeb22dcf1f71f0ae2`.

```lean
   1 import AspisRR23Satisfiers
   2 
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Repaired
   6 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   7 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
   8 variable {Tape : Type}
   9 attribute [local instance] Classical.propDecidable
  10 
  11 theorem missing_cache_fails_inventory (inventory : History → PriorInventory)
  12     (externalKnowledge : History → Finset Bytes) (h : History) (a : Bytes)
  13     (cached : h.table a ≠ none) (missing : a ∉ (inventory h).tableSupport) :
  14     ¬ HistoryInvariant inventory externalKnowledge h := by
  15   intro good
  16   exact missing ((good.2.1 a).mp cached)
  17 
  18 theorem missing_external_guess_fails_inventory (inventory : History → PriorInventory)
  19     (externalKnowledge : History → Finset Bytes) (h : History) (a : Bytes)
  20     (known : a ∈ externalKnowledge h) (missing : a ∉ (inventory h).knowledge) :
  21     ¬ HistoryInvariant inventory externalKnowledge h := by
  22   intro good
  23   exact missing (good.1 a known)
  24 
  25 theorem missing_cached_value_fails_inventory (inventory : History → PriorInventory)
  26     (externalKnowledge : History → Finset Bytes) (h : History) (a : Bytes) (v : State)
  27     (cached : h.table a = some v) (missing : bytes v ∉ (inventory h).knowledge) :
  28     ¬ HistoryInvariant inventory externalKnowledge h := by
  29   intro good
  30   have support := (good.2.1 a).mp (by rw [cached]; exact Option.some_ne_none v)
  31   exact missing ((good.2.2.1 a support).2 v cached)
  32 
  33 #print axioms missing_cached_value_fails_inventory
  34 
  35 /-- The explicit outside-domain charge cannot be dropped or set tiny when a
  36 unit-mass prior-knowledge hit is present outside the certified domain. -/
  37 theorem outside_draw_fails_small_charge (r : JointCall Tape) (x : Public) (h : History)
  38     (drawn : DrawsObserver Tape) (reachable : History → Prop)
  39     (inventory : History → PriorInventory) (externalKnowledge : History → Finset Bytes)
  40     (charge outsideCharge : History → ℚ) (outside : ¬ reachable h)
  41     (hit : DrawHit (drawn x h r) (inventory h).knowledge) (small : outsideCharge h < 1) :
  42     ¬ DrawsFresh (singletonSimulator r) drawn reachable inventory externalKnowledge charge outsideCharge := by
  43   intro good
  44   have bound := (good.2 x h).2.2
  45   rw [if_neg (fun both => outside both.1)] at bound
  46   have one : (1 : ℚ) ≤ outsideCharge h := by
  47     simpa [singletonSimulator, probability, hit] using bound
  48   exact (not_le_of_gt small) one
  49 
  50 /-- Equal erased records do not justify replacing a private execution index.
  51 An independently different run in the joint law is detected by a joint test. -/
  52 theorem wrong_private_run_fails_joint_law (tape other : Tape) (different : tape ≠ other)
  53     (x : Public) (h : History) :
  54     ¬ JointLaw (abortSimulator tape) 1 (abortCode other) := by
  55   intro good
  56   have eq := good.2.2 x h (fun r => if r.privateRun = tape then (1 : ℚ) else 0)
  57   have ne : other ≠ tape := Ne.symm different
  58   simp [abortSimulator, abortCode, abortRecord, mean, lazyMean, ne] at eq
  59 
  60 theorem opening_start_exact (x : Public) (variant : Fin 256) (state : State) :
  61     frameAddress x (.openingStart variant state) = openingStartAddress variant state := rfl
  62 
  63 theorem empty_attempts_no_prefix (x : Public) :
  64     ([] : List AttemptPublic).flatMap (attemptPrefix x) = [] := rfl
  65 
  66 theorem digest_only_prefix (x : Public) (attempt : Nat) :
  67     attemptPrefix x ⟨attempt,none⟩ = [AspisRR.Fixed.statementDigestAddress x] := rfl
  68 
  69 theorem retry_precommit_retained (x : Public) (before after : List AttemptPublic)
  70     (attempt : Nat) (variant : Fin 256) (digest nonce : State) :
  71     AspisRR.Fixed.precommitAddress x variant digest nonce ∈
  72       (before ++ ⟨attempt,some (variant,digest,nonce)⟩ :: after).flatMap (attemptPrefix x) := by
  73   simp [List.flatMap_append, attemptPrefix]
  74 
  75 #print axioms missing_cache_fails_inventory
  76 #print axioms missing_external_guess_fails_inventory
  77 #print axioms outside_draw_fails_small_charge
  78 #print axioms wrong_private_run_fails_joint_law
  79 #print axioms opening_start_exact
  80 #print axioms empty_attempts_no_prefix
  81 #print axioms digest_only_prefix
  82 #print axioms retry_precommit_retained
  83 end AspisRR.Repaired
  84 end
```

## AspisRR23JointGuards.lean

Path: `docs/research/future-version/lean/refine/AspisRR23JointGuards.lean:1`.
SHA256 `ec18382a467301863c7f5aa182845c8cfcf4f1061f597a40e1ac02e6f0922066`.

```lean
   1 import AspisRR23Execution
   2 import AspisRR23InventoryGuards
   3 
   4 set_option autoImplicit false
   5 noncomputable section
   6 namespace AspisRR.Repaired
   7 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8 open AspisV8R19.MemoizedProgramLaw
   9 open AspisRR.ReadScope
  10 variable {Tape : Type}
  11 
  12 def emptyFinal : FinalObserver Tape := fun _ => ⟨[],[],∅⟩
  13 
  14 theorem empty_decoder_satisfier (H : Bytes → State) (log : List (Bytes × State))
  15     (h : History) (r : JointCall Tape) (path : PathAnnotation) :
  16     DecoderPathsFixed H log h r path emptyFinal := by
  17   intro i av selected
  18   exact (Finset.notMem_empty i selected).elim
  19 
  20 theorem empty_poles_satisfier {K : Type} :
  21     PoleSetBoundFixed (fun (_ : Witness) (_ : History) (_ : K) => ∅) := by
  22   intro x w h lambda valid
  23   simp
  24 
  25 /-- ONE joint abort model satisfies the revised targets together with the
  26 same independently fixed observer shape. It supplies no real-client source
  27 instance and no PublicHybridLawFixed instance for honest execution. -/
  28 theorem abort_joint_fixed (tape : Tape) :
  29     JointLaw (abortSimulator tape) 1 (abortCode tape) ∧
  30     DrawsAdmissible (abortObserver (Tape := Tape)) (fun _ _ _ => abortSource.draws) ∧
  31     ScopeAdmissible (abortObserver (Tape := Tape)) (sourceFootprint (abortObserver (Tape := Tape))) ∧
  32     CompletionAdmissible (abortObserver (Tape := Tape)) (fun _ _ _ => []) (fun _ _ _ => ∅) ∧
  33     ChronologyAdmissible (abortObserver (Tape := Tape)) (fun _ _ _ => ∅) (fun _ _ _ => ∅) ∧
  34     PublicationAdmissible (abortObserver (Tape := Tape)) (fun _ _ _ => none) ∧
  35     DrawsFresh (abortSimulator tape) (fun _ _ _ => abortSource.draws)
  36       emptyReachable emptyInventory emptyKnowledge (fun _ => 0) (fun _ => 1) ∧
  37     DrawsCausal (abortSimulator tape) (abortObserver (Tape := Tape)) (fun _ _ _ => abortSource.draws) ∧
  38     S2PlusFixed (abortSimulator tape) (fun _ _ => [([],1)])
  39       (fun _ _ _ => ∅) (fun _ _ _ => []) ∧
  40     S6PrimeFixed (abortSimulator tape) (sourceFootprint (abortObserver (Tape := Tape))) ∧
  41     PoleAfterCommitFixed (abortSimulator tape) (fun _ _ _ => ∅) (fun _ _ _ => ∅) ∧
  42     S4Fixed (abortSimulator tape) 0 (fun _ _ _ => none) ∧
  43     SourcePathsFixed (abortSimulator tape) (fun _ _ _ => abortSource.draws)
  44       (fun _ _ _ _ => none) ∧
  45     SourcePathsAdmissible (abortObserver (Tape := Tape)) (fun _ _ _ _ => none) ∧
  46     ChronologicalProviderFixed 1 0 (abortCode tape) ∧
  47     ConditionalTableLawFixed (abortSimulator tape) 1 (abortCode tape) ∧
  48     OperationalRealizationFixed 1 (abortCode tape) abortOperation := by
  49   have attached := source_observers_admissible (abortObserver (Tape := Tape))
  50   have paths := abort_fresh_causal_paths tape
  51   have scope := abort_scope_order_publication tape (sourceFootprint (abortObserver (Tape := Tape)))
  52     (fun _ _ _ => ∅) (fun _ _ _ => ∅)
  53   exact ⟨abort_joint_law tape,attached.1,attached.2.1,attached.2.2.1,
  54     attached.2.2.2.1,attached.2.2.2.2,paths.1,paths.2.1,abort_S2Plus tape,
  55     scope.1,scope.2.1,scope.2.2,paths.2.2.1,paths.2.2.2,
  56     abort_joint_execution tape⟩
  57 
  58 /-- S1 uses the SAME reachable domain as the toy's DrawsFresh. Its numerical
  59 delta, S3 and S5 remain exactly the landed record Props after erasure. -/
  60 theorem abort_record_props (tape : Tape) :
  61     AspisRR.Fixed.S1Fixed (records (abortSimulator tape)) AspisRR.Fixed.abortReal
  62       emptyReachable (fun _ => 0) ∧
  63     AspisRR.Fixed.S3Fixed (records (abortSimulator tape)) ∧
  64     AspisRR.S5 (records (abortSimulator tape)) := by
  65   rw [abort_record_six]
  66   have density := AspisRR.Fixed.abort_satisfies_S1Fixed
  67   exact ⟨⟨density.1,density.2.1,fun h _ => density.2.2 h trivial⟩,
  68     AspisRR.Fixed.abort_satisfies_S3Fixed,AspisRR.Fixed.abort_satisfies_S5⟩
  69 
  70 #print axioms empty_decoder_satisfier
  71 #print axioms empty_poles_satisfier
  72 #print axioms abort_joint_fixed
  73 #print axioms abort_record_props
  74 end AspisRR.Repaired
  75 end
```

## AspisRR23ObserverGuards.lean

Path: `docs/research/future-version/lean/refine/AspisRR23ObserverGuards.lean:1`.
SHA256 `570571e4ac2906fcad072b2e9a65c9309b2436cc3eacda0e10ce5dcaa62948d9`.

```lean
   1 import AspisRR23TargetGuards
   2 
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Repaired
   6 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   7 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   8 open AspisV8R19.OracleResampling AspisV8PairedCommitment
   9 open AspisRR.ReadScope
  10 variable {Tape : Type}
  11 theorem log_laundering_not_admissible (source : (SourceObserver Tape))
  12     (x : Public) (h : History) (r : (JointCall Tape)) (av : Bytes × State)
  13     (read : av ∈ r.log) (outside : av.1 ∉ sourceFootprint source x h r) :
  14     ¬ ScopeAdmissible source (fun _ _ r => r.log.map Prod.fst) := by
  15   intro eq
  16   apply outside
  17   have same := congrFun (congrFun (congrFun eq x) h) r
  18   rw [← same]
  19   exact List.mem_map.mpr ⟨av,read,rfl⟩
  20 
  21 theorem empty_draws_not_admissible (source : (SourceObserver Tape)) (bad : (DrawsObserver Tape))
  22     (empty : ∀ x h r, (bad x h r).roots = [])
  23     (x : Public) (h : History) (r : (JointCall Tape)) (root : State)
  24     (received : root ∈ (source x h r).draws.roots) :
  25     ¬ DrawsAdmissible source bad := by
  26   intro eq
  27   have same := congrArg (fun d : Draws => d.roots)
  28     (congrFun (congrFun (congrFun eq x) h) r)
  29   rw [empty] at same
  30   rw [← same] at received
  31   simp at received
  32 
  33 theorem erased_completion_not_admissible (source : (SourceObserver Tape))
  34     (opened : (OpenedObserver Tape)) (x : Public) (h : History) (r : (JointCall Tape))
  35     (nonempty : (source x h r).completion ≠ []) :
  36     ¬ CompletionAdmissible source (fun _ _ _ => []) opened := by
  37   intro eq
  38   exact nonempty (congrFun (congrFun (congrFun eq.1 x) h) r).symm
  39 
  40 theorem empty_poles_not_admissible {K : Type} (emitted : PoleObserver K)
  41     (w : Witness) (h : History) (lambda chi : K)
  42     (member : chi ∈ emitted w h lambda) :
  43     ¬ PoleSetAdmissible emitted (fun _ _ _ => ∅) := by
  44   intro eq
  45   have same := congrFun (congrFun (congrFun eq w) h) lambda
  46   rw [← same] at member
  47   simp at member
  48 
  49 theorem erased_pole_reads_not_admissible (source : (SourceObserver Tape))
  50     (commit : (ChronologyObserver Tape)) (x : Public) (h : History) (r : (JointCall Tape))
  51     (i : Nat) (member : i ∈ (source x h r).poleReads) :
  52     ¬ ChronologyAdmissible source (fun _ _ _ => ∅) commit := by
  53   intro eq
  54   have same := congrFun (congrFun (congrFun eq.1 x) h) r
  55   rw [← same] at member
  56   simp at member
  57 
  58 theorem reply_projection_not_admissible (source : (SourceObserver Tape))
  59     (x : Public) (h : History) (r : (JointCall Tape))
  60     (different : (source x h r).publication ≠ r.reply) :
  61     ¬ PublicationAdmissible source (fun _ _ r => r.reply) := by
  62   intro eq
  63   exact different (congrFun (congrFun (congrFun eq x) h) r).symm
  64 
  65 theorem absent_paths_not_admissible (source : (SourceObserver Tape))
  66     (x : Public) (h : History) (r : (JointCall Tape)) (i : Nat)
  67     (site : i ∈ (source x h r).sourceSites) :
  68     ¬ SourcePathsAdmissible source (fun _ _ _ _ => none) := by
  69   intro eq
  70   exact ((eq.2 x h r i).mp site) rfl
  71 
  72 theorem erased_selection_not_admissible (parsed bad : (FinalObserver Tape))
  73     (empty : ∀ r, (bad r).selected = ∅) (r : (JointCall Tape)) (i : Nat)
  74     (selected : i ∈ (parsed r).selected) : ¬ DecoderAdmissible parsed bad := by
  75   intro eq
  76   have same := congrArg AspisRR.Fixed.FinalObservation.selected (congrFun eq r)
  77   rw [empty] at same
  78   rw [← same] at selected
  79   simp at selected
  80 
  81 /-- Simultaneous model satisfier for every equality-based source observer.
  82 No target property (freshness, scope, completion, density, ...) is stored here.
  83 SourcePaths coverage is intentionally separate and still has to be supplied. -/
  84 theorem source_observers_admissible (source : (SourceObserver Tape)) :
  85     DrawsAdmissible source (fun x h r => (source x h r).draws) ∧
  86     ScopeAdmissible source (sourceFootprint source) ∧
  87     CompletionAdmissible source (fun x h r => (source x h r).completion)
  88       (fun x h r => (source x h r).opened) ∧
  89     ChronologyAdmissible source (fun x h r => (source x h r).poleReads)
  90       (fun x h r => (source x h r).commitReads) ∧
  91     PublicationAdmissible source (fun x h r => (source x h r).publication) :=
  92   ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  93 
  94 theorem source_paths_admissible (source : (SourceObserver Tape))
  95     (coverage : ∀ x h r i, i ∈ (source x h r).sourceSites ↔
  96       (source x h r).paths i ≠ none) :
  97     SourcePathsAdmissible source (fun x h r => (source x h r).paths) :=
  98   ⟨rfl,coverage⟩
  99 
 100 theorem parsed_observer_admissible (parsed : (FinalObserver Tape)) :
 101     DecoderAdmissible parsed parsed := rfl
 102 
 103 theorem emitted_poles_admissible {K : Type} (emitted : PoleObserver K) :
 104     PoleSetAdmissible emitted emitted := rfl
 105 
 106 #print axioms log_laundering_not_admissible
 107 #print axioms empty_draws_not_admissible
 108 #print axioms erased_completion_not_admissible
 109 #print axioms empty_poles_not_admissible
 110 #print axioms erased_pole_reads_not_admissible
 111 #print axioms reply_projection_not_admissible
 112 #print axioms absent_paths_not_admissible
 113 #print axioms erased_selection_not_admissible
 114 #print axioms source_observers_admissible
 115 #print axioms source_paths_admissible
 116 #print axioms parsed_observer_admissible
 117 #print axioms emitted_poles_admissible
 118 end AspisRR.Repaired
 119 end
```

## AspisRR23Observers.lean

Path: `docs/research/future-version/lean/refine/AspisRR23Observers.lean:1`.
SHA256 `105c9f4a32374be91897750e504353cbe17c1a8faee5c4fde367e2beeadcd2ad`.

```lean
   1 import AspisRR23Completion
   2 
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Repaired
   6 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   7 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   8 open AspisV8R19.OracleResampling AspisV8PairedCommitment
   9 open AspisRR.ReadScope
  10 variable {Tape : Type}
  11 open AspisRR.Fixed
  12 
  13 /-- transcript.rs:8-12 at ea976ef67b6, private-leaf-salts cfg selected.
  14 The selected domain is fixed bytes, never an address-builder parameter. -/
  15 def openingStartAddress (variant : Fin 256) (semanticState : State) : Bytes :=
  16   [85,78,80,82,79,86,69,68,58,82,49,58,80,82,73,86,65,84,69,45,83,65,76,84,69,68,58,80,51] ++
  17     [variant] ++ bytes semanticState
  18 
  19 /-- Reached prefix operand bundle. None means the statement digest was read
  20 but the precommit call was not reached. [] means no public-prefix read.
  21 Attempt identities and public operands are fixed by independent instrumentation;
  22 failures and retries remain in this list, without a fabricated nonce. -/
  23 structure AttemptPublic where
  24   attempt : Nat
  25   precommit : Option (Fin 256 × State × State)
  26 
  27 def attemptPrefix (x : Public) (a : AttemptPublic) : List Bytes :=
  28   statementDigestAddress x :: (match a.precommit with
  29     | none => []
  30     | some (variant,digest,nonce) => [precommitAddress x variant digest nonce])
  31 
  32 abbrev FinalObservation := AspisRR.Fixed.FinalObservation
  33 /-- Fixed grammar DATA, interpreted only by the round-18 byte constructors.
  34 The source join must attach operands to reached local values, including
  35 rejected attempts; this list is not a list of arbitrary byte addresses. -/
  36 inductive OwnFrame where
  37   | leaf (tag : Fin 256) (payload : Bytes) (salt : State)
  38   | node (left right : State)
  39   | openingStart (variant : Fin 256) (semanticState : State)
  40   | start (root : State)
  41   | semantic (state : State) (row : Nat) (tag : Fin 256) (payload : Bytes)
  42   | opening (state : State) (row : Nat) (payload : Bytes)
  43   | challenge (state : State)
  44   | advance (state : State)
  45 
  46 def frameAddress (x : Public) : OwnFrame → Bytes
  47   | .leaf tag payload salt => saltedLeafAddress tag payload salt
  48   | .node l r => nodeAddress l r
  49   | .openingStart variant state => openingStartAddress variant state
  50   | .start root => semanticStartAddress x root
  51   | .semantic s row tag payload => semanticAbsorbAddress s row tag payload
  52   | .opening s row payload => openingAbsorbAddress s row payload
  53   | .challenge s => challengeInput s
  54   | .advance s => advanceInput s
  55 
  56 abbrev PathAnnotation := Nat → Option (State × List Bytes)
  57 
  58 /-- Independent source instrumentation, NOT reconstructed from CallRecord.log.
  59 coins and answers are this call's entire private randomness / received oracle
  60 answers, in order. poleReads and commitReads are chronological log indices.
  61 publication is the entry's actual returned public response, including bottom.
  62 sourceSites contains ALL reached transcript-state source sites. -/
  63 structure SourceCall where
  64   attempts : List AttemptPublic
  65   draws : Draws
  66   coins : Bytes
  67   answers : List (Bytes × State)
  68   frames : List OwnFrame
  69   completion : CompletionTrace
  70   opened : Finset Bytes
  71   poleReads : Finset Nat
  72   commitReads : Finset Nat
  73   publication : Reply
  74   sourceSites : Finset Nat
  75   paths : PathAnnotation
  76 
  77 abbrev SourceObserver (Tape : Type) := Public → History → JointCall Tape → SourceCall
  78 abbrev DrawsObserver (Tape : Type) := Public → History → JointCall Tape → Draws
  79 abbrev ScopeObserver (Tape : Type) := Public → History → JointCall Tape → List Bytes
  80 abbrev ChronologyObserver (Tape : Type) := Public → History → JointCall Tape → Finset Nat
  81 abbrev PublicationObserver (Tape : Type) := Public → History → JointCall Tape → Reply
  82 abbrev PathsObserver (Tape : Type) := Public → History → JointCall Tape → PathAnnotation
  83 
  84 def sourceFootprint (source : (SourceObserver Tape)) (x : Public) (h : History)
  85     (r : JointCall Tape) : List Bytes :=
  86   let s := source x h r
  87   s.attempts.flatMap (attemptPrefix x) ++ s.frames.map (frameAddress x)
  88 
  89 def DrawsAdmissible (source : (SourceObserver Tape)) (drawn : (DrawsObserver Tape)) : Prop :=
  90   drawn = fun x h r => (source x h r).draws
  91 
  92 def ScopeAdmissible (source : (SourceObserver Tape)) (scope : (ScopeObserver Tape)) : Prop :=
  93   scope = sourceFootprint source
  94 
  95 def CompletionAdmissible (source : (SourceObserver Tape))
  96     (trace : (CompletionObserver Tape)) (opened : (OpenedObserver Tape)) : Prop :=
  97   trace = (fun x h r => (source x h r).completion) ∧
  98   opened = (fun x h r => (source x h r).opened)
  99 
 100 def ChronologyAdmissible (source : (SourceObserver Tape))
 101     (pole commit : (ChronologyObserver Tape)) : Prop :=
 102   pole = (fun x h r => (source x h r).poleReads) ∧
 103   commit = (fun x h r => (source x h r).commitReads)
 104 
 105 def PublicationAdmissible (source : (SourceObserver Tape))
 106     (publication : (PublicationObserver Tape)) : Prop :=
 107   publication = fun x h r => (source x h r).publication
 108 
 109 /-- Exact annotation AND coverage; no always-None escape at a source site. -/
 110 def SourcePathsAdmissible (source : (SourceObserver Tape)) (path : (PathsObserver Tape)) : Prop :=
 111   path = (fun x h r => (source x h r).paths) ∧
 112   ∀ x h r i, i ∈ (source x h r).sourceSites ↔ path x h r i ≠ none
 113 
 114 abbrev FinalObserver (Tape : Type) := JointCall Tape → FinalObservation
 115 
 116 def DecoderAdmissible (parsed : (FinalObserver Tape)) (final : (FinalObserver Tape)) : Prop :=
 117   final = parsed
 118 
 119 /-- Emitted witness/lambda slot set. Lambda is explicit: a set chosen after
 120 seeing chi would have the wrong quantifiers. K is supplied by the field join. -/
 121 abbrev PoleObserver (K : Type) := Witness → History → K → Finset K
 122 
 123 def PoleSetAdmissible {K : Type} (emitted poles : PoleObserver K) : Prop :=
 124   poles = emitted
 125 
 126 end AspisRR.Repaired
 127 end
```

## AspisRR23OperandGap.lean

Path: `docs/research/future-version/lean/refine/AspisRR23OperandGap.lean:1`.
SHA256 `64493161034c7320224aa17a8db220e878727f9c3830621f93141badda9b89b5`.

```lean
   1 import AspisRR23TargetGuards
   2 import AspisRRKSDomainOverlap
   3 
   4 /-! Model diagnostic for the round-20 separation step. A fixed source DATA
   5 observer can contain a transcript operand without including it in draws.
   6 This is not an instance of the Rust client or a KS-failure counterexample. -/
   7 set_option autoImplicit false
   8 noncomputable section
   9 namespace AspisRR.Repaired.OperandGap
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw
  12 variable {Tape : Type}
  13 open FS AspisR1
  14 open AspisRR.Fixed (challengeInput)
  15 open AspisRR.ReadScope AspisRR.ScopePrefetch AspisRR.KSDomain
  16 
  17 /-- No reconstruction from the call log; immutable source data. The missing
  18 invariant is precisely the relation between frames and draw provenance. -/
  19 def source (base : SourceCall) (s : State) : (SourceObserver Tape) :=
  20   fun _ _ _ => { base with
  21     draws := ⟨[], [], ⟨[], []⟩⟩
  22     frames := [.challenge s]
  23     sourceSites := ∅
  24     paths := fun _ => none }
  25 
  26 def record (tape : Tape) (s answer : State) : (JointCall Tape) :=
  27   ⟨⟨none, fun _ => none, [(challengeInput s,answer)], [], false⟩, tape⟩
  28 
  29 def drawn (base : SourceCall) (s : State) : (DrawsObserver Tape) :=
  30   fun x h r => (source (Tape := Tape) base s x h r).draws
  31 
  32 theorem fixed_scope (tape : Tape) (base : SourceCall) (s answer : State) :
  33     ScopeAdmissible (source (Tape := Tape) base s) (sourceFootprint (source (Tape := Tape) base s)) ∧
  34     S6PrimeFixed (singletonSimulator (record tape s answer))
  35       (sourceFootprint (source (Tape := Tape) base s)) := by
  36   refine ⟨rfl, ?_⟩
  37   intro x h ow member positive av read
  38   have eq := List.mem_singleton.mp member
  39   subst ow
  40   have eq := List.mem_singleton.mp read
  41   subst av
  42   apply List.mem_append_right
  43   exact List.mem_singleton.mpr rfl
  44 
  45 theorem fixed_draws (tape : Tape) (base : SourceCall) (s answer : State)
  46     (reachable : History → Prop) (inventory : History → PriorInventory)
  47     (externalKnowledge : History → Finset Bytes)
  48     (certified : ∀ h, reachable h → HistoryInvariant inventory externalKnowledge h) :
  49     DrawsAdmissible (source (Tape := Tape) base s) (drawn (Tape := Tape) base s) ∧
  50     DrawsFresh (singletonSimulator (record tape s answer)) (drawn (Tape := Tape) base s)
  51       reachable inventory externalKnowledge (fun _ => 0) (fun _ => 0) ∧
  52     DrawsCausal (singletonSimulator (record tape s answer)) (source (Tape := Tape) base s) (drawn (Tape := Tape) base s) := by
  53   refine ⟨rfl, ⟨certified, ?_⟩, ?_⟩
  54   · intro x h
  55     refine ⟨le_refl _,le_refl _,?_⟩
  56     simp [probability, singletonSimulator, DrawHit, drawn, source]
  57   · intro x h ow member positive h' ow' member' positive' coins answers metadata
  58     rfl
  59 
  60 /-- Guarded path attachment is also satisfied: the site inventory is empty.
  61 It does not assert that every transcript operand is a source site. -/
  62 theorem fixed_empty_paths (tape : Tape) (base : SourceCall) (s answer : State) :
  63     SourcePathsAdmissible (source (Tape := Tape) base s) (fun _ _ _ _ => none) ∧
  64     SourcePathsFixed (singletonSimulator (record tape s answer)) (drawn (Tape := Tape) base s)
  65       (fun _ _ _ _ => none) := by
  66   refine ⟨⟨rfl, ?_⟩, ?_⟩
  67   · intro x h r i
  68     simp [source]
  69   · intro x h ow member positive H consistent i av root suffixes read annotation
  70     cases annotation
  71 
  72 /-- Literal overlap has unit mass under this unit call law, despite zero
  73 DrawHit mass for EVERY pre-call guess set. This is not a collision bound. -/
  74 theorem input_overlap_mass_one (tape : Tape) (s answer : State) (x : Public) (h : History) :
  75     probability (singletonSimulator (record tape s answer) x h)
  76       (fun r => ∃ av ∈ r.log, av.1.take 32 = bytes s) = 1 := by
  77   have hit : ∃ av ∈ (record tape s answer).log, av.1.take 32 = bytes s := by
  78     refine ⟨(challengeInput s,answer), List.mem_singleton_self _, ?_⟩
  79     simp [challengeInput, bytes_length]
  80   simp [singletonSimulator, probability, hit]
  81 
  82 /-- Corrected L1's explicit alias event holds deterministically here. Thus
  83 zero DrawHit charge cannot pay for this alias event under the fixed Props. -/
  84 theorem footprint_alias (base : SourceCall) (s : State) (x : Public)
  85     (h : History) (r : (JointCall Tape)) :
  86     BadState (sourceFootprint (source (Tape := Tape) base s) x h r) (bytes s) := by
  87   refine ⟨challengeInput s, ?_, Or.inl rfl⟩
  88   apply List.mem_append_right
  89   exact List.mem_singleton.mpr rfl
  90 
  91 /-- The operand can be the state of a recorded transcript in a consistent
  92 complete log OUTSIDE the existing collision event. No hash axiom is assumed.
  93 The final origin is earlier, so corrected L1's chronology is respected. -/
  94 theorem operand_overlap_outside_collision (tape : Tape) (iv : State) (pub : Bytes) (root : State) :
  95     ∃ H : Bytes → State,
  96       let s := H (AspisR1.RawTranscriptFrameBytes.rowZero
  97         (H (AspisR1.RawTranscriptFrameBytes.publicInit pub root)))
  98       (record tape s (H (challengeInput s))).log = (eval H (prefetch pub root)).1.drop 2 ∧
  99       ¬ BinCombinedMerkleCollision.Coll iv (0 + 3 + 1111)
 100         (eval H (prefetch pub root)) := by
 101   obtain ⟨H, overlap, outside⟩ := overlap_outside_collision iv pub root
 102   refine ⟨H, ?_, outside⟩
 103   rw [prefetch_trace]
 104   rfl
 105 
 106 #print axioms footprint_alias
 107 #print axioms fixed_scope
 108 #print axioms fixed_draws
 109 #print axioms fixed_empty_paths
 110 #print axioms input_overlap_mass_one
 111 #print axioms operand_overlap_outside_collision
 112 end AspisRR.Repaired.OperandGap
 113 end
```

## AspisRR23ParsedAttachment.lean

Path: `docs/research/future-version/lean/refine/AspisRR23ParsedAttachment.lean:1`.
SHA256 `c9255eea6385791bdfcdf8b0645b954b32aa101d4a1d9e13466866cdea96ed43`.

```lean
   1 import AspisRRParsedClassifierAttachment
   2 import AspisRR23Targets
   3 
   4 set_option autoImplicit false
   5 noncomputable section
   6 namespace AspisRR.Repaired
   7 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9 open AspisV8R19.OracleResampling AspisV8PairedCommitment
  10 open AspisRR.ReadScope
  11 variable {Tape : Type}
  12 open FS FS2 R0C.V3 AspisR1 OraclePortStoredExperimentC4
  13 open AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
  14 namespace ParsedAttachment
  15 attribute [local instance] Classical.propDecidable
  16 abbrev parsedRoots := AspisRR.ParsedClassifierAttachment.parsedRoots
  17 abbrev transcriptSite := AspisRR.ParsedClassifierAttachment.transcriptSite
  18 /-- No parallel address/decode selection: filter the canonical KS sites by
  19 their actual decoder completion, retaining the canonical chronological index. -/
  20 def finalObserver (input : Input)
  21     (whole : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
  22     (h : History) (after : List (Bytes × State)) : (FinalObserver Tape) := fun call =>
  23   ⟨input.statement.pubBytes, parsedRoots input.stored,
  24     (((scan AspisRows40.FinalStarts.decFinal 0 h.table (call.log ++ after)).filter
  25       (fun s => s.index < call.log.length ∧ transcriptSite input.statement whole s)).map Site.index).toFinset⟩
  26 
  27 theorem selected_iff (input : Input)
  28     (whole : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
  29     (h : History) (after : List (Bytes × State)) (call : (JointCall Tape)) (i : Nat) :
  30     i ∈ (finalObserver input whole h after call).selected ↔
  31       ∃ s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table (call.log ++ after),
  32         s.index < call.log.length ∧ transcriptSite input.statement whole s ∧ s.index = i := by
  33   simp only [finalObserver, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  34   constructor
  35   · rintro ⟨s,⟨member,within,site⟩,index⟩
  36     exact ⟨s,member,within,site,index⟩
  37   · rintro ⟨s,member,within,site,index⟩
  38     exact ⟨s,⟨member,within,site⟩,index⟩
  39 
  40 
  41 theorem attached_site_selected (input : Input)
  42     (whole : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
  43     (h : History) (after : List (Bytes × State)) (call : (JointCall Tape)) (s : Site Bytes State)
  44     (member : s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table (call.log ++ after))
  45     (within : s.index < call.log.length)
  46     (hit : siteHit AspisRows40.FinalStarts.decFinal
  47       (attached (AspisAcceptance.bad AspisOneTx.decodePairS) input.statement whole) s) :
  48     s.index ∈ (finalObserver input whole h after call).selected := by
  49   apply (selected_iff input whole h after call s.index).mpr
  50   rcases hit with ⟨own,pend,g,p,m,c,decoded,follow,_,onFinal⟩
  51   exact ⟨s,member,within,⟨own,pend,g,p,m,c,decoded,follow,onFinal⟩,rfl⟩
  52 
  53 
  54 #print axioms selected_iff
  55 #print axioms attached_site_selected
  56 end ParsedAttachment
  57 end AspisRR.Repaired
  58 end
```

## AspisRR23ParsedSeparation.lean

Path: `docs/research/future-version/lean/refine/AspisRR23ParsedSeparation.lean:1`.
SHA256 `2ea6c6ab88475e0693c80d8b656cfc70782eb0190515b8a93ccc4fcda47f3203`.

```lean
   1 import AspisRR23ParsedAttachment
   2 import AspisRR23CanonicalCap
   3 
   4 /-! Separation for completions on the actual parsed final transcript.
   5 The full canonical scan is deliberately not asserted empty: S may have
   6 successfully decoded starts for its own, different transcript. -/
   7 set_option autoImplicit false
   8 noncomputable section
   9 namespace AspisRR.Repaired.ParsedAttachment
  10 open FS FS2 R0C.V3 AspisV8PairedCommitment
  11 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  12 open AspisV8R19.MemoizedProgramLaw
  13 open AspisR1 AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
  14 variable {Tape : Type}
  15 attribute [local instance] Classical.propDecidable
  16 
  17 /-- Uses the existing guarded DecoderPathsFixed on the explicit parsed final
  18 observer. Its selection has been connected to the classifier above; the path
  19 provenance instance remains a conformance obligation, not a new callback. -/
  20 theorem final_simulator_hit_collision {O : Type} (iv : State) (Q : Nat)
  21     (S : (Simulator Tape)) (drawn : (DrawsObserver Tape)) (path : (PathsObserver Tape))
  22     (source : SourcePathsFixed S drawn path)
  23     (x : Public) (h : History) (ow : (JointCall Tape) × ℚ)
  24     (supported : ow ∈ S x h) (positive : 0 < ow.2)
  25     (H : Bytes → State) (r : View Bytes State O)
  26     (consistent : ∀ q ∈ r.1, q.2 = H q.1)
  27     (budget : firstReads emptyTable r.1 ≤ Q)
  28     (complete : (h.log ++ ow.1.log).Sublist r.1)
  29     (after : List (Bytes × State))
  30     (input : OraclePortStoredExperimentC4.Input)
  31     (whole : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
  32     (decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1)
  33       (finalObserver input whole h after))
  34     (fresh : ∀ root ∈ parsedRoots input.stored, root ∉ (drawn x h ow.1).roots)
  35     (s : Site Bytes State)
  36     (member : s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table (ow.1.log ++ after))
  37     (within : s.index < ow.1.log.length)
  38     (hit : siteHit AspisRows40.FinalStarts.decFinal
  39       (attached (AspisAcceptance.bad AspisOneTx.decodePairS) input.statement whole) s) :
  40     BinCombinedMerkleCollision.Coll iv Q r := by
  41   by_contra outside
  42   obtain ⟨pre,eq,idx,tab,freshAddress,decoded⟩ := scan_spec _ _ _ _ s member
  43   have idx' : s.index = pre.length := by simpa only [Nat.zero_add] using idx
  44   have combinedPosition : (ow.1.log ++ after)[s.index]? = some (s.address,s.answer) := by
  45     rw [eq,idx']
  46     simp
  47   have position : ow.1.log[s.index]? = some (s.address,s.answer) := by
  48     simpa only [List.getElem?_append, if_pos within] using combinedPosition
  49   have chosen := attached_site_selected input whole h after ow.1 s member within hit
  50   have absent := SelectedCap.no_selected_decode iv Q S drawn path source x h ow
  51     supported positive H r consistent budget outside complete (finalObserver input whole h after)
  52     decoder fresh s.index (s.address,s.answer) chosen position
  53   have combinedBefore : AspisRR.LazyContext.finalTable h.table
  54       ((ow.1.log ++ after).take s.index) = s.before := by
  55     rw [eq,idx',List.take_left,KSCanonicalCap.finalTable_eq_applyTrace,← tab]
  56   have before : AspisRR.LazyContext.finalTable h.table (ow.1.log.take s.index) = s.before := by
  57     simpa only [List.take_append, Nat.sub_eq_zero_of_le (Nat.le_of_lt within),
  58       List.take_zero, List.append_nil] using combinedBefore
  59   rw [before] at absent
  60   exact decoded absent
  61 
  62 #check @final_simulator_hit_collision
  63 #print axioms final_simulator_hit_collision
  64 end AspisRR.Repaired.ParsedAttachment
  65 end
```

## AspisRR23Satisfiers.lean

Path: `docs/research/future-version/lean/refine/AspisRR23Satisfiers.lean:1`.
SHA256 `98290b6f266cbfeb824c178639975275f8db9d5faf39ea1c73e7b75d732e52df`.

```lean
   1 import AspisRR23ObserverGuards
   2 
   3 /-! Joint abort model witnesses: satisfiability, not a privacy source instance.
   4 The history domain has a nonempty witness; arbitrary infinite prior tables
   5 are explicitly outside it. All source attachments use the SAME fixed source.
   6 S1 uses the erased record law and its existing numerical delta. -/
   7 set_option autoImplicit false
   8 noncomputable section
   9 namespace AspisRR.Repaired
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisV8R19.OracleResampling AspisV8PairedCommitment
  13 open AspisRR.ReadScope
  14 variable {Tape : Type}
  15 attribute [local instance] Classical.propDecidable
  16 
  17 def abortRecord (tape : Tape) (h : History) : JointCall Tape :=
  18   ⟨AspisRR.Fixed.abortRecord h,tape⟩
  19 def abortSimulator (tape : Tape) : Simulator Tape := fun _ h => [(abortRecord tape h,1)]
  20 def abortCode (tape : Tape) (_ : Fin 1) (_ : Public) (h : History) :
  21     Program Bytes State (JointCall Tape) := .done (abortRecord tape h)
  22 
  23 def abortSource : SourceCall :=
  24   ⟨[],⟨[],[],⟨[],[]⟩⟩,[],[],[],[],∅,∅,∅,none,∅,fun _ => none⟩
  25 def abortObserver : SourceObserver Tape := fun _ _ _ => abortSource
  26 
  27 def emptyInventory (_ : History) : PriorInventory := ⟨∅,∅⟩
  28 def emptyKnowledge (_ : History) : Finset Bytes := ∅
  29 def emptyReachable (h : History) : Prop := h.table = (fun _ => none) ∧ h.log = []
  30 
  31 theorem empty_domain_inhabited : ∃ h, emptyReachable h :=
  32   ⟨⟨fun _ => none,[],[]⟩,rfl,rfl⟩
  33 
  34 theorem empty_history_certified (h : History) (reached : emptyReachable h) :
  35     HistoryInvariant emptyInventory emptyKnowledge h := by
  36   rcases reached with ⟨table,log⟩
  37   simp [HistoryInvariant, emptyInventory, emptyKnowledge, table, log]
  38 
  39 theorem abort_joint_law (tape : Tape) :
  40     JointLaw (abortSimulator tape) 1 (abortCode tape) := by
  41   refine ⟨by omega, ?_, ?_⟩
  42   · intro x h
  43     simp [abortSimulator, IsLaw]
  44   · intro x h f
  45     simp [abortSimulator, abortCode, mean, lazyMean]
  46 
  47 theorem abort_S2Plus (tape : Tape) :
  48     S2PlusFixed (abortSimulator tape) (fun _ _ => [([],1)])
  49       (fun _ _ _ => ∅) (fun _ _ _ => []) := by
  50   refine ⟨⟨?_,?_⟩,?_,?_⟩
  51   · intro x h
  52     refine ⟨rfl,?_⟩
  53     intro ow member positive
  54     have eq := List.mem_singleton.mp member
  55     subst ow
  56     simp [abortRecord, AspisRR.Fixed.abortRecord]
  57   · intro x h ow member positive
  58     have eq := List.mem_singleton.mp member
  59     subst ow
  60     simp [installed, abortRecord, AspisRR.Fixed.abortRecord]
  61   · intro x h ow member positive
  62     simp
  63   · intro x h ow member positive
  64     have eq := List.mem_singleton.mp member
  65     subst ow
  66     simp [installed, abortRecord, AspisRR.Fixed.abortRecord]
  67 
  68 theorem abort_scope_order_publication (tape : Tape) (scope : ScopeObserver Tape)
  69     (pole commit : ChronologyObserver Tape) :
  70     S6PrimeFixed (abortSimulator tape) scope ∧
  71     PoleAfterCommitFixed (abortSimulator tape) pole commit ∧
  72     S4Fixed (abortSimulator tape) 0 (fun _ _ _ => none) := by
  73   refine ⟨?_,?_,?_⟩
  74   · intro x h ow member positive av read
  75     have eq := List.mem_singleton.mp member
  76     subst ow
  77     simp [abortRecord, AspisRR.Fixed.abortRecord] at read
  78   · intro x h ow member positive i av read
  79     have eq := List.mem_singleton.mp member
  80     subst ow
  81     simp [abortRecord, AspisRR.Fixed.abortRecord] at read
  82   · intro x h ow member positive
  83     have eq := List.mem_singleton.mp member
  84     subst ow
  85     exact ⟨by simp [abortRecord, AspisRR.Fixed.abortRecord],rfl⟩
  86 
  87 theorem abort_fresh_causal_paths (tape : Tape) :
  88     DrawsFresh (abortSimulator tape) (fun _ _ _ => abortSource.draws)
  89       emptyReachable emptyInventory emptyKnowledge (fun _ => 0) (fun _ => 1) ∧
  90     DrawsCausal (abortSimulator tape) (abortObserver (Tape := Tape)) (fun _ _ _ => abortSource.draws) ∧
  91     SourcePathsFixed (abortSimulator tape) (fun _ _ _ => abortSource.draws)
  92       (fun _ _ _ _ => none) ∧
  93     SourcePathsAdmissible (abortObserver (Tape := Tape)) (fun _ _ _ _ => none) := by
  94   refine ⟨⟨empty_history_certified,?_⟩,?_,?_,?_⟩
  95   · intro x h
  96     refine ⟨le_refl _,by norm_num,?_⟩
  97     simp [probability, abortSimulator, abortSource, DrawHit, emptyInventory]
  98     split <;> norm_num
  99   · intro x h ow member positive h' ow' member' positive' coins answers metadata
 100     rfl
 101   · intro x h ow member positive H consistent i av root suffixes read annotation
 102     cases annotation
 103   · refine ⟨rfl,?_⟩
 104     intro x h r i
 105     simp [abortObserver, abortSource]
 106 
 107 /-- Joint toy meets the unchanged six record obligations under the exact
 108 record projection. It does not instantiate client/honest compiler identities. -/
 109 theorem abort_record_six (tape : Tape) :
 110     records (abortSimulator tape) = AspisRR.Fixed.abortSimulator := by
 111   funext x h
 112   rfl
 113 
 114 /-- A changed saved label is still rejected within the same instance, even
 115 if conflict is true. Distinct ids deliberately have no equality requirement. -/
 116 theorem changed_saved_label_fails (r : JointCall Tape)
 117     (trace : CompletionObserver Tape) (x : Public) (h : History)
 118     (id : CommitmentId) (root v w : State) (pos : Nat)
 119     (first : .save id root pos v ∈ trace x h r)
 120     (second : .save id root pos w ∈ trace x h r) (different : v ≠ w) :
 121     ¬ ImmutableCompletion (singletonSimulator r) trace := by
 122   intro good
 123   exact different ((good x h (r,1) (List.mem_singleton_self _) (by norm_num)).2.1
 124     id root pos v w first second)
 125 
 126 /-- The repaired uniqueness predicate permits a root alias across two
 127 independent commitment identities, with no root-injectivity premise. -/
 128 theorem distinct_instances_allow_root_alias (id other : CommitmentId)
 129     (distinct : id ≠ other) (root v w : State) (pos : Nat) :
 130     ∀ key r p a b,
 131       .save key r p a ∈ ([.save id root pos v,.save other root pos w] : CompletionTrace) →
 132       .save key r p b ∈ ([.save id root pos v,.save other root pos w] : CompletionTrace) →
 133       a = b := by
 134   intro key r p a b ha hb
 135   simp only [List.mem_cons, List.not_mem_nil, or_false, CompletionEvent.save.injEq] at ha hb
 136   rcases ha with ⟨ha,_,_,va⟩ | ⟨ha,_,_,va⟩ <;>
 137     rcases hb with ⟨hb,_,_,vb⟩ | ⟨hb,_,_,vb⟩
 138   · exact va.trans vb.symm
 139   · exact (distinct (ha.symm.trans hb)).elim
 140   · exact (distinct (hb.symm.trans ha)).elim
 141   · exact va.trans vb.symm
 142 
 143 #print axioms empty_domain_inhabited
 144 #print axioms empty_history_certified
 145 #print axioms abort_joint_law
 146 #print axioms abort_S2Plus
 147 #print axioms abort_scope_order_publication
 148 #print axioms abort_fresh_causal_paths
 149 #print axioms abort_record_six
 150 #print axioms changed_saved_label_fails
 151 #print axioms distinct_instances_allow_root_alias
 152 end AspisRR.Repaired
 153 end
```

## AspisRR23SelectedCap.lean

Path: `docs/research/future-version/lean/refine/AspisRR23SelectedCap.lean:1`.
SHA256 `db379a15999c271df0ddd4ec9d15f586c471c07447dcf217dd966a927a057053`.

```lean
   1 import AspisRR23Targets
   2 import AspisRowStarts
   3 
   4 set_option autoImplicit false
   5 noncomputable section
   6 namespace AspisRR.Repaired
   7 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9 open AspisV8R19.OracleResampling AspisV8PairedCommitment
  10 open AspisRR.ReadScope
  11 variable {Tape : Type}
  12 open FS AspisR1
  13 namespace SelectedCap
  14 attribute [local instance] Classical.propDecidable
  15 /-- The guarded path Props suffice at classifier-selected successful starts.
  16 Scope and draw freshness are not substituted for these path attachments. -/
  17 theorem no_selected_decode {O : Type} (iv : State) (Q : Nat)
  18     (S : (Simulator Tape)) (drawn : (DrawsObserver Tape)) (path : (PathsObserver Tape))
  19     (source : SourcePathsFixed S drawn path)
  20     (x : Public) (h : History) (ow : (JointCall Tape) × ℚ)
  21     (supported : ow ∈ S x h) (positive : 0 < ow.2)
  22     (H : Bytes → State) (r : View Bytes State O)
  23     (consistent : ∀ q ∈ r.1, q.2 = H q.1)
  24     (budget : firstReads emptyTable r.1 ≤ Q)
  25     (outside : ¬ BinCombinedMerkleCollision.Coll iv Q r)
  26     (complete : (h.log ++ ow.1.log).Sublist r.1)
  27     (final : (FinalObserver Tape))
  28     (decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1) final)
  29     (fresh : ∀ root ∈ (final ow.1).roots, root ∉ (drawn x h ow.1).roots)
  30     (i : Nat) (av : Bytes × State) (selected : i ∈ (final ow.1).selected)
  31     (position : ow.1.log[i]? = some av) :
  32     AspisRows40.FinalStarts.decFinal av.1
  33       (AspisRR.LazyContext.finalTable h.table (ow.1.log.take i)) = none := by
  34   by_contra decoded
  35   obtain ⟨sourceRoot, targetRoot, suffixes, annotation, targetMem, targetPath, targetState⟩ :=
  36     decoder i av selected position decoded
  37   obtain ⟨sourceMem, sourcePath, sourceState⟩ := source x h ow supported positive H
  38     (fun q hq => consistent q (complete.subset hq)) i av sourceRoot suffixes position annotation
  39   have recordedPrefix : (h.log ++ ow.1.log.take i).Sublist r.1 :=
  40     ((List.Sublist.refl h.log).append (List.take_sublist i ow.1.log)).trans complete
  41   have equal : AspisRR.OriginPath.state H (x.pubBytes) sourceRoot suffixes =
  42       AspisRR.OriginPath.state H (final ow.1).target targetRoot suffixes :=
  43     AspisRR.ReadScope.bytes_injective (sourceState.symm.trans targetState)
  44   have rootsEqual := AspisRR.OriginPath.root_eq_of_state_eq iv Q H r consistent budget
  45     outside (x.pubBytes) (final ow.1).target sourceRoot targetRoot suffixes
  46     (sourcePath.trans recordedPrefix) targetPath equal
  47   exact fresh targetRoot targetMem (rootsEqual ▸ sourceMem)
  48 
  49 
  50 /-- A cap ledger for one selected query, retaining its chronological table.
  51 This is an upper cap, not the library's decoderFirstWeight. -/
  52 def queryCap (T : Table Bytes State) (address : Bytes) : ℚ := by
  53   classical
  54   exact if AspisRows40.FinalStarts.decFinal address T = none then 0
  55     else AspisPerStep.RowStarts.capMax
  56 
  57 theorem adversary_query_cap (T : Table Bytes State) (address : Bytes) :
  58     queryCap T address ≤ AspisPerStep.RowStarts.capMax := by
  59   classical
  60   unfold queryCap
  61   split
  62   · exact AspisPerStep.RowStarts.capMax_nonneg
  63   · exact le_refl _
  64 
  65 /-- S's selected query costs zero off the ONE full-log collision event.
  66 The adversary cap above has no such gate. All path and log premises are
  67 visible; final selection and roots may be taken after execution. -/
  68 theorem simulator_query_cap {O : Type} (iv : State) (Q : Nat)
  69     (S : (Simulator Tape)) (drawn : (DrawsObserver Tape)) (path : (PathsObserver Tape))
  70     (source : SourcePathsFixed S drawn path)
  71     (x : Public) (h : History) (ow : (JointCall Tape) × ℚ)
  72     (supported : ow ∈ S x h) (positive : 0 < ow.2)
  73     (H : Bytes → State) (r : View Bytes State O)
  74     (consistent : ∀ q ∈ r.1, q.2 = H q.1)
  75     (budget : firstReads emptyTable r.1 ≤ Q)
  76     (complete : (h.log ++ ow.1.log).Sublist r.1)
  77     (final : (FinalObserver Tape))
  78     (decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1) final)
  79     (fresh : ∀ root ∈ (final ow.1).roots, root ∉ (drawn x h ow.1).roots)
  80     (i : Nat) (av : Bytes × State) (selected : i ∈ (final ow.1).selected)
  81     (position : ow.1.log[i]? = some av) :
  82     queryCap (AspisRR.LazyContext.finalTable h.table (ow.1.log.take i)) av.1 ≤
  83       if BinCombinedMerkleCollision.Coll iv Q r then AspisPerStep.RowStarts.capMax else 0 := by
  84   classical
  85   by_cases collision : BinCombinedMerkleCollision.Coll iv Q r
  86   · rw [if_pos collision]
  87     exact adversary_query_cap _ _
  88   · rw [if_neg collision]
  89     have absent := no_selected_decode iv Q S drawn path source x h ow supported
  90       positive H r consistent budget collision complete final decoder fresh i av selected position
  91     simp only [queryCap, absent, if_true, le_refl]
  92 
  93 #check @no_selected_decode
  94 #print axioms no_selected_decode
  95 #check @adversary_query_cap
  96 #print axioms adversary_query_cap
  97 #check @simulator_query_cap
  98 #print axioms simulator_query_cap
  99 end SelectedCap
 100 end AspisRR.Repaired
 101 end
```

## AspisRR23TargetGuards.lean

Path: `docs/research/future-version/lean/refine/AspisRR23TargetGuards.lean:1`.
SHA256 `4a2aef0f0ed816db8d5ad2e0d5fd1f3bf97fa8aaa928afbca9718c7570c0ab67`.

```lean
   1 import AspisRR23Targets
   2 
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Repaired
   6 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   7 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   8 open AspisV8R19.OracleResampling AspisV8PairedCommitment
   9 open AspisRR.ReadScope
  10 variable {Tape : Type}
  11 open AspisRR.Fixed
  12 abbrev singletonSimulator (r : (JointCall Tape)) : (Simulator Tape) := fun _ _ => [(r,1)]
  13 
  14 theorem outside_read_fails_scope (source : (SourceObserver Tape)) (scope : (ScopeObserver Tape))
  15     (admissible : ScopeAdmissible source scope) (x : Public) (h : History)
  16     (r : (JointCall Tape)) (av : Bytes × State) (read : av ∈ r.log)
  17     (outside : av.1 ∉ sourceFootprint source x h r) :
  18     ¬ S6PrimeFixed (singletonSimulator r) scope := by
  19   intro good
  20   apply outside
  21   rw [← admissible]
  22   exact good x h (r,1) (List.mem_singleton_self _) (by norm_num) av read
  23 
  24 theorem guessed_draw_fails_fresh (source : (SourceObserver Tape)) (drawn : (DrawsObserver Tape))
  25     (admissible : DrawsAdmissible source drawn) (x : Public) (h : History)
  26     (r : (JointCall Tape)) (reachable : History → Prop) (inventory : History → PriorInventory)
  27     (externalKnowledge : History → Finset Bytes) (charge outsideCharge : History → ℚ)
  28     (reached : reachable h)
  29     (hit : DrawHit (source x h r).draws (inventory h).knowledge) (small : charge h < 1) :
  30     ¬ DrawsFresh (singletonSimulator r) drawn reachable inventory externalKnowledge charge outsideCharge := by
  31   intro good
  32   have bound := (good.2 x h).2.2
  33   rw [if_pos ⟨reached,good.1 h reached⟩] at bound
  34   have observed : DrawHit (drawn x h r) (inventory h).knowledge := by rw [admissible]; exact hit
  35   have one : (1 : ℚ) ≤ charge h := by
  36     simpa [singletonSimulator, probability, observed] using bound
  37   exact (not_le_of_gt small) one
  38 
  39 abbrev twoRunSimulator (r r' : JointCall Tape) : Simulator Tape :=
  40   fun _ _ => [(r,1/2),(r',1/2)]
  41 
  42 theorem history_draw_fails_causal (source : (SourceObserver Tape)) (drawn : (DrawsObserver Tape))
  43     (admissible : DrawsAdmissible source drawn) (x : Public)
  44     (h h' : History) (r r' : (JointCall Tape))
  45     (coins : (source x h r).coins = (source x h' r').coins)
  46     (answers : (source x h r).answers = (source x h' r').answers)
  47     (metadata : (source x h r).draws.pubData = (source x h' r').draws.pubData)
  48     (different : (source x h r).draws ≠ (source x h' r').draws) :
  49     ¬ DrawsCausal (twoRunSimulator r r') source drawn := by
  50   intro good
  51   apply different
  52   have eq := good x h (r,1/2) (by simp [twoRunSimulator]) (by norm_num)
  53     h' (r',1/2) (by simp [twoRunSimulator]) (by norm_num) coins answers metadata
  54   rw [admissible] at eq
  55   exact eq
  56 
  57 theorem excess_openings_fail (source : (SourceObserver Tape))
  58     (trace : (CompletionObserver Tape)) (opened : (OpenedObserver Tape))
  59     (admissible : CompletionAdmissible source trace opened)
  60     (spec : Public → History → Law (List (Bytes × State)))
  61     (x : Public) (h : History) (r : (JointCall Tape))
  62     (excess : 66 < (source x h r).opened.card) :
  63     ¬ S2PlusFixed (singletonSimulator r) spec opened trace := by
  64   intro good
  65   have bound := good.2.1 x h (r,1) (List.mem_singleton_self _) (by norm_num)
  66   rw [admissible.2] at bound
  67   change (source x h r).opened.card ≤ 22 * 3 at bound
  68   omega
  69 
  70 theorem excess_poles_fail {K : Type} (emitted poles : PoleObserver K)
  71     (admissible : PoleSetAdmissible emitted poles)
  72     (x : Public) (w : Witness) (h : History) (lambda : K)
  73     (valid : AspisR1.LiteralProtocol.relation x w)
  74     (excess : 857 ≤ (emitted w h lambda).card) : ¬ PoleSetBoundFixed poles := by
  75   intro good
  76   have bound := good x w h lambda valid
  77   rw [admissible] at bound
  78   omega
  79 
  80 theorem first_pole_fails_order (source : (SourceObserver Tape))
  81     (pole commit : (ChronologyObserver Tape))
  82     (admissible : ChronologyAdmissible source pole commit)
  83     (x : Public) (h : History) (r : (JointCall Tape)) (av : Bytes × State)
  84     (first : r.log[0]? = some av) (isPole : 0 ∈ (source x h r).poleReads) :
  85     ¬ PoleAfterCommitFixed (singletonSimulator r) pole commit := by
  86   intro good
  87   have observed : 0 ∈ pole x h r := by rw [admissible.1]; exact isPole
  88   obtain ⟨j, earlier, _⟩ := good x h (r,1) (List.mem_singleton_self _)
  89     (by norm_num) 0 av first observed
  90   omega
  91 
  92 theorem wrong_publication_fails (source : (SourceObserver Tape))
  93     (publication : (PublicationObserver Tape))
  94     (admissible : PublicationAdmissible source publication)
  95     (x : Public) (h : History) (r : (JointCall Tape)) (c : Nat)
  96     (different : (source x h r).publication ≠ r.reply) :
  97     ¬ S4Fixed (singletonSimulator r) c publication := by
  98   intro good
  99   apply different
 100   have eq := (good x h (r,1) (List.mem_singleton_self _) (by norm_num)).2
 101   rw [admissible] at eq
 102   exact eq
 103 
 104 theorem wrong_source_root_fails (source : (SourceObserver Tape))
 105     (drawn : (DrawsObserver Tape)) (path : (PathsObserver Tape))
 106     (drawOK : DrawsAdmissible source drawn)
 107     (pathOK : SourcePathsAdmissible source path)
 108     (x : Public) (h : History) (r : (JointCall Tape)) (H : Bytes → State)
 109     (consistent : ∀ av ∈ h.log ++ r.log, av.2 = H av.1)
 110     (i : Nat) (av : Bytes × State) (root : State) (suffixes : List Bytes)
 111     (read : r.log[i]? = some av)
 112     (annotation : (source x h r).paths i = some (root,suffixes))
 113     (missing : root ∉ (source x h r).draws.roots) :
 114     ¬ SourcePathsFixed (singletonSimulator r) drawn path := by
 115   intro good
 116   have annotated : path x h r i = some (root,suffixes) := by
 117     rw [pathOK.1]; exact annotation
 118   have bound := (good x h (r,1) (List.mem_singleton_self _) (by norm_num)
 119     H consistent i av root suffixes read annotated).1
 120   apply missing
 121   rw [drawOK] at bound
 122   exact bound
 123 
 124 theorem missing_decoder_path_fails (parsed final : (FinalObserver Tape))
 125     (admissible : DecoderAdmissible parsed final)
 126     (H : Bytes → State) (log : List (Bytes × State)) (h : History)
 127     (r : (JointCall Tape)) (path : PathAnnotation) (i : Nat) (av : Bytes × State)
 128     (selected : i ∈ (parsed r).selected) (read : r.log[i]? = some av)
 129     (success : AspisRows40.FinalStarts.decFinal av.1
 130       (AspisRR.LazyContext.finalTable h.table (r.log.take i)) ≠ none)
 131     (missing : path i = none) : ¬ DecoderPathsFixed H log h r path final := by
 132   intro good
 133   have relevant : i ∈ (final r).selected := by rw [admissible]; exact selected
 134   obtain ⟨sr,tr,suffixes,annotation,_⟩ := good i av relevant read success
 135   rw [missing] at annotation
 136   cases annotation
 137 
 138 #print axioms outside_read_fails_scope
 139 #print axioms guessed_draw_fails_fresh
 140 #print axioms history_draw_fails_causal
 141 #print axioms excess_openings_fail
 142 #print axioms excess_poles_fail
 143 #print axioms first_pole_fails_order
 144 #print axioms wrong_publication_fails
 145 #print axioms wrong_source_root_fails
 146 #print axioms missing_decoder_path_fails
 147 end AspisRR.Repaired
 148 end
```

## AspisRR23Targets.lean

Path: `docs/research/future-version/lean/refine/AspisRR23Targets.lean:1`.
SHA256 `badfe0d0ca111f7bb01bf2aea474a0207017e8bf70233ee662b48767414409c1`.

```lean
   1 import AspisRR23Observers
   2 
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Repaired
   6 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   7 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   8 open AspisV8R19.OracleResampling AspisV8PairedCommitment
   9 open AspisRR.ReadScope
  10 variable {Tape : Type}
  11 attribute [local instance] Classical.propDecidable
  12 open AspisRR.Fixed
  13 /-- Whole call, including rejected work; programming is covered by S2. -/
  14 def S6PrimeFixed (S : (Simulator Tape)) (scope : (ScopeObserver Tape)) : Prop :=
  15   ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
  16     ∀ av ∈ ow.1.log, av.1 ∈ scope x h ow.1
  17 
  18 /-- Guesses are fixed BEFORE the call. Public nonce/digest metadata is not
  19 claimed unpredictable. Both private draws and received answers are included.
  20 The source law must charge prior cache hits, guesses and aliases explicitly. -/
  21 def DrawHit (d : Draws) (guesses : Finset Bytes) : Prop :=
  22   (∃ label ∈ d.labels, label ∈ guesses) ∨
  23     (∃ root ∈ d.roots, bytes root ∈ guesses)
  24 
  25 /-- Certified reachable histories share S1's domain. The finite inventory
  26 covers the table, recorded inputs/outputs AND independently supplied pre-call
  27 knowledge. Arbitrary histories retain an explicit conservative outside charge. -/
  28 def DrawsFresh (S : (Simulator Tape)) (drawn : (DrawsObserver Tape))
  29     (reachable : History → Prop) (inventory : History → PriorInventory)
  30     (externalKnowledge : History → Finset Bytes)
  31     (charge outsideCharge : History → ℚ) : Prop :=
  32   (∀ h, reachable h → HistoryInvariant inventory externalKnowledge h) ∧
  33   ∀ x h, 0 ≤ charge h ∧ 0 ≤ outsideCharge h ∧
  34     probability (S x h) (fun r => DrawHit (drawn x h r) (inventory h).knowledge) ≤
  35       if reachable h ∧ HistoryInvariant inventory externalKnowledge h
  36       then charge h else outsideCharge h
  37 
  38 /-- Same public metadata, local randomness and received answers: changing
  39 prior history cannot change provenance. This is NOT inferred from final log. -/
  40 def DrawsCausal (S : Simulator Tape) (source : SourceObserver Tape)
  41     (drawn : DrawsObserver Tape) : Prop :=
  42   ∀ x h ow, ow ∈ S x h → 0 < ow.2 → ∀ h' ow',
  43     ow' ∈ S x h' → 0 < ow'.2 →
  44     (source x h ow.1).coins = (source x h' ow'.1).coins →
  45     (source x h ow.1).answers = (source x h' ow'.1).answers →
  46     (source x h ow.1).draws.pubData = (source x h' ow'.1).draws.pubData →
  47     drawn x h ow.1 = drawn x h' ow'.1
  48 
  49 def S2PlusFixed (S : (Simulator Tape))
  50     (spec : Public → History → Law (List (Bytes × State)))
  51     (opened : (OpenedObserver Tape)) (trace : (CompletionObserver Tape)) : Prop :=
  52   S2Plus S spec opened trace 22 3
  53 
  54 def PoleSetBoundFixed {K : Type} (poles : PoleObserver K) : Prop :=
  55   ∀ x w h lambda, AspisR1.LiteralProtocol.relation x w →
  56     (poles w h lambda).card ≤ 856
  57 
  58 def PoleAfterCommitFixed (S : (Simulator Tape))
  59     (pole commit : (ChronologyObserver Tape)) : Prop :=
  60   ∀ x h ow, ow ∈ S x h → 0 < ow.2 → ∀ i av,
  61     ow.1.log[i]? = some av → i ∈ pole x h ow.1 →
  62       ∃ j, j < i ∧ j ∈ commit x h ow.1
  63 
  64 def S4Fixed (S : (Simulator Tape)) (c : Nat) (publication : (PublicationObserver Tape)) : Prop :=
  65   ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
  66     ow.1.log.length ≤ c ∧ publication x h ow.1 = ow.1.reply
  67 
  68 def SourcePathsFixed (S : (Simulator Tape)) (drawn : (DrawsObserver Tape))
  69     (path : (PathsObserver Tape)) : Prop :=
  70   ∀ x h ow, ow ∈ S x h → 0 < ow.2 → ∀ H,
  71     (∀ av ∈ h.log ++ ow.1.log, av.2 = H av.1) →
  72     ∀ i av root suffixes,
  73       ow.1.log[i]? = some av → path x h ow.1 i = some (root,suffixes) →
  74       root ∈ (drawn x h ow.1).roots ∧
  75       AspisRR.OriginPath.Recorded H (h.log ++ ow.1.log.take i) x.pubBytes root suffixes ∧
  76       av.1.take 32 = bytes (AspisRR.OriginPath.state H x.pubBytes root suffixes)
  77 
  78 def DecoderPathsFixed (H : Bytes → State) (log : List (Bytes × State))
  79     (h : History) (call : (JointCall Tape)) (path : PathAnnotation)
  80     (final : (FinalObserver Tape)) : Prop :=
  81   AspisRR.Obligations.DecoderPaths H log h call.toCallRecord (final call).target (final call).roots path
  82     (fun i => i ∈ (final call).selected)
  83 
  84 end AspisRR.Repaired
  85 end
```

