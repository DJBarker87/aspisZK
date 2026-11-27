# Full original consumer index plus STATE extension

The following index is reproduced unchanged from the read-only audit at dc85553c353; labels refer to that audit's immutable snapshots, not new compile credit. Migrate every retained positive B/C1/CO/C2 physical consumer. S-D and explicit safe controls are diagnostic or row-free controls, not repaired sequence claims. The additional STATE snapshot and fifteen affected statements are in [STATE-EXTENSION.md](STATE-EXTENSION.md).

## 5. Exhaustive theorem-consumer index

The index includes single-state consumers as controls and the negative diagnostic
theorems, not only the headline sequence results. It scans theorem/lemma statements
and unfolds the relevant predicate packages (PoolRows11, RootRows11, Primitives12,
Root13, CommittedTrace13 and Domain1); MarkerStage and SeedCreationShape are also indexed as single-occurrence execution-shape controls.
Branch labels refer to the immutable revisions above; no branch checkout was made.

Codes:

- **V-B**: VACUOUS for a changed globally readable data projection between the
  two-or-more B states demanded by that instance. For Root13/CommittedTrace13,
  count only terminal constructors. Empty/single-terminal cases are SAFE-B.
- **V-C1 / V-CO**: VACUOUS when a fixed successful copy call requires different
  physical post AccountCopy values across the internally universal before states.
- **V-C2**: VACUOUS when the all-state C2 premise requires different copied
  post-data projections for the same successful call arguments.
- **S-B / S-C2**: SAFE single interpretation for that row. This does not cancel
  another V-C code in the same row.
- **S-D**: SAFE diagnostic/negative or data-preserving transport statement.
- **V-B(term)**: B is nested in a Root13 terminal constructor; the restriction
  is conditional on having at least two such instances.
- A row retaining one RootRows11/Root13 also retains their C1/CO restrictions
  where their constructors apply. The codes make these visible.

| Evidence | Theorem | Branches | Classification | Row / package in statement |
|---|---|---|---|---|
| `AspisMarkerCreationFold32.lean:13` | `seed_log_copy` | F, VC, VN, SR, P, R15 | V-C1 | copyOneState |
| `AspisMarkerCreationFold32.lean:51` | `created_marker_log_fields` | F, VC, VN, SR, P, R15 | V-C1 | copyOneState |
| `AspisMarkerEntryOwner32.lean:15` | `owner_change_preserves_borrow` | F, VC, VN, SR, P, R15 | S-D | poolTryBorrowDataBytes |
| `AspisMarkerFullFold33.lean:15` | `full_fold_marker` | F, VC, VN, SR, P, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisMarkerFullFold33.lean:153` | `root_marker_size` | F, VC, VN, SR, P, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisMarkerOwner35.lean:15` | `root_marker_size` | F, SR, P, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisMarkerOwner35X21.lean:15` | `root_marker_size` | F, SR, P, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisMarkerPrepareFold33.lean:92` | `marker_log_fields` | F, VC, VN, SR, P, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisMarkerSize32.lean:35` | `populated_account` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisPaymentPhysicalBound19.lean:27` | `physical_payout_without_extraction_bound19` | F, VC, VN, SR, P, R15 | V-B, V-C1, V-C2 | copyOneState, copyTwoData, poolTryBorrowDataBytes |
| `AspisPaymentProcess.lean:15` | `payment_process_final_step` | F, VC, VN, SR, P, R15 | S-B, V-C1, V-C2 | MarkerStage, copyOneState, copyTwoData, poolTryBorrowDataBytes |
| `AspisPoolBorrowSnapshotScope.lean:10` | `borrow_snapshots_agree` | F, VC, VN, SR, P, R15 | S-D | poolTryBorrowDataBytes |
| `AspisPoolCopiedDeltaPhysical.lean:9` | `copied_delta_physical` | F, VC, VN, SR, P, R15 | S-C2 | copyTwoData |
| `AspisPoolDirectoryScope.lean:39` | `identity_plan_shared_model` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisPoolHandlerPhysicalSettlement.lean:15` | `terminal_handler_physical_settlement` | F, VC, VN, SR, P, R15 | S-B, S-C2 | copyTwoData, poolTryBorrowDataBytes |
| `AspisPoolHandlerStep.lean:15` | `terminal_handler_settlement_step` | F, VC, VN, SR, P, R15 | S-B, S-C2 | copyTwoData, poolTryBorrowDataBytes |
| `AspisPoolLoadedDirectory.lean:52` | `terminal_master_data` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisPoolMarkerCreationPhysical.lean:11` | `marker_creation_physical` | F, VC, VN, SR, P, R15 | V-C1 | SeedCreationShape, copyOneState |
| `AspisPoolMarkerStage.lean:28` | `marker_stage_thread` | F, VC, VN, SR, P, R15 | V-C1 | MarkerStage, copyOneState |
| `AspisPoolPhysicalSettlement.lean:17` | `identity_settlement_physical_paid` | F, VC, VN, SR, P, R15 | S-B, S-C2 | copyTwoData, poolTryBorrowDataBytes |
| `AspisPoolPlanWorld.lean:10` | `identity_plan_prestate` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisPoolPlanWorld.lean:91` | `identity_plan_model` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisPoolPublicPhysicalSettlement.lean:10` | `terminal_process_physical_settlement` | F, VC, VN, SR, P, R15 | S-B, S-C2 | copyTwoData, poolTryBorrowDataBytes |
| `AspisPoolRuntimeWorld.lean:57` | `settle_delta_runtime_world` | F, VC, VN, SR, P, R15 | S-C2 | copyTwoData |
| `AspisPoolSeedCreationFrame.lean:15` | `seed_trace_frame` | F, VC, VN, SR, P, R15 | SAFE (state-indexed frame only) | SeedCreationShape |
| `AspisPoolSeedCreationPhysical.lean:50` | `seed_creation_physical` | F, VC, VN, SR, P, R15 | V-C1 | SeedCreationShape, copyOneState |
| `AspisPoolStepWorld.lean:16` | `identity_settlement_step` | F, VC, VN, SR, P, R15 | S-B, S-C2 | copyTwoData, poolTryBorrowDataBytes |
| `AspisPoolTerminalRequestTransport.lean:78` | `loaded_request_transport` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisPoolTerminalWritePhysical.lean:9` | `created_or_read_length` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisPoolTerminalWritePhysical.lean:41` | `terminal_writes_physical` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisPoolWholeHandlerStep.lean:21` | `terminal_handler_final_step` | F, VC, VN, SR, P, R15 | S-B, V-C1, V-C2 | MarkerStage, copyOneState, copyTwoData, poolTryBorrowDataBytes |
| `AspisPoolWholeProcessStep.lean:10` | `terminal_process_final_step` | F, VC, VN, SR, P, R15 | S-B, V-C1, V-C2 | MarkerStage, copyOneState, copyTwoData, poolTryBorrowDataBytes |
| `AspisPoolWriteSourceChecks.lean:9` | `account_data_length` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateEntryOwner11.lean:22` | `initialize_root_vault_exclusion11` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateFreshExclusion6.lean:13` | `fresh_plan_excludes_occupied` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateInitializeExclusion11.lean:36` | `vault_plan_excludes_marker11` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateInitializeLog11.lean:36` | `initialize_computed_marker_exclusion11` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateMarkerAdmission.lean:21` | `classifier_excludes_occupied` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateMarkerAdmission.lean:103` | `terminal_admission` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateOwnerEndpoint7.lean:41` | `previous_endpoint_owner_not_identified7` | F, VC, VN, SR, P, R15 | S-D | poolTryBorrowDataBytes |
| `AspisStatePayerBoundary8.lean:29` | `fresh_target_excludes_marker8` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStatePayerBoundary8.lean:69` | `borrowed_token_excludes_marker8` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawAdmission9.lean:14` | `terminal_selection9` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawAdmission9.lean:47` | `raw_selection9` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawAuthenticated9.lean:12` | `authenticated_scope9` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawAuthenticated9.lean:39` | `public_scope_master9` | F, SR, R15 | V-B | poolTryBorrowDataBytes |
| `AspisStateRawAuthenticated9.lean:67` | `equal_authenticated_withdrawals9` | F, SR, R15 | V-B | poolTryBorrowDataBytes |
| `AspisStateRawBorrowObstruction15.lean:18` | `root_borrow15` | SR, R15 | S-B, V-C1, V-CO | RootRows11, poolTryBorrowDataBytes |
| `AspisStateRawBorrowObstruction15.lean:31` | `borrow_rows_freeze15` | SR, R15 | S-D | poolTryBorrowDataBytes |
| `AspisStateRawBorrowObstruction15.lean:129` | `changed_read_excludes_rows15` | SR, R15 | S-D | poolTryBorrowDataBytes |
| `AspisStateRawBorrowObstruction15.lean:143` | `deposit_change_excludes_root_rows15` | SR, R15 | S-D | RootRows11 |
| `AspisStateRawBorrowObstruction15.lean:176` | `lane_0_to_1_stop15` | SR, R15 | S-D | RootRows11 |
| `AspisStateRawBounds6.lean:19` | `all_source_bounds6` | F, SR, R15 | S-B, V-C1, V-CO | copyOneState, ownerCopyState6, poolTryBorrowDataBytes |
| `AspisStateRawBounds6.lean:74` | `f3_same_frame6` | F, SR, R15 | S-B, V-C1, V-CO | copyOneState, ownerCopyState6, poolTryBorrowDataBytes |
| `AspisStateRawCheckpoint5.lean:15` | `checkpoint_length5` | F, SR, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisStateRawCheckpoint6.lean:16` | `checkpoint_length6` | F, SR, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisStateRawCheckpointJoin6.lean:32` | `checkpoint_computed_bounds6` | F, SR, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisStateRawCommitted11.lean:15` | `f8_from_domain11` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | Domain1, RootRows11 |
| `AspisStateRawCommitted11.lean:41` | `attempts_induction11` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | CommittedTrace13, RootRows11 |
| `AspisStateRawCpiShapes8.lean:142` | `deposit_shape8` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawCpiTerminal8.lean:48` | `terminal_scope8` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawDeposit6.lean:13` | `prepared_copy_length6` | F, SR, R15 | V-C1 | copyOneState |
| `AspisStateRawDepositJoin6.lean:32` | `deposit_computed_bounds6` | F, SR, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisStateRawDesign1.lean:92` | `solvency_from_domain1` | F, SR, R15 | V-B(term), V-C1(term) | Domain1 |
| `AspisStateRawFinal12.lean:27` | `primitives12` | F, SR, R15 | S-B, V-C1, V-CO | Primitives12, RootRows11 |
| `AspisStateRawFinal12.lean:43` | `publication12` | F, SR, R15 | S-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawFinal12.lean:67` | `state_solvency12` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | Domain1, RootRows11 |
| `AspisStateRawFinal12.lean:148` | `equal_marker12` | F, SR, R15 | V-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawFinal12.lean:177` | `no_double_spend_solvency12` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | Domain1, RootRows11 |
| `AspisStateRawInduction11.lean:62` | `root_interval11` | F, SR, R15 | S-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawInduction11.lean:84` | `roots_induction11` | F, SR, R15 | V-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawInduction11.lean:110` | `committed_induction11` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | CommittedTrace13, RootRows11 |
| `AspisStateRawInduction11.lean:151` | `f8_marker_safety11` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | CommittedTrace13, RootRows11 |
| `AspisStateRawInitialize6.lean:19` | `lane_retained6` | F, SR, R15 | V-CO | ownerCopyState6 |
| `AspisStateRawInitializeBounds6.lean:32` | `initialize_computed_bounds6` | F, SR, R15 | S-B, V-CO | ownerCopyState6, poolTryBorrowDataBytes |
| `AspisStateRawInitializeJoin6.lean:72` | `initialize_retained_copies6` | F, SR, R15 | V-CO | ownerCopyState6 |
| `AspisStateRawMarkerEndpoint8.lean:9` | `new_endpoint8` | F, SR, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisStateRawOccurrence4.lean:29` | `frame_reads4` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawOccurrence4.lean:91` | `f2_same_frame4` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawPdaCopy5.lean:27` | `pda_copy_endpoint5` | F, SR, R15 | V-C1 | copyOneState |
| `AspisStateRawPoolFields8.lean:15` | `all_source_scope8` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawPoolOld8.lean:9` | `old_same_frame8` | F, SR, R15 | S-B, V-C1, V-CO | copyOneState, ownerCopyState6, poolTryBorrowDataBytes |
| `AspisStateRawPoolScope8.lean:16` | `f5_same_frame8` | F, SR, R15 | S-B, V-C1, V-CO | copyOneState, ownerCopyState6, poolTryBorrowDataBytes |
| `AspisStateRawRetained6.lean:15` | `owner_copy_endpoint6` | F, SR, R15 | V-CO | ownerCopyState6 |
| `AspisStateRawScope9.lean:13` | `f6_same_frame9` | F, SR, R15 | S-B, V-C1, V-CO | copyOneState, ownerCopyState6, poolTryBorrowDataBytes |
| `AspisStateRawSequence11.lean:79` | `root_step11` | F, SR, R15 | S-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawSpendCommitted13.lean:13` | `f8_from_domain13` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | Domain1, RootRows11 |
| `AspisStateRawSpendCommitted13.lean:39` | `attempts_induction13` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | CommittedTrace13, RootRows11 |
| `AspisStateRawSpendFinal13.lean:17` | `primitives13` | F, SR, R15 | S-B, V-C1, V-CO | Primitives12, RootRows11 |
| `AspisStateRawSpendFinal13.lean:33` | `publication13` | F, SR, R15 | S-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawSpendFinal13.lean:57` | `state_solvency13` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | Domain1, RootRows11 |
| `AspisStateRawSpendFinal13.lean:100` | `equal_marker13` | F, SR, R15 | V-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawSpendFinal13.lean:129` | `no_double_spend_solvency13` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | Domain1, RootRows11 |
| `AspisStateRawSpendInduction13.lean:59` | `root_interval13` | F, SR, R15 | S-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawSpendInduction13.lean:81` | `roots_induction13` | F, SR, R15 | V-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawSpendInduction13.lean:107` | `committed_induction13` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | CommittedTrace13, RootRows11 |
| `AspisStateRawSpendInduction13.lean:148` | `f8_marker_safety13` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | CommittedTrace13, RootRows11 |
| `AspisStateRawSpendScope13.lean:11` | `f6_spend13` | F, SR, R15 | S-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawSpendSelection13.lean:13` | `spend_selection13` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawSpendSelection13.lean:45` | `equal_spends13` | F, SR, R15 | V-B | poolTryBorrowDataBytes |
| `AspisStateRawSpendStep13.lean:15` | `root_step13` | F, SR, R15 | S-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawTargetChecks7.lean:18` | `fresh_safe7` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawTargetChecks7.lean:30` | `zeroed_safe7` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawTargetChecks7.lean:81` | `validated_page_safe7` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawTargetMarker7.lean:14` | `planned_marker_safe_seeded7` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawTargetMarker7.lean:37` | `prepare_marker_safe_seeded7` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawTargetTerminal7.lean:13` | `terminal_targets7` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawTargets7.lean:15` | `all_source_targets7` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawTargets7.lean:36` | `f4_same_frame7` | F, SR, R15 | S-B, V-C1, V-CO | copyOneState, ownerCopyState6, poolTryBorrowDataBytes |
| `AspisStateRawWithdrawal9.lean:30` | `withdrawal_selection9` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawWithdrawal9.lean:65` | `equal_withdrawals9` | F, SR, R15 | V-B | poolTryBorrowDataBytes |
| `AspisStateRawWriteStage5.lean:86` | `checkpoint_stage5` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawWriteStage5.lean:112` | `deposit_stage5` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateTerminalBounds9.lean:102` | `terminal_computed_write_bounds9` | F, VC, VN, SR, P, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisStateTokenExtraction9.lean:36` | `read_token_not_marker9` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateTokenExtraction9.lean:138` | `deposit_plan_marker_frame9` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateTokenStage9.lean:77` | `deposit_root_writable_exclusion9` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateTokenStage9.lean:94` | `withdrawal_root_writable_exclusion9` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateWriteExclusion8.lean:13` | `checked_write_marker_frame8` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisVaultClosePrefix10.lean:266` | `committed_root_prefix10` | F, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultCommittedRoots13.lean:20` | `committed_roots13` | F, VC, VN, SR, P, R15 | V-B(term), V-C1(term) | Root13 |
| `AspisVaultCustodyExclusionGap11.lean:18` | `root13_body_unconstrained11` | F, VN, SR, P, R15 | S-D | Root13 |
| `AspisVaultCustodyExclusionGap11.lean:57` | `root13_insertion11` | F, VN, SR, P, R15 | S-D | Root13 |
| `AspisVaultCustodyExclusionGap11.lean:131` | `inserted_burn11` | F, VN, SR, P, R15 | S-D | Root13 |
| `AspisVaultCustodyExclusionGap11.lean:178` | `committed_trace_body_unconstrained11` | F, VN, SR, P, R15 | S-D | CommittedTrace13 |
| `AspisVaultOperationalBridgeStop12.lean:25` | `empty_nonPool_evidence12` | F, VN, SR, P, R15 | S-D | Root13 |
| `AspisVaultOperationalBridgeStop12.lean:59` | `no_operational_bridge12` | F, VN, SR, P, R15 | S-D | Root13 |
| `AspisVaultOperationalBridgeStop12.lean:76` | `selected_vault_counterexample12` | F, VN, SR, P, R15 | S-D | Root13 |
| `AspisVaultRootSequence13.lean:106` | `root_split13` | F, VC, VN, SR, P, R15 | S-B, V-C1(term) | Root13 |
| `AspisVaultSequenceSolvency17.lean:57` | `committed_sequence_conservation17` | F, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultSequenceSolvency17.lean:85` | `committed_sequence_solvency17` | F, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultTerminalConfig8.lean:14` | `terminal_cpi_prefix8` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisVaultTerminalConfig8.lean:76` | `terminal_configuration8` | F, VC, VN, SR, P, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisVaultTerminalPrefix8.lean:73` | `settlement_config8` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisVaultTerminalToken8.lean:158` | `physical_domain8` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisVaultTerminalWrite7.lean:43` | `terminal_write_suffix7` | F, VC, VN, SR, P, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisVaultTraceComplete6.lean:255` | `transaction_receipts6` | F, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultTransactionAccounting16.lean:124` | `root_accounting16` | F, VN, SR, P, R15 | S-B, V-C1(term) | Root13 |
| `AspisVaultTransactionAccounting16.lean:163` | `roots_accounting16` | F, VN, SR, P, R15 | V-B(term), V-C1(term) | Root13 |
| `AspisVaultTransactionAccounting16.lean:209` | `committed_transaction16` | F, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultTransactionAccounting16.lean:237` | `accounting_transactions16` | F, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultTransactionAccounting16.lean:260` | `per_committed_transaction16` | F, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultTransactionSequence13.lean:67` | `transactions_fold13` | F, VC, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultTransactionSequence13.lean:122` | `committed_sequence13` | F, VC, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultTransactionSequence13.lean:142` | `committed_sequence_initial_none13` | F, VC, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultWriteReduction7.lean:255` | `root_body_irrelevant7` | F, VN, SR, P, R15 | S-D | Root13 |

The same short theorem name can occur in different namespaces; the file and declaration line disambiguate it. V-C1(term) has the C1 condition only when the supplied Root13 evidence uses its terminal constructor. Index entries include contracts in conclusions for diagnostic completeness; S-D entries are not positive execution applicability claims.

