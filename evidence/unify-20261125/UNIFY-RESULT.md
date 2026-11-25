unified build: 3286 modules, 963 compiled, 3 failed, 2199 blocked; forks: 57; headline statements changed: UNMEASURED; headline axiom lists changed: UNMEASURED

Tool record, nothing proved. INCOMPLETE SNAPSHOT; 121 project modules remain pending. Headline AFTER currently measures 8/21 declarations; all other rows remain explicitly unmeasured. This snapshot does not state that headline statements or axiom lists are unchanged.

Source/evidence snapshot: `a975c77fd00f30209fdf460bb43ad4eac4fe0e12`. Branch: `codex/pv-unify-20261125`. Every accepted host receipt is committed separately in LEDGER.tsv before its ACK. The active controller and collector may advance the ledger beyond this snapshot; the committed ledger is authoritative. No unchanged compile is repeated. No source repair has yet been accepted. Exploratory budget: 9/400, counting the two-line probe and object-reader runs conservatively; unchanged closure-source compiles are excluded.

The 54 static fork-candidate modules have 310 differing declaration/command rows. Observed compile-failure findings are included in the same consolidated table and the list below. Both source texts and environment bindings are in the single consolidated FORKS.tsv; UNIFY-DIFF.tsv contains each complete source diff and classification. These candidates are distinct from observed compile failures. The two privacy manifests yield 141 differing shared modules, one more than the brief's 140 (163 source comparisons: 74 declaration differences, 47 import-only, 40 proof-only, 2 comment/option-only).

| Fork or candidate module | Declaration or command |
|---|---|
| AspisFormal.CircleFibreRoots | P |
| AspisRowStarts | ite_le, row_weight, rows_weight, sampler_weight, verifierCharge_eq, verifier_weight, weight_le_zero_of_count |
| AspisRowStarts40 | <commands> |
| AspisRows40FinalStarts | <commands> |
| AspisRows40Starts | <commands> |
| BinHonestQueryBudget | recorded_starts, verifier_starts |
| D0InstanceAdmission | fields_to_instance, valid_payload_injective |
| D0ScheduleAdmission | accepted_canon_prover_valid, arbitrary_prover_reduction, enrich_valid |
| Frozen2StartChargeCompletion | hit_in_prefix, prefix_chain_read, protocol_rounds |
| Frozen2StartChargePrefix | chronological_prefix, first_start_before_terminal, recovered, recovered_eval, same_transcript, transcript_start_prover_or_followed, transcript_start_read |
| OracleDecisionPrereqStarts | arbitrary_frame_can_start, leaf_not_initial, node_not_initial, not_initial_of_head |
| OraclePortActualAcceptanceC6 | accepted_checks, maps_eq_builder, middle_root |
| OraclePortCandidateChecksC4 | accepted_checks, candidate_checks, restore_late |
| OraclePortDataChoiceDraft | accepted_data_unique, compiled_fields_ignore_data, fields_allow_rejected_data, r16_allows_bad_writer, r16_does_not_determine_typed_acceptance |
| OraclePortExperiment | log_length, pure_original, pure_recorded |
| OraclePortFrozen2Reached | accepted, consistent, decision, decision_read, distinct_bound, frame_read, run, slots_read, terminal |
| OraclePortFrozen2Roots | erased_index, frames, targets |
| OraclePortFrozenOrderChecks | accepted_checks, maps |
| OraclePortFrozenOrderDecision | accepted, admitted |
| OraclePortReachedRootsC6 | erased_index, targets |
| OraclePortReachedRunC6 | distinct_bound, frame_read |
| OraclePortRuntimeBindingC7 | ExecutionJoin, annotatedWith_eq, failure_nonnegative, transport |
| OraclePortSelectedConsumerC6 | ofLiteral, toLiteral, toLiteral_nonempty |
| OraclePortShortCircuitDecision | decision_accepted_eq, decision_prefix, decision_verdict, outerDecision, outer_budget |
| OraclePortStoredAdmissionC4 | accepted_guard, accepted_instance, admitted, fields_to_instance |
| OraclePortStoredProjectionC4 | frame_eq, original_view, project_eval, recorded_view |
| OraclePortStoredReductionC7 | annotated_fixed, annotated_selected, original_fixed, pairProver_eval |
| ProverAspis.Funs | <module compile> |
| PublicCodecAgreement | AspisR1.PublicCodecAgreement.encode_toPublic_eq_wire_encode, AspisR1.PublicCodecAgreement.toPublic_wireOK, AspisR1.PublicCodecAgreement.u64_emit_eq_index_encode, encode_exists_iff, encode_none_iff, toPublic_wireOK, zero_withdrawal_checked_reject |
| PublicOptionShape | bindingLengths, bindingLengthsCheck, bindingLengthsCheck_eq_true_iff, canonical, canonical_bindingLengths, check, private_transfer_destination, private_transfer_updated_canonical, withdrawal_destination, withdrawal_updated_canonical |
| PublicRawAmountGuardAgreement | decoded_of_guarded_core_success |
| PublicRawCore | Bytes32, Common, afterBytes, bindingBytes |
| PublicRawCoreAgreement | fromCoreCommon, toCoreCommon |
| R0P.CircleSampler | embedCirclePoint |
| R0P.Core | Public |
| R15WriterModel | acceptance_alone_obstruction, mismatched_no_match |
| R16CanonReduction | no_total_valid_lift, original_canon |
| R16DecisionErasure | acceptance_retag, accepted_without_instance |
| R19BudgetOriginalReads | original_reads, prefix_queries |
| R1Line18Geometry | storedLine18_child_slot |
| R1PublicByteCodec | Bytes32, Fields, WireOK, WirePublic, all_map_val, bytes32Codec, decodeBytes32, destOf, destOf_map_val, encode, fieldsCodec, fromFields, map_val_destOf, publicFieldsEquiv, toFields |
| R1PublicByteCodecLaws | bytes32_lawful, bytes32_of_decode, decodeBytes32_encode, encode_success_wireOK, encode_unique, wireOK_of_canonical |
| R1PublicCodecAgreement | decode_eq_parsePublic, encode_eq_some_iff_parsePublic, encode_exists_iff, encode_none_iff, encode_toPublic_eq_wire_encode, parsePublic_eq_some_iff, parsePublic_of_decode, toPublic_wireOK, zero_withdrawal_checked_reject, zero_withdrawal_raw_decode |
| R1PublicSourceBoundary | decode_of_source_success, decoded_of_source_success, decoded_of_validated_source_success |
| R1PublicSourceRaw | Common, DestinationShape, afterBytes, mapCommon, rawCommon |
| R1PublicSourceRawMap | decode_of_serialize, mapPublic_canonical, mapped_canonical |
| R1PublicSourceRawSuccess | afterBytes_success, decode_of_serialize, digestBytes_success, digests_success, fields_success, frontierBytes_success, header_success, serialize_success_canonical, toWire_of_serialize |
| R1SelectedTranscriptParams | <commands> |
| R1SemanticPublicByteBinding | parsed_length |
| R1SemanticPublicCodecComplete | parsed_init_fits, parsed_init_frame_length, parsed_length_bound |
| R1SemanticPublicWire | Bytes32, Common, afterBytes, bindingBytes, decodeAfter, decodeBytes32, decodeBytes32_encodeBytes32, encodeBytes32, encodeBytes32_length, encodeBytes32_of_decodeBytes32, encodeDestination, readBytes32, readDestination, toPublic, toPublic_binding, toPublic_index_bound |
| R1SemanticPublicWireInjective | common_eq_of_public |
| R1SemanticPublicWireRoundTrip | afterBytes_length, encodeDestination_length, encode_length, encode_length_canonical, parsePublic_encode, readBytes32_append, readDestination_append |
| R1SemanticPublicWireSound | readDestination_sound |
| R1SpendDataMap | mapPublic, mapPublic_binding |
| R1VerifierCallBudget | distinctFirstReads_of_totalCalls, immutablePdaBudget, pdaSearchBudget, pdaTrialBudget, stage2Budget, stage2Budget_value, stage2V1Budget, stage2V1Budget_value, v1PdaBudget, verifierBudget_value |
| TraceReadDecomposeP | semanticPublic / R0P.Public |

The required first compile, UnifyProbe (`import Aeneas`, `import Mathlib`), exited 134 with a Lean interpreter memory_exception: 9.17 s, peak RSS 6,559,040 KiB, zero swaps, MemoryHigh 5G / MemoryMax 6G / MemorySwapMax 0 and Lean -M5000. FAILURES.tsv records the diagnostic. It is retained and isolated; no unchanged retry and no cap increase. The independent selected closure continues. The probe is not a selected project module, so it is not included in the first-line project failure count.

The selected emission ProverAspis.Funs failed at closure-00175: exit 134, 129.95 s, RSS 5,122,680 KiB, swap 0; interpreter memory_exception at Lean -M5000. Its historical code receipt repair000004 accepted identical source bytes with -M5500 under the same 5G/6G scope. This runner difference prevents attributing the failure to source selection or x20. No unchanged retry has run; an explicit matched-runner ruling is pending. The authorized independent closure continues. The table records the old receipt and new diagnostic. All six code headlines depend on the failed emission. The seven composition and eight specification headlines are independent of it.

The shared R1Line18Geometry also failed: closure-00402, exit 1, 24.07 s, RSS 5,120,880 KiB, swap 0. The diagnostic is (kernel) excessive memory consumption at storedLine18_child_slot (line 85, a fin_cases/simp dispatch over four slots of a Fin 65536-indexed stored line). Its identical bytes passed old code receipt repair001236 at -M5500 in the same 5G/6G systemd scope. The module is immutable here; source selection, dependency order, staged paths and referenced-library order were checked. No retry ran. This failure also blocks all seven composition headlines. The matched-runner ruling now covers both failed modules; it remains pending. All eight specification headlines are independent of these two failures. Future unattempted project targets use the historical code runner's -M5500 within the unchanged systemd caps; already accepted or failed unchanged compiles are not repeated.

TraceReadDecomposeP has an actual source-interface failure: closure-01136 reports fields missing in semanticPublic, a concrete R0P.Public ℚ definition. The selected shared R0P.Core.Public adds pool, deploymentDomain and destination. FORKS.tsv records both structure texts, the existing constructor and the diagnostic. Filling those data fields changes an ordinary definition body, outside the authorized proof/import/subsingleton-instance repairs. Its sole direct importer TraceLocalP uses its definitions in declaration headers and bodies, so the import cannot simply be dropped. No fixture value or statement is changed; no retry ran. This needs a lead ruling on extending the fixture or supplying a revised module.

Repairs: UNIFY-REPAIRS.tsv is the consolidated repairs table; it currently has no data rows. No premise or row was authored by a source repair in this pass. SELECTION-UPDATES.tsv currently has no landing-change rows. Any later accepted privacy-only source repair must update both tables with its committed source hash; shared sources are never edited.

Dropped: DecoderQueryAccounting and AeneasFromResidualCompat are both absent from the selected import closure. None of the four DecoderQueryAccounting-only names occurs in the hash-checked selected sources (RESTRICTIONS.tsv). DROPPED.tsv records all 80 unreached selection modules (74 privacy-only, 6 shared). No shim or replacement query-accounting module was added.

Codec overlap follow-up is settled by the pinned compiler's --deps --deps-json mode, covering all 3,114 historical code sources and all 3,286 selected sources with checked hashes. CODEC-DEPENDENCIES.tsv retains the portable direct-import records; CODEC-IMPORTS.tsv gives each complete root result and both chains. Historical code roots ValidJoin49ay and ComposeDegree42 reach both PublicCodecAgreement and R1PublicCodecAgreement. The other four historical code roots reach neither. In the unified graph, those same two code roots and all seven composition roots reach both; the other four code roots and every specification root reach neither. Both modules stay selected, so neither drops out. Reported codec chains contain no unexported intermediate edge. The dependency queries do not elaborate any project module and do not retry the failed emission.

Per the lead instruction, the three shared public names u64_emit_eq_index_encode, encode_toPublic_eq_wire_encode and toPublic_wireOK are recorded as duplicate-declaration forks with both complete selected source texts in FORKS.tsv; CODEC-IMPORTS.tsv supplies the chains. The first two were also present in the historical code pair; toPublic_wireOK is in both selected copies. No name is changed. Actual .olean data for both selected codec modules records matching types, level parameters and theorem-group all metadata for all three names (CODEC-DECLARATIONS.tsv). This meets the pinned Lean importer's subsumesInfo theorem-duplicate guard, which permits matching theorems rather than rejecting every duplicate name; it explains why a successful joint import is possible. CODEC-OBJECT-CHECK.tsv compares 314 available project objects against the compiler dependency output: every direct-import name list matches. The historical code rebuild's removed fresh objects were not rebuilt.

BEFORE: HEADLINES-BEFORE.tsv records all 21 full source declaration headers, source files/commits/hashes and historical axiom lists. ROOTS.tsv gives each environment/headline binding. AFTER currently measures 8/21 declarations; remaining audits are pending; tools/after.py will extract actual #check and #print axioms output and report source-hash, header and axiom-list differences, including rendering-only changes. The committed UnifyHeadlineAudit also traverses every headline's type/proof constant closure to reject I2.StdVecReserveRows72Success. The source-token scan has zero active sorry/native_decide hits; historical rejected-row definitions/hypotheses and rejection checks are recorded in RESTRICTIONS.tsv and are not accepted as a headline dependency audit.

BUILD.md records all roots, the ordered LEAN_PATH, pins and staging/launch commands. Source and object hashes for x20 Discriminant and the Mathlib manifest are in LIBRARY.tsv. STAGING-CHECK.tsv records a git-snapshot-only preflight of all 3,286 selected source hashes: no missing source or selection fallback. Only toolchain/Mathlib/Aeneas objects are referenced; all project objects are fresh from this job and retained. No upstream library was compiled.

Resources in recorded target processes so far: peak RSS 6,559,040 KiB (5,122,680 KiB among project targets), swap 0, sum of target wall times 3979.801 s. Controller elapsed wall time is pending until its DONE/SUMMARY markers. Per-target scope caps and exact normalized commands, source revisions and source SHA-256 values are in LEDGER.tsv. The initial read-only host-path/disk check did not capture wall/RSS; BUILD.md records that limitation. No raw host log is committed.

Continuation: the retained lane is OFFLOADS/codex-pv-unify-20261125. Check for an existing local tools/collect.py process and the host controller before starting anything. The detached controller waits after each target for a committed ACK. Continue a stopped collector with `python3 evidence/unify-20261125/tools/collect.py BUILD_USER@BUILD_HOST`; never start a duplicate. `/tmp/pv-unify-collector-stop` is a local graceful-stop sentinel: if present, remove it only when deliberately resuming collection. Do not signal-stop the collector during a git child operation. The collector waits for index locks without deleting them and checks HEAD before ACK.

Remaining steps: finish the closure walk; process permitted privacy-only repairs and actual shared/changed-declaration forks without repeating unchanged failures; audit each independently available headline even if another is blocked; write AFTER and comparison tables; run the mandated closure-check.py on the final commit for every root; finish the final result and mirror it. A matched-runner ruling is required for the two recorded unchanged memory failures; neither retry is authorized or run. A failed module does not end independent work. No push, stash, history rewrite, wallet cleanup, upstream rebuild or unrelated worktree edit has occurred.
