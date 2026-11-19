Consumer: Layer 2, through `deposit_layer2_plug11`. Answer (3): the statement-level plugs compile for one withdrawal and for deposit then withdrawal, with a strictly positive withdrawal debit. **The withdrawal joint satisfier is incomplete; its whole-handler vacuity question is not decided.** The exact unmet antecedent and first environment frontier are recorded below. The metas-based deposit correction, its theorem, consumer and joint witness are complete relative to the retained boundary.

# Round 18 — metas correction and withdrawal statement consumer

19 November 2026. Status: target not yet established.

The deliverable is statement-level. `WithdrawLayer1Statement18` is a proposition, not a proved Layer 1 theorem. No withdrawal clause is proved. The permitted incomplete-(c) outcome is used explicitly: the terminal-handler success member has not been met on one common constructed tuple. This is an open source-composition obligation, not a proof of impossibility or a refutation of withdrawal.

[Exact sources and full statements](BORROW-FIX-ROUND18-20261118-evidence/STATEMENTS.md), [short compile receipts](BORROW-FIX-ROUND18-20261118-evidence/COMPILES.json), [axiom audit](BORROW-FIX-ROUND18-20261118-evidence/AXIOMS.md), [observation frontier](BORROW-FIX-ROUND18-20261118-evidence/EXTERNAL-SITES.md).

## Vacuity finding first

The initial pure request target `WithdrawalRequestGoal18` omitted the anchor-sequence capacity. `BadAnchorPublic18` has anchor sequence 1048577, otherwise nonzero bindings, canonical zero digests and amount one. `bad_anchor_domain18` proves its membership in that initial domain; `bad_anchor_rejects18` proves the actual validator returns `InvalidAnchorSequence`; `request_domain_counterexample18` refutes the target under its exact slice-comparison row. The separately named `WithdrawalRequestBoundedGoal18` adds `anchor_sequence ≤ 1048576`. The original target remains unchanged and is not used as a hypothesis. This is a target-domain finding, not a code defect. Work continued through all remaining items.

The initial `NextLaneGoal18` also reaches opaque Option-U64 equality. It is not a closed arithmetic target and is not used. `NextLaneRowGoal18` makes `poolOptionU64Eq18` explicit under CoreOptionResultCombinators. This is a dependency correction, not a compiled refutation of the emitted function. Its exact return proposition is not silently inferred from an arbitrary projection-only row.

`finite_read_tables18` establishes independent functionality for every supplied-role borrow, dereference, own-cell and clone table, including any repeated index list, under distinct keys, data handles and Ref guards. It assumes no observation equations. Its supplied-handle conditions are the same sufficient candidate-B shape used in the deposit witness. This partial check does not prove compatibility of the full registry/PDA/SHA/return-data assignments. Source inspection finds no repeated vault borrow after the debit: validation parses the returned copies. Lane/page/marker length reads precede all writes and reuse old images. Neither full consistency nor a whole-handler contradiction is established.

The exact unmet member is:

```lean
pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) data slot rent runtime =
  .ok (.Ok (),runtimeOut)
```

The first unjoined environment boundary is `CheckpointBoundary18 pool a c`: the actual retained-checkpoint helper must decode one 192-byte image whose master/deployment/anchor bindings agree with this SAME request and entry tuple, and whose stored-bump CREATE returns account 1. No completed common-input checkpoint codec/SDK construction or subsequent registry/proof-transport composition is available in this round. `withdraw_load_requires_checkpoint18` proves every successful load reaches that helper, and `checkpoint_requires_read18` extracts its necessary SDK borrow/read. `handler_from_stages18` proves the exact sequencing implication from load, preparation, verification, settlement, writes and final set-return success; those precursor successes remain local premises, not new trust rows. A conditional sequencing theorem is not a satisfier.

Thus (b) is compiled and (c)'s unfulfilled hypothesis is identified with its source site and sufficient precursor list. No full or except-handler withdrawal witness is claimed. The deposit witness is not relabelled a withdrawal witness.

## Emitted debit census and selected domain

At the installed emission, `processor.dispatch_pool_instruction_v1` (Funs:29667) dispatches only initialization, checkpoint, deposit and terminal. Initialization can initialize the vault; checkpoint does not issue a Token payout; deposit's sole TransferChecked destination is the canonical vault. The only emitted vault-source transfer is the Withdrawal branch of `pair_forest.process_pair_forest_terminal_v1` (Funs:27206), through `plan_terminal_withdrawal_v1` (26814) and `settle_terminal_withdrawal_v1` (25692). The terminal PrivateTransfer branch returns `none` from the withdrawal planner and makes no Token payout. Genesis/SamePage/Rollover and the two marker-preparation branches are layout/preparation variants of that withdrawal route. No separate legacy withdrawal handler is present in this emission. These are source-inspection findings, not a formal whole-dispatch completeness theorem.

The wallet builder `build_pair_forest_terminal_instruction_v1_4k_v2` at pin `25693841f3e`, in `crates/aspis-pool-wallet-v1/src/lane_forest_transaction_v1.rs:397`, builds this ASQ8 withdrawal route and appends exactly the five custody roles. This is why that handler is selected: it is the wallet's implemented payout route; no usage telemetry is asserted. SamePage is the ordinary positive-index non-rollover layout (255 positions per 256-index page). The statement additionally selects an already allocated Pool-owned zero marker and a verifier invocation with no descendant CPI. Those are explicit narrower domains; the wallet normally prepares a fresh marker. Fresh-marker creation and verifier-subtree variants are not covered by this statement. No claim that the chosen marker branch dominates wallet traffic is made.

`Entry18` has 17 accounts, including the split verifier checkpoint. Roles and all observed call families are in EXTERNAL-SITES.md. `Body18` identifies a readonly verifier call, one signed Token call, then four direct writes in source order: lane image, page root, page filled count, marker. The source guard `SourceSites18` selects the SamePage layout, unchanged runtime during existing-marker preparation, and its actual dispatch/verified/withdrawal-plan/append values. The guard asserts no stage exists; existence is part of the unproved statement conclusion and the outstanding satisfier work.

## Installed metas correction

The round-17 installed clause used keys absent from the infos slice. The runtime gives the callee the instruction's metas; infos may contain extras. Absent-from-infos is sound only with a separate successful-call meta-containment fact. The installed form now uses **absence from metas**, closer to the runtime. The round-17 files stay unchanged.

`RuntimeCpi.unpassedAccountsAt18` is the Prop-valued contract at one reached call:

```lean
ReachedCall calls n ix infos child →
∀ key, (∀ m ∈ ix.accounts.val, m.pubkey ≠ key) → child.post key = child.pre key
```

It is the adopted RuntimeCpi R:131 clause, “a CPI changes no account it is not passed as writable (read-only and unpassed accounts are untouched)”. No alternative physical pre/post is universally varied. `transfer_metas18` derives the four actual TransferChecked metas from the defined instruction result. `lane_page_unpassed17m` proves absence of lane/page from those metas, using the unchanged eight-key domain and the source-determined TransferChecked equation supplied by `transferChecked16`.

`write_physical_admission17m` reuses the successful source bounds, carried/entry length linkage and symbolic splice-length argument, transports lane/page through the metas frame, and derives all three `WritePhysicalAdmission16` guard triples. `deposit_layer1_17m : Statement17m` preserves the entire previous conclusion and replaces only TokenFrame17 with TokenFrame17m. `deposit_layer2_plug17m` consumes the corrected proposition. `relative_whole_and_consistent17m` preserves the round-15 independently checked observation set and additionally returns the exact original antecedent, metas frame **and derived WritePhysicalAdmission16** on the same physical trace. Candidate A key-byte totality, candidate B supplied-handle/guard injectivity, the unchanged domains, carried/clone rows and conditional Obs14 remain exactly explicit. No new SDK observation is added.

The withdrawal also uses the metas form once at its Token call. Its verifier call needs the adopted readonly-account projection: `readonlyAccountsAt18` fixes any key having no writable meta. The emitted verifier instruction has seven readonly metas. This occurrence contract is distinct from a whole-handler outcome; it carries no vault frame or amount equation as a premise.

## WithdrawLayer1Statement18: every hypothesis and row

The exact definition is in `AspisWithdrawLayer1Statement18.lean`; the full expansion is in STATEMENTS.md. AD means argument-determined, ED environment-dependent, RT runtime/translation identification or explicit caller domain. Each ED row is used once for this invocation or once at its named occurrence.

| Antecedent member | Class and adopted text / justification |
|---|---|
| Fixed10: poolPubkeyEq, poolPubkeyBytes, poolAsRef10 | AD SdkTypeModels: “Pubkey ... with their clone/eq/as_ref/create_program_address/new_from_array/to_bytes methods, are faithful models of the pinned crates”. Exact inherited predicates; arbitrary-key byte-return totality is not inserted. |
| Fixed10: poolAccountMeta | AD SdkInstructionBuilders: “new(pubkey,is_signer) sets writable=true; new_readonly sets writable=false”. |
| Fixed10: poolSliceArrayEq, poolSliceArrayNe | AD CoreArraySliceOps: “are the Rust core semantics at the same toolchain, for the instantiations used”. |
| Fixed10: poolIsOkAnd, poolResultOk, poolDeposit10 | AD CoreOptionResultCombinators: “are the Rust core/alloc semantics of those items at the extraction toolchain”; closure/Default outcomes remain explicit. |
| Fixed10: poolFind10 | AD SdkAddressDerivation: “compute the address as SHA-256 of the stated bytes, with the off-curve rule”; successful find/create projection only. |
| Fixed10: poolChunks10 | AD CoreSliceIteratorModel: “behave as the pinned Rust core library”; inherited successful U8 projection, no iterator totality added. |
| entryIx.data = data; tag byte 5 equals 2 | RT argument identity and explicit Withdrawal wire domain, join 4(c): “the emitted entry function applied to e's program id, accounts and instruction data returns what e returned”. |
| Pool/Token distinct; verifier distinct from both; 17 distinct keys | Explicit program and no-alias domain. |
| lane/page/marker Pool owners; SamePageEntry10 at lane 2; 208 zero marker bytes | Explicit entry/branch domain, linked to physical entry by the adopted entry rows. Existing-marker and no-descendant-verifier branches are expressly selected. |
| NonNative3 at vault 12 | SPL-LEGACY-EXEC21 domain: “existing, initialized, non-native token account”. |
| PoolBorrowCarried cells | ED S2TrustedSdkBorrow: “data-borrow and RefCell guard semantics”; successful dereference reads its own carried cell. |
| EntryData, EntryLamports, EntryOwner on Entry18 | RT adopted entry projections: “the data the program sees is that account's actual data at that moment”; “the same, for the account's lamport balance”; owner field is “that account's actual owner”. |
| poolAccountInfoClone; ReadMetadata10 | ED S2: “AccountInfo::clone is an Rc clone sharing the borrow cells”; accessors “return the value, or abort the instruction”. |
| AtSuccessfulSites18: exact body, endpoints and signer list | RT join 4(c,d): “the calls and writes it makes are e's, in e's order”; the pre/post states are the actual occurrence's. The no-descendant verifier call shape is explicit, not inferred for arbitrary selected programs. |
| its verifier readonly row and Token unpassed row | ED RuntimeCpi R:131 quoted above, one occurrence of each projection at the actual call. |
| its signed copyTwoDataAt | ED RuntimeCpi + S2: “then copies out by value the owner, lamports and data ... by index”; “post-state ... against that pre-state”. Adapter is the actual emitted signed external, indices 0/2 and actual ordered PDA seeds. |
| its amountEffectAt | ED SPL-LEGACY-EXEC21: “subtracts the encoded amount from source and adds it to destination, with checked arithmetic”. One Token pre/post pair. |
| its four WriteAt10 occurrences | ED AccountWriteBoundary: “old data with the stated bytes at the stated offset”; every other field/account unchanged; explicit ordered-range, payload-length and physical-fit guards remain. |
| Token id equation | AD SdkConstant: “constants by value, checked by hash”. |
| ReachedInvocation; stackHeightAt; transaction height; accepted depth comparison | RT exact invocation; ED RuntimeStackHeight “invocation depth”; AD constant “TRANSACTION_LEVEL_STACK_HEIGHT = 1”; RT passed dispatcher check, never a rejection inference from the handler. |
| AllCallsSucceeded | RT RuntimeErrorAborts: “when a program that was called fails, the whole transaction fails”, owner item 9. |
| successful emitted terminal-handler equation | Source observation, join 4(c). This is the exact unmet joint-satisfier member. |

The conclusion is unchanged `LocalPhysical10` at vault 12: RootSuccess, Endpoints4, Frames4, Nested4, TokenEffects4, Scope4, plus depth one. It also returns the source snapshots, Withdrawal public value, the complete TransferChecked instruction (vault source, mint, destination, authority, amount, decimals), positive debit equal to the public amount, decoded receipt and scoped receipt list, master bytes and the exact vault/authority CREATE equations. `SignedSeeds18` defines the actual ordered signer seeds used by the signed-copy occurrence. The authority bump is plan.authority_bump. Withdrawal uses stored bump hints; no canonical-FIND conclusion is asserted from CREATE success. The model's selected vault key and receipt accounting are unchanged.

## Consumer plugs and positive debit

`withdraw_layer2_with_debit18` takes Statement18 AS A HYPOTHESIS, its antecedent and named transaction facts. It returns PhysicalTransaction, layer2_proved7's inequality for `[t]`, and a positive amount equal to this transaction's decoded vault debit. `deposit_then_withdraw_proved_consumer18` uses the proved Statement17m for the first transaction and Statement18 as hypothesis for the second, sharing only the selected vault key and physical endpoint threading. It concludes both PhysicalTransactions, the original Layer 2 inequality for `[deposit,withdrawal]`, and the same strictly positive second debit. No withdrawal Layer 1 clause is assumed separately or proved here.

Additional premises are exactly the round-11 transaction assembly class: System distinct from Token; RUNTIME_CUSTODY21 preprocess13; committed=true; complete root enumeration; sole root; Thread21; scoped-receipt assembly; full-tree PoolCalls11=1. Quotes: “Full transaction endpoints also contain fee effects”; “No other account changes, and no account changes owner”; “the ordered instruction/CPI/write trace is complete and faithful”. Each transaction has one root. The sequence adds vault-key equality and second.before=first.after. These are RT/domain facts, not environment-dependent external functions. Per-entry cells and runtime values remain explicit; the theorem does not assert a joint two-transaction satisfier or reuse one changed immutable handle without a freshness condition.

## Computation inventory and evidence

| Exact target | Opaque functions reached / status |
|---|---|
| WithdrawalRequestBoundedGoal18 | Slice-array ne only; explicit CoreArraySliceOps row; open positive encoder/decoder target. Initial wider target refuted. Existing request inverse reused on successful encoder images by request_roundtrip_on_image18. |
| HintSplitGoal18 | None; open plain request-plus-four-hints split target. |
| CheckpointCodecGoal18 | Slice-array ne only; explicit row; open positive 192-byte encoder/decoder target. |
| TerminalResultCodecGoal18 | Slice-array ne only; explicit row; open inverse of the 792-byte encoder on its successful image. |
| MarkerEncodingGoal18 | None; open encoder success from its plain emitted validator precursor. |
| MarkerPackGoal18 | None; open seed packing and ASCII bound. SHA, UTF8 and create_with_seed are separate environment observations. |
| NextLaneRowGoal18 | Option-U64 eq only; explicit HM-C proposition; open increment/frontier update. Initial no-row target is not retained. |
| ResultEncodingGoal18 | None; open result encoder success from its plain emitted validator precursor. |
| AuthenticatedLaneEncodingGoal18 | None; open 768-byte encoder success on explicit lane/master/index/canonicality domain. |

The available round-15 Closed14 computations, POOL-HASH fixed-table/coherent append results and corrected request domain are reused, not re-proved. They are not represented as a complete withdrawal computation package. CheckpointBoundary18, token/mint parsing, registry authentication, proof transport and authenticated-result/key validation are SDK-bearing and excluded from closed arithmetic. Their exact opaque declarations are printed in COMPILES.json and mapped in AXIOMS.md.

All 16 new Lean files have exact-source clean X21 receipts; 26 theorem declarations and 39 declaration axiom outputs are recorded. Final focused results:

| Module | Attempt | Exit | Wall | Peak RSS KiB |
|---|---|---:|---:|---:|
| AspisDepositAdmission18.lean | BFIX18-metas-admission-03 | 0 | 0:01.86 | 4636244 |
| AspisDepositCpiFrame18.lean | BFIX18-metas-frame-03 | 0 | 0:01.59 | 4619628 |
| AspisDepositLayer1Statement17m.lean | BFIX18-deposit-layer1-02 | 0 | 0:01.61 | 4610804 |
| AspisDepositRelativeWitness18.lean | BFIX18-deposit-joint-06 | 0 | 0:01.61 | 4745524 |
| AspisDepositWitnessFrame18.lean | BFIX18-deposit-witness-frame-01 | 0 | 0:01.53 | 4613552 |
| AspisWithdrawComputationCorrection18.lean | BFIX18-computation-correction-03 | 0 | 0:01.89 | 4749856 |
| AspisWithdrawComputationGoals18.lean | BFIX18-computation-goals-01 | 0 | 0:01.65 | 4739892 |
| AspisWithdrawConsumer18.lean | BFIX18-consumer-01 | 0 | 0:01.60 | 4613812 |
| AspisWithdrawEncodingGoals18.lean | BFIX18-encoding-goals-01 | 0 | 0:01.55 | 4730668 |
| AspisWithdrawLayer1Statement18.lean | BFIX18-withdraw-statement-01 | 0 | 0:01.82 | 4630624 |
| AspisWithdrawLayer2Plug18.lean | BFIX18-withdraw-plug-01 | 0 | 0:01.64 | 4624124 |
| AspisWithdrawSequencePlug18.lean | BFIX18-sequence-plug-02 | 0 | 0:01.79 | 4629644 |
| AspisWithdrawVacuityFrontier18.lean | BFIX18-vacuity-frontier-03 | 0 | 0:02.43 | 4767548 |
| CoreOptionResultCombinators_poolOptionU64Eq18.lean | BFIX18-option-row-01 | 0 | 0:00.91 | 2679164 |
| RuntimeCpi_readonlyAccountsAt18.lean | BFIX18-readonly-row-01 | 0 | 0:01.44 | 4552572 |
| RuntimeCpi_unpassedAccountsAt18.lean | BFIX18-metas-row-02 | 0 | 0:01.42 | 4552628 |

All swaps are zero. Every compile checked HOLD absent, used the reused runner and a fresh attempt, and ran alone in an 8 GiB capped slot with MemoryHigh 6 GiB and MemorySwapMax zero. No cap was raised, no memory kill or reboot interruption occurred, and no unchanged successful compile was repeated. Local failures were parser, import, binder inference, namespace or focused rewriting/elaboration issues. The only dependent launch without its object was repaired after that predecessor became available. No failed compile is classified as a mathematical counterexample. The request-domain finding has its own compiled positive rejection proof.

X21, pin 25693841f3e. Rechecked Pool Funs/Types SHA256: `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` / `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`. The [ordered path list](BORROW-FIX-ROUND18-20261118-evidence/LEAN-PATH.txt) preserves the lane overlay first, then read-only POOL-HASH, state-rekey, rekey, vault, vcons, sraw and X21 roots. Its SHA256 is `3b1232a43217f861bf52ed1f6cc12444f706e18351ef93b189cc2212480f083a`; the committed X21 joint list is `f622813c50e1b0cbf0055854cd0ef93a2f3619084e0254638e54e0672a905a5d`. No object tree was copied or rebuilt. Raw logs remain under the lane's `receipts/BFIX18-.../` on the build host.

Reused receipts: round 17's source bounds; round 16's transfer/source/physical clauses under admission; round 15's joint deposit witness; rounds 10–14's images, source stages and finite checks; POOL-HASH rounds 1–3; BFIX7-proof-03 for layer2_proved7. See their accepted COMPILES.json ledgers. A final lead merge c1dfc8c8623 brought only unrelated RR files and left this dependency closure unchanged. Mac free space was checked before every commit and merge and remained above 160 GiB. No wallet, key, balance or authority operation occurred. All proof/evidence files are new; the expressly requested Round 18 append is the sole older lane-record change.

The required AGENTS.md, lead reviews 10–17, records and Lean files 10–14, all three POOL-HASH lead reviews and round-3 record, and round-12 EXTERNAL-SITES.md were read. No Rust, emitted source, model or Aeneas library was changed. No package build, full replay, arithmetic release gate or unrelated regression ran.

Out of scope: other execution kinds, including fresh page/rollover and marker-creation/verifier-subtree variants; P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments; installing the corrected failed-transaction relation. No suspension is lifted. A complete withdrawal Layer 1 theorem plus its joint satisfier still requires lead review; candidate A/B and actual deployed observation identification remain as previously recorded.

Next deliverable: construct the one common withdrawal request/checkpoint/lane tuple and full finite observation check, join the six sufficient handler precursors, then prove Statement18's clauses in the next clause round. The current statement-level Layer 2 plugs are already available for that theorem.

Status: target not yet established.

landing check exits 0.
