Consumer: Layer 2, through `deposit_layer2_plug11`; the corrected statement is consumed by `deposit_layer2_plug16`.
Answer (3): handler success holds relative to the retained rows and Obs, and Obs is consistent.

# Round 16 — deposit Layer 1 clauses and the physical write-admission finding

19 November 2026. Status: target not yet established.

All requested clauses were reached. Every shared source value and five of the six physical clauses are proved from the **same unchanged antecedent**. `Frames4` is false from that antecedent. Its corrected theorem takes the separately named `WritePhysicalAdmission16` numeric-guard premise. The unchanged round-10 proposition is retained; `Statement16` explicitly adds that premise and keeps the entire original conclusion. Its proof and corrected Layer 2 plug compile. No suspension is lifted.

## Clause results

Every theorem below takes `h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n`. `Antecedent16` is exactly the 23 original hypotheses, in order, conjoined instead of curried; it contains no conclusion clause. All seven operand projections return `SourceSites10` for the same source-determined plan. `shared16` joins the values, instruction, receipts and PDA into one witness. The [exact sources and full statements](BORROW-FIX-ROUND16-20261118-evidence/STATEMENTS.md) include every parameter, local variable declaration, definition and theorem location.

| Clause, in requested order | Result | Separate theorem and compiled module |
|---|---|---|
| depth = 1 | Proved | [`depth16`](../lean/refine/AspisDepositDepth16.lean#L49); `BFIX16-depth-01` |
| vault PDA derivation | Proved | [`vault16`](../lean/refine/AspisDepositVault16.lean#L68); `BFIX16-vault-03` |
| TransferChecked10 | Proved | [`transferChecked16`](../lean/refine/AspisDepositTransferChecked16.lean#L19); `BFIX16-transfer-checked-01` |
| Token program id | Proved | [`programId16`](../lean/refine/AspisDepositProgramId16.lean#L19); `BFIX16-program-id-01` |
| source | Proved | [`source16`](../lean/refine/AspisDepositSource16.lean#L19); `BFIX16-source-01` |
| mint | Proved | [`mint16`](../lean/refine/AspisDepositMint16.lean#L19); `BFIX16-mint-01` |
| vault | Proved | [`vaultRole16`](../lean/refine/AspisDepositVaultRole16.lean#L19); `BFIX16-vault-role-01` |
| authority | Proved | [`authority16`](../lean/refine/AspisDepositAuthority16.lean#L19); `BFIX16-authority-01` |
| amount | Proved | [`amount16`](../lean/refine/AspisDepositAmount16.lean#L19); `BFIX16-amount-01` |
| SourceSites10 | Proved | [`source_sites16`](../lean/refine/AspisDepositSites16.lean#L62); `BFIX16-sites-03` |
| scopedReceipts16 | Proved | [`scoped_receipts16`](../lean/refine/AspisDepositReceipts16.lean#L44); `BFIX16-receipts-01` |
| RootSuccess | Proved | [`rootSuccess16`](../lean/refine/AspisDepositRootSuccess16.lean#L19); `BFIX16-root-01` |
| Endpoints4 | Proved | [`endpoints16`](../lean/refine/AspisDepositEndpoints16.lean#L19); `BFIX16-endpoints-01` |
| Frames4 | Proved under named extra premise `WritePhysicalAdmission16`; original implication refuted | [`frames16`](../lean/refine/AspisDepositFrames16.lean#L19); `BFIX16-frames-01` |
| Nested4 | Proved | [`nested16`](../lean/refine/AspisDepositNested16.lean#L19); `BFIX16-nested-01` |
| TokenEffects4 | Proved | [`tokenEffects16`](../lean/refine/AspisDepositTokenEffects16.lean#L43); `BFIX16-token-effects-01` |
| Scope4 | Proved | [`scope16`](../lean/refine/AspisDepositScope16.lean#L19); `BFIX16-scope-01` |

The depth proof is `accepted.trans topOne`. It uses the accepted stack-height comparison and the transaction-level value already in the antecedent, without inferring a dispatcher check from handler success.

`handler_stages16` extracts the successful load, selection and plan from the SAME successful handler. `plan_count16` derives count eight from the actual exact-count check. `select_eight16` excludes FreshGenesis (count ten) and FreshRollover (count eleven). Thus `handler_same_page16` establishes the ExistingSamePage branch, start three and count eight without a new lane-read assumption. The reused `token_end10` proves this path's wrapping slice-end addition equals eight width-generically.

`plan_identity16` exposes the actual vault planner. `identity_vault16` extracts its returned PDA and recovers the checked key equality from `poolPubkeyEq`. `identity_token16` proves every plan field and the complete TransferChecked instruction for arbitrary successful amounts and decimals. `transfer_built16` proves the byte vector using the symbolic push/extend lemmas. No amount-one restriction is added to these Layer 1 results. The amount conversion is the emitted U32-to-U64 value-preserving conversion.

`existing_writes16` extracts the actual write-stage success after ExistingSamePage preparation. `write_append16` extracts the page append from its nested bind. These give `source_sites16`; none of these successes is added to the top-level antecedent. The guarded physical identification can therefore be applied to an established source witness. `shared16` proves the one scoped receipt and common values. The Token implementation subtree is summarized by the imported scoped traversal.

`RootSuccess` and `Endpoints4` follow from the identified successful call/body shape. `Nested4` uses the empty Pool ancestry and the distinct Token program, with the imported traversal unchanged. `transfer_class16` classifies the complete instruction at any ancestry. `TokenEffects4` then applies the once-only amount row, transports its decoder to ancestry `[pool]`, and derives the surviving 165-byte width from the raw amount observation. `Scope4` follows from that transfer classification under the Pool parent. No premise about a Token implementation subtree is added.

## Compiled counterexample and corrected target

[`frame_counter16`](../lean/refine/AspisDepositFrameCounter16.lean#L46) proves:

```lean
Antecedent16 pool token a data rent runtime runtimeOut cells lamports
  root entryIx depth top n →
∃ badRoot, badRoot.pre = root.pre ∧
  Antecedent16 pool token a data rent runtime runtimeOut cells lamports
    badRoot entryIx depth top n ∧
  ¬ Frames4 pool token (a 6).key [] badRoot
```

It starts from the proved SourceSites, and preserves the original arguments, primitive SDK equations, entry state, copied source/vault data and Token raw amount effects. Only the unlinked physical trace is changed. The Token post-state has empty lane/page data. The next atom changes the selected vault's data with `FlipCopy16`; its data always differs from the original, whether the original slice is empty or nonempty. Subsequent page states are empty. All three `WriteAt10` implications hold because their physical fit guards fail. `append_ends_positive16` proves both append ends positive symbolically, for every U16 filled value, without evaluating a tree or hash. The source handler still succeeds on its unchanged arguments, but the first atom violates the vault frame.

The construction preserves `copyTwoDataAt`: source and vault keys are distinct from lane/page. It preserves `amountEffectAt` for every key in its domain: the lane/page entry owners are Pool, so neither can be a non-native Token account when Pool and Token differ. It also preserves all entry rows, observed height, reached root and all-calls-success. Thus this is a counterexample to the stated implication, not a failed proof attempt. It is not a deployed execution or a refutation of the adopted runtime rule.

[`statement10_false16`](../lean/refine/AspisDepositLayer1Statement16.lean#L54) compiles `Antecedent16 ... → ¬ DepositLayer1Statement10`. Its use of the old proposition is solely to refute it. No positive clause proof takes that proposition or one of its conclusion clauses as an assumption.

[`witness_antecedent16`](../lean/refine/AspisDepositWitnessCounter16.lean#L17) converts the accepted witness's `HandlerSuccess10 ∧ HypothesesExceptHandler10` to the exact conjunction above. `BorrowFix16Witness.round15_counterexample16` directly applies `relative_whole_and_consistent15`, preserving its independent `ObsConsistent13`, its selected byte table and own-cell interpretation. Under the SAME carried/clone/Obs boundary, it returns the unchanged whole antecedent and the altered-root counterexample, together with the refutation of the old proposition. This is compiled against the round-15 witness; its candidate rows, domains and primitive observations are unchanged.

The corrected statement is explicit:

```lean
Statement16 := ∀ pool token a data rent runtime runtimeOut cells lamports
  root entryIx depth top n,
  Antecedent16 pool token a data rent runtime runtimeOut cells lamports
    root entryIx depth top n →
  WritePhysicalAdmission16 pool a data root →
  -- the entire unchanged round-10 conclusion
  LocalPhysical10 pool token (a 6).key root ∧ depth = 1#usize ∧
  ∃ inputs header plan append,
    SourceSites10 pool a data inputs header plan append ∧
    plan.instruction.program_id = token ∧
    plan.source = (a 4).key ∧ plan.mint = (a 3).key ∧
    plan.vault = (a 6).key ∧ plan.authority = (a 5).key ∧
    plan.amount.val = inputs.amount.val ∧
    TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key
      plan.amount plan.decimals = .ok plan.instruction ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key =
      .ok ((a 6).key,bump)
```

[`deposit_layer1_16`](../lean/refine/AspisDepositLayer1Statement16.lean#L43) proves `Statement16`. Before/after: the quantifiers, account carrier, runtime values, source success, entry/domain restrictions and conclusion are unchanged; only the named physical-admission premise is added. No model, emitted source or old statement is changed. This is a conditional local source-to-physical result, not a completed deployed Layer 1 refinement.

[`deposit_layer2_plug16`](../lean/refine/AspisDepositLayer2Plug16.lean#L24) re-checks the consumer using that proved corrected statement. It retains every round-11 transaction premise, adds physical admission, and concludes the SAME `PhysicalTransaction` and `SolvencyConclusion4` for the one-deposit transaction. It does not assume a Layer 1 proposition. The single-root domain and full-tree Pool census remain explicit. The old `deposit_layer2_plug11` remains unchanged.

## The exact additional premise and the remaining joint-witness obligation

`WriteBounds16 info start stop bytes before` is exactly:

```lean
start.val ≤ stop.val ∧
stop.val - start.val = bytes.val.length ∧
stop.val ≤ (before info.key).copied_data.deref.val.length
```

`WritePhysicalAdmission16` universally selects the SAME successful SourceSites and physical decomposition identified by `AtSuccessfulSites10`, then requires these three numeric guard triples:

1. Lane write `(a 1, 0, 768, inputs.next_lane_image.to_slice)` at `c`.
2. Page root write `(a 2, append.root_start, append.root_end, append.root_bytes.to_slice)` at `w1`.
3. Page filled write `(a 2, append.filled_start, append.filled_end, append.filled_bytes.to_slice)` at `w2`.

Class: **unproved RT/caller admission target**, not a new adopted row and not a vault-frame conclusion. It needs a derivation from the adopted runtime/physical boundary. It is flagged as an additional obligation; the record does not treat its name as evidence that the deployed interpretation satisfies it.

The intended adopted basis is RuntimeCpi's moved-read clause, trust rows R:131: “a CPI changes no account it is not passed as writable (read-only and unpassed accounts are untouched)”. The settlement slice contains accounts 4,3,6,5,7; accounts 1 and 2 are unpassed under the existing key-injectivity domain. Source successful length/fit observations must be connected through that occurrence's physical frame, then through the first and second writes. AccountWriteBoundary, R:9,54, says “every other field of that account and every other account are unchanged” after the stated write. `WriteAt10` exposes its bounds as guards; it does not itself establish them. These quotations are from `ASPIS-TRUST-ROWS-20261112.md` at research `3dbb6b35d88`.

The old antecedent contains only the two data-copy projections and the Token amount projection at the CPI. It omits the unpassed-account frame, so it cannot supply those physical fits. The compiled counterexample establishes that this omission matters. The exact unmet hypothesis for a COMPLETE corrected Layer 1 result and its joint satisfier is `WritePhysicalAdmission16 pool a data root`, or a proved occurrence-level RuntimeCpi frame plus the source-bound transport that discharges it. No such derivation or joint witness for this strengthened antecedent is claimed. The round-15 joint witness for the old antecedent and answer (3) remain valid, with the same relative observation boundary.

This completes the clause investigation despite the false frame item: all other requested clauses were proved and the corrected statement and consumer were compiled. The missing physical-admission derivation is recorded rather than assumed discharged.

## Complete hypothesis inventory

All clause theorems retain the same `h`; unused members are not silently removed. Full types are in `AspisDepositDepth16.lean:16` and STATEMENTS.md. AD means argument-determined; ED environment-dependent; RT runtime/source identification.

| Original hypothesis | Class and adopted justification |
|---|---|
| `Fixed10`: `poolPubkeyEq`, `poolPubkeyBytes`, `poolAsRef10` | AD, SdkTypeModels: “Pubkey (as Array U8 32) ... new_from_array/to_bytes methods, are faithful models of the pinned crates” (D:578). Equality and successful byte/constructor inverses; arbitrary-key return totality is not inserted. |
| `Fixed10`: `poolAccountMeta` | AD, SdkInstructionBuilders: “new(pubkey,is_signer) sets writable=true; new_readonly sets writable=false.” (PM:28–29). |
| `Fixed10`: byte Eq/Ne | AD, CoreArraySliceOps: “slice/array PartialEq ... are the Rust core semantics at the same toolchain, for the instantiations used” (D:584). |
| `Fixed10`: `poolIsOkAnd`, `poolResultOk`, `poolDeposit10` | AD, CoreOptionResultCombinators: “are the Rust core/alloc semantics of those items at the extraction toolchain” (D:583). Delegating methods retain the supplied closure/default interpretation. |
| `Fixed10`: `poolFind10` | AD, SdkAddressDerivation: “compute the address as SHA-256 of the stated bytes, with the off-curve rule for program addresses” (R:69). Successful find/create projection; no global success assumed. |
| `Fixed10`: `poolChunks10` | AD, CoreSliceIteratorModel: “behave as the pinned Rust core library” (D:579), successful U8 projection. |
| `entryIx.data.slice = data` | RT argument identity; join 4(c): “applied to e's program id, accounts and instruction data returns what e returned”. |
| `pool ≠ token`; eight injective account keys | Named program/no-alias domains of this execution; no new external fact. |
| lane and page owners equal Pool | Named branch/entry domains, linked physically by EntryOwner. |
| `SamePageEntry10 root.pre ... n` | Original lane width/counter/nonzero/no-overflow/same-page domain, unchanged. The count-based source extraction needs no stronger domain. |
| `NonNative3 token (root.pre vault)` | Named SPL-LEGACY-EXEC21 domain: “existing, initialized, non-native token account”. |
| `PoolBorrowCarried cells` | ED, S2TrustedSdkBorrow: “data-borrow and RefCell guard semantics” (D:479), corrected own-cell successful-read projection. |
| `EntryData` | RT, adopted owner item 7: “the data the program sees is that account's actual data at that moment”. |
| `EntryLamports` | RT, adopted owner item 7: “the same, for the account's lamport balance”. |
| `EntryOwner` | RT, adopted item 3.2: “the owner field a program sees ... is that account's actual owner”. |
| `poolAccountInfoClone` | ED, S2TrustedSdkBorrow: “AccountInfo::clone is an Rc clone sharing the borrow cells” (R:107). |
| `ReadMetadata10` | ED, S2TrustedSdkBorrow: “return the value, or abort the instruction” (R:107), successful own-cell observations only. |
| `AtSuccessfulSites10` shape | RT, join 4(c,d): “the calls and writes it makes are e's, in e's order”; states are “e's actual pre-state and post-state”. Its guard is now proved. |
| same premise's one `copyTwoDataAt` | ED, RuntimeCpi + S2TrustedSdkBorrow: “then copies out by value ... by index; the call's error is returned unchanged” (R:130); this call's own post-state (R:132). |
| same premise's one `amountEffectAt` | ED, SPL-LEGACY-EXEC21: “subtracts the encoded amount from source and adds it to destination, with checked arithmetic”. |
| same premise's three `WriteAt10` | ED, AccountWriteBoundary: the stated byte splice and frames “after the call” (R:9,54), under its explicit guards. The guards are the additional target above. |
| legacy Token id equation | AD, SdkConstant: “constants by value, checked by hash” (R:35). |
| `ReachedInvocation` | RT, join 4(c) exact selected invocation and supplied infos. |
| `stackHeightAt` | ED, RuntimeStackHeight: “invocation depth” (R:77), one occurrence. |
| transaction-height equation, `depth = top`, `top = 1` | AD constant and accepted dispatcher observation; RuntimeStackHeight R:77 gives transaction-level height one. |
| `AllCallsSucceeded root` | RT committed context, RuntimeErrorAborts: “when a program that was called fails, the whole transaction fails” (owner item 9). |
| exact emitted handler-success equation | Original requested source observation; round 15 supplies it under its unchanged relative SDK boundary. |

The counterexample wrapper has precisely round 15's remaining outer hypotheses: adopted `Fixed10` and M31 iterator item 11; candidate A `PubkeyBytesTotality14`; candidate B injective supplied data handles and Ref guards; Pool/Token distinction, eight distinct keys, account 7's Token key, nonzero key/binding domains. Its conditional conclusion still takes the adopted carried/clone rows and primitive `Obs14`. It does not assert deployed existence of Obs. No Closed target, new totality, platform-width fact or desired physical clause is added. The independent consistency check is reused, not inferred from assuming Obs.

Local helper theorems take exactly their displayed source-success equations, supplied values, or scalar bounds. Those are extraction/representation lemmas; the top clause theorems discharge their source precursors from `h`. They are not additional hypotheses of Statement16. The full list is reproduced with every binder in STATEMENTS.md; each has its own printed axiom output.

## Validation and evidence reuse

All 24 new modules and 42 theorem declarations have exact-source clean X21 receipts and printed axioms in [COMPILES.json](BORROW-FIX-ROUND16-20261118-evidence/COMPILES.json). The [axiom audit](BORROW-FIX-ROUND16-20261118-evidence/AXIOMS.md) reproduces the corrected statement, plug and witness-wrapper outputs and maps all 52 emitted declarations individually. Only `propext`, `Classical.choice`, `Quot.sound` and the pinned external declarations occur in final closures. Failed-attempt recovery outputs are diagnostic only.

Thirty-seven focused attempts ran, one capped scope at a time, checking HOLD absent before each launch. Every retry followed a source change. Thirteen failures were local branch, scalar, representation, or elaboration errors, repaired without raising a limit. There was no memory kill or reboot interruption. The largest RSS was 4,749,716 KiB. All swaps are zero; every scope uses MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. No large numeral, hash or recurrence was evaluated; the append-end proof uses symbolic U16 bounds and width-generic Usize arithmetic. No package replay, full manifest, unchanged compile, Rust/Aeneas/SBF build or unrelated runtime suite ran.

The existing runner and reference links were reused. The [ordered relative LEAN_PATH](BORROW-FIX-ROUND16-20261118-evidence/LEAN-PATH.txt) starts with the lane overlay, then the read-only POOL-HASH, state-rekey, rekey, vault, vcons, sraw overlays and installed X21 joint roots. Its digest is `3b1232a43217f861bf52ed1f6cc12444f706e18351ef93b189cc2212480f083a`; the committed X21 joint path-list digest is `f622813c50e1b0cbf0055854cd0ef93a2f3619084e0254638e54e0672a905a5d`. Pin `25693841f3e`; rechecked Pool Funs/Types digests are `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` / `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`. The build-host lane footprint was 42,984 KiB. Raw logs remain under `receipts/BFIX16-.../` on the build host.

Reused exact-source receipts: `BFIX10-wire-05`, `BFIX10-interface-09`, `BFIX12-write-07`, `BFIX15-relative-witness-01`, and `BFIX7-proof-03` for the unchanged Layer 2 theorem. Their accepted ledgers are [round 10](BORROW-FIX-ROUND10-20261118-evidence/COMPILES.json), [round 12](BORROW-FIX-ROUND12-20261118-evidence/COMPILES.json), [round 15](BORROW-FIX-ROUND15-20261118-evidence/COMPILES.json), and [round 7](BORROW-FIX-ROUND7-20261118-evidence/COMPILES.json). Their dependency objects and the accepted POOL-HASH closure were referenced, not copied or rebuilt.

Read the full repository AGENTS.md; rounds 10–15 lead reviews; round-10 through round-14 records and Lean files; all three POOL-HASH lead reviews, its round-3 record and round-12 EXTERNAL-SITES.md. The initial lead merge fast-forwarded to `9938a1b01d5`; the final merge `a6adea378ae` incorporated unrelated RR work at `357496eef1d`. The compiled dependency closure did not change, so its evidence was reused. Mac free space was checked before every commit and merge, always above 160 GiB. All proof/evidence files are additions; the requested Round 16 append is the sole older-record edit. No key, wallet, balance or authority operation occurred.

Out of scope: other execution kinds; P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments; installing the corrected failed-transaction relation. No suspension is lifted.

Remaining blocker and next deliverable: establish the occurrence-level unpassed-account frame, transport the successful source bounds to all three physical write sites, discharge `WritePhysicalAdmission16`, and include it in the joint witness. The candidate A/B owner disposition and deployed observation boundary remain as in round 15.

Status: target not yet established.

landing check exits 0.
[LANDING.json](BORROW-FIX-ROUND16-20261118-evidence/LANDING.json).
