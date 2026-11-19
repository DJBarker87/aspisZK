Consumer: Layer 2, through `deposit_layer2_plug11`; the proved corrected consumer is `deposit_layer2_plug17`.
Answer (3): **yes, Statement17 is a COMPLETE Layer 1 theorem for ExistingSamePage deposit in the requested relative sense**: the unchanged round-10 domain and observation boundary, adopted rows, and the joint satisfier's candidate rows A/B. The entire conclusion and the strengthened antecedent's joint relative witness compile. Candidate A/B remain with the owner; no unconditional deployed observation existence or broader release theorem is asserted. No suspension is lifted.

# Round 17 — occurrence frame, physical admission, and joint witness

19 November 2026. Status: target not yet established.

`write_physical_admission17` discharges `WritePhysicalAdmission16` from the adopted RuntimeCpi unpassed-account clause at this execution's one Token CPI. `deposit_layer1_17 : Statement17` replaces the round-16 admission hypothesis with that occurrence frame and preserves the entire conclusion. `relative_whole_and_consistent17` extends the accepted round-15 witness to the exact strengthened antecedent, preserving its independent finite observation check and every existing conclusion. `deposit_layer2_plug17` concludes the same `PhysicalTransaction` and one-transaction solvency conclusion as round 11, through the corrected round-16 consumer.

The authoritative full statements, definitions, parameter declarations and proofs, with file:line indices and source hashes, are in [STATEMENTS.md](BORROW-FIX-ROUND17-20261118-evidence/STATEMENTS.md). [COMPILES.json](BORROW-FIX-ROUND17-20261118-evidence/COMPILES.json) contains every attempt's short receipt. [AXIOMS.md](BORROW-FIX-ROUND17-20261118-evidence/AXIOMS.md) gives the literal final outputs and each external's trust row.

## The occurrence hypothesis and before/after statement

Trust text: `ASPIS-TRUST-ROWS-20261112.md`, research `3dbb6b35d88`, R:131: “a CPI changes no account it is not passed as writable (read-only and unpassed accounts are untouched)”. The new contract is only its unpassed-account projection:

```lean
AspisContracts.RuntimeCpi.unpassedAccountsAt17 calls n ix infos child :=
  ReachedCall calls n ix infos child →
  ∀ key, (∀ info ∈ infos.val, info.key ≠ key) →
    child.post key = child.pre key
```

Source: `contracts/RuntimeCpi_unpassedAccountsAt17.lean:9`. This is a Prop-valued contract, not an axiom. It assumes no write bound, vault frame, amount relation, handler outcome or Layer 1 clause. It does not add totality to an external.

`TokenFrame17 root` selects the immediate first successful CPI node inside this root's sequential body and applies that contract ONCE, at index zero of its singleton reached-call list, with the node's actual instruction, infos and pre/post. No physical state is universally quantified inside the hypothesis. Its unmatched-shape branch is True; `Antecedent16` and proved `source_sites16` establish the required successful `Body10` shape, so that branch is unavailable in every application of the refinement theorem. `token_frame_at17` explicitly constructs the positive `ReachedCall`, and the existing source identification determines this node to be the one Token settlement call.

The settlement infos are exactly `[a 4,a 3,a 6,a 5,a 7]`. `lane_page_unpassed17` proves that neither lane key `a 1` nor page key `a 2` appears, from the unchanged eight-key injectivity domain. Thus the moved reads have their required reason: both accounts are unpassed. No read-only-account projection is needed here. This row is already adopted; there is no new owner decision for the frame.

Before:

```lean
Statement16 := ∀ pool token a data rent runtime runtimeOut cells lamports
  root entryIx depth top n,
  Antecedent16 pool token a data rent runtime runtimeOut cells lamports
    root entryIx depth top n →
  WritePhysicalAdmission16 pool a data root →
  -- the whole unchanged round-10 conclusion
  LocalPhysical10 pool token (a 6).key root ∧ depth = 1#usize ∧
  ∃ inputs header plan append, SourceSites10 pool a data inputs header plan append ∧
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

After: `Statement17` has exactly that type with `TokenFrame17 root` IN PLACE OF `WritePhysicalAdmission16 pool a data root`. Its complete source statement appears in STATEMENTS.md. Quantifiers, account carriers, amount domain, failure/outcome boundary and every conclusion are unchanged. `Antecedent16` is still the exact 23 original round-10 hypotheses conjoined. Neither the false `DepositLayer1Statement10` nor `Statement16` is taken as a premise. `deposit_layer1_17` applies the proved round-16 theorem with the now-derived admission fact. All older sources and propositions remain unchanged.

## Transport to the three writes

`existing_writes16` is reused to extract emitted write-stage success from handler success and the SAME `SourceSites10`. `source_write_bounds17` follows that helper's bind spine and obtains both successful `account_data_len_v1` reads and all three accepted range checks. The reads precede every write. It does not assume their success or the fit checks separately at the top theorem.

`range_fits17` first obtains `start ≤ stop`, then uses the width-generic `small_sub12` theorem to remove wrapping from `wrapping_sub stop start`. Equality to `Slice.len bytes` supplies the exact payload length, and the final comparison supplies `stop ≤ data_len`. No platform-width premise or large concrete reduction is used.

`entry_length17` extracts the successful borrow and dereference from each length helper, applies `PoolBorrowCarried` to that info's own cell, then applies `EntryData` at its actual entry index. The length therefore equals that account's physical entry length. The identified body places the Token call's pre-state at this root entry. The occurrence frame transports each whole account copy, hence its data length, to the Token post-state `c`.

| Physical write | Derived numeric guards and transport |
|---|---|
| lane `(a 1,0,768,next_lane_image.to_slice)` at `c` | accepted lane range check + entry length + unpassed lane frame |
| page root `(a 2,append.root_start,append.root_end,append.root_bytes.to_slice)` at `w1` | accepted root range check + entry page length + unpassed page frame + first write's other-account frame; lane/page distinction follows from key injectivity |
| page filled `(a 2,append.filled_start,append.filled_end,append.filled_bytes.to_slice)` at `w2` | accepted filled range check + preceding page-root write's length preservation, proved from its in-range equal-size splice |

`write_preserves_length17` proves the splice length equation symbolically from `List.length_take`, `List.length_drop` and the three established guards. The first two write rows are applied only AFTER their guards are proved. The final admission theorem quantifies the candidate source decomposition only as the existing admission target requires; constructor injectivity identifies its states with the states carrying `AtSuccessfulSites10`'s write rows. No second runtime-row interpretation or alternate physical-state instantiation is introduced.

`frames16` can now be used without an unproved admission premise. Together with the other five accepted clause proofs it yields all of `LocalPhysical10`: RootSuccess, Endpoints4, Frames4, Nested4, TokenEffects4 and Scope4. Shared depth, source sites, all instruction operands and the full TransferChecked instruction, scoped receipts and vault PDA are retained exactly.

## Joint witness and remaining hypothesis classes

`witness_token_frame17` proves `TokenFrame17` for the SAME `WitnessRoot10` used by round 15, independently of Fixed10, candidate A/B, carried/clone rows, Obs, source success and key injectivity. Its CPI post-bank is `CopiesPost10`: only source key 4 and vault key 6 can change. An unpassed key differs from both because both are members of the actual settlement slice. Every other key keeps its complete account copy. This includes the arbitrary background bank.

`relative_whole_and_consistent17` calls `relative_whole_and_consistent15` once, preserves its selected key-byte table, encoder/hash-derived images, own-cell interpretation and `ObsConsistent13`, then adds `Antecedent16 ... ∧ TokenFrame17 root` under the unchanged conditional observation boundary. The strengthened frame is PROVED, not a new relative observation. Thus the witness now jointly supplies every premise of `Statement17` at amount one, counter one, depth/top one, with the original five handler stages and `HandlerSuccess10` supplied by the accepted predecessor chain. The independent observation check is still proved before Obs is assumed. No Closed computation hypothesis remains.

Every retained outer or conditional hypothesis of this joint theorem is listed below; all other binders are arbitrary supplied values or emitted-type carriers.

| Hypothesis | Class and justification |
|---|---|
| `fixed : Fixed10` | Adopted argument-determined rows: `poolPubkeyEq`, `poolPubkeyBytes`, `poolAsRef10` (SdkTypeModels); `poolAccountMeta` (SdkInstructionBuilders); byte `poolSliceArrayEq`/`poolSliceArrayNe` (CoreArraySliceOps); `poolIsOkAnd`, `poolResultOk`, `poolDeposit10` (CoreOptionResultCombinators); `poolFind10` (SdkAddressDerivation); successful U8 `poolChunks10` (CoreSliceIteratorModel). Exact inherited predicates, not class-wide inferred totality. |
| `chunks : poolChunksM31_12` | Adopted M31 iterator projection and totality, owner decision 18 November item 11. |
| `keyReturnTotality14 : PubkeyBytesTotality14` | Candidate row A, still with the owner: every supplied Pubkey has a successful 32-byte `to_bytes` result. Used to choose the independent key table; not inserted into adopted `poolPubkeyBytes`. |
| `dataHandlesDistinct14` | Candidate row B, still with the owner: injective supplied data handles. No inference from distinct keys alone. |
| `refGuardsDistinct14` | Candidate row B: injective supplied Ref guards, unchanged sufficient no-alias domain. |
| `programsDifferent : pool ≠ token` | Stated program domain. |
| `unique` | Stated eight-distinct-keys domain. |
| `tokenKey : (raw 7).key = token` | Stated selected Token-program account domain. |
| `nonzeroKeys : NonzeroKeyDomain14 token raw` | Stated master/mint/Token nonzero-key domain, relative to the zero constructor; not a helper-success premise. |
| `nonzeroBindings` | Four stated nonzero deployment, registry, authority and binding byte arrays. |
| conditional `PoolBorrowCarried cells` | Adopted environment-dependent S2 own-carried-cell row for the constructed cell interpretation. |
| conditional `poolAccountInfoClone` | Adopted S2 clone projection. |
| conditional `Obs14` | Primitive observation boundary, unchanged, expanded by family below. Its existence for a deployed execution remains the runtime observation boundary, rather than a new Lean conclusion. |

`Obs14` has exactly these inherited families, on this SAME tuple:

- `ObsLoad13`: master/lane borrow and dereference, master key bytes, stored-bump master/lane CREATE observations. Repeated lane sites use identical whole results, including release functions. Rows: S2TrustedSdkBorrow, SdkTypeModels, SdkAddressDerivation.
- `ObsSelect14`: page borrow/read, lane key bytes, page FIND. Same page handle and read are reused for the later length check. Same three rows.
- `ObsPlan14`: mint/source/vault borrows and reads; Token bytes; mint/source-authority/vault-authority constructors; vault and authority FINDs; loader and Token ids. Same rows plus SdkConstant.
- `ObsSettle14`: five clone successes in order 4,3,6,5,7, then one unsigned copy success on `[a4,a3,a6,a5,a7]`, indices 0 and 2. Rows: S2TrustedSdkBorrow and RuntimeCpi/S2 copy boundary. Returned source/vault copies have amounts 0/1; the source validator parses those copies.
- `ObsWrite13`: the same page borrow/read and three separately named write successes at lane 0–768, page root 128–160, page filled 56–58. Row: AccountWriteBoundary. Root bytes are encoder outputs; filled bytes are the emitted U16 encoder term.
- Three eight-account metadata families: `data_len`, `data_is_empty`, `lamports`, each of its own carried cell. Row: S2TrustedSdkBorrow.
- Separate stack-height and transaction-height observations, both one. Row: RuntimeStackHeight and its constant boundary.

The adopted quotations and exact primitive call arguments are retained in [round 12 EXTERNAL-SITES.md](BORROW-FIX-ROUND12-20261118-evidence/EXTERNAL-SITES.md) and the accepted [round-14 record](BORROW-FIX-ROUND14-20261118.md). Equality/combinator equations and as_ref projections are supplied by the exact Fixed10 rows, not added to Obs. The mint/token parser successes and all computation targets are proved upstream, not assumed in the final witness.

## Layer 1 antecedent and Layer 2 premises

Statement17 itself has no candidate A/B premise: those remain on construction of its joint satisfier. Every member of its unchanged `Antecedent16` retains its round-10 classification:

| Members | Class / authority |
|---|---|
| all eleven Fixed10 members, expanded above | Adopted AD library/SDK predicates, quoted and mapped individually in AXIOMS.md and the round-16 inventory |
| `entryIx.data.slice = data` | RT argument identity, join 4(c) |
| `pool ≠ token`, injective eight account keys | Named program/no-alias domain |
| lane and page Pool owners | Named entry/branch domain, linked by EntryOwner |
| `SamePageEntry10 root.pre ... n` | Named lane width 768, counter n, positive n, n+1 below 2^64 and same-page quotient domain |
| `NonNative3 token (root.pre vault)` | Named SPL-LEGACY-EXEC21 initialized/non-native Token domain |
| `PoolBorrowCarried cells` | ED S2TrustedSdkBorrow, successful own-cell read projection |
| `EntryData`, `EntryLamports`, `EntryOwner` | Adopted RT entry projections, owner items 7 and 3.2 |
| `poolAccountInfoClone`, `ReadMetadata10` | ED S2 clone and successful own-cell metadata projections |
| `AtSuccessfulSites10` event/body order and endpoints | RT join 4(c,d), this invocation's actual source/call/write identification |
| its one `copyTwoDataAt`, one `amountEffectAt`, three `WriteAt10` | ED RuntimeCpi/S2, SPL-LEGACY-EXEC21 and AccountWriteBoundary; existing guarded occurrence contracts unchanged |
| legacy Token id equation | AD SdkConstant value boundary |
| `ReachedInvocation` | RT exact root invocation/infos identification |
| `stackHeightAt` | ED RuntimeStackHeight at this invocation |
| transaction-height result, `depth = top`, `top = 1` | AD constant and RT accepted dispatcher comparison, RuntimeStackHeight R:77 |
| `AllCallsSucceeded root` | RT committed context, RuntimeErrorAborts owner item 9 |
| exact emitted handler-success equation | Source observation for this invocation, join 4(c); jointly supplied by the relative witness |
| additional `TokenFrame17 root` | Adopted ED RuntimeCpi R:131, ONE occurrence, derived on the joint witness |

The plug additionally retains, individually: `system ≠ token`; adopted `RUNTIME_CUSTODY21.preprocess13`; observed committed=true; complete root enumeration; sole root `[root]`; `Thread21` entry/tentative threading; exact scoped-receipt assembly; full-tree `PoolCalls11 pool root = 1`. These are the same transaction/program domain and RT assembly premises as round 11. No `PhysicalTransaction` or Layer 1 proposition is assumed. The plug derives the physical transaction through the corrected proved theorem and then applies `layer2_proved7` to `[t]`. The covered transaction is committed, has this sole root and one Pool invocation in its full tree; other transaction shapes are not concluded.

## Theorem scope and locations

| Theorem | File:line | Establishes / limitation |
|---|---|---|
| `token_frame_at17` | `AspisDepositCpiFrame17.lean:26` | Local occurrence projection; assumes only the displayed frame on the selected shaped root. Supplies full-copy equality for each unpassed key, not a handler theorem. |
| `lane_page_unpassed17` | `AspisDepositCpiFrame17.lean:38` | Local membership fact; assumes only eight-key injectivity. Supplies unpassed lane/page predicates, not a runtime effect. |
| `range_fits17` | `AspisDepositSourceBounds17.lean:16` | Local source/arithmetic fact; assumes the successful emitted fit check. Removes wrapping using the proved ordered subtraction lemma. |
| `entry_length17` | `AspisDepositSourceBounds17.lean:32` | Local read linkage; assumes adopted carried/entry rows, actual slice membership and source length success. Supplies entry physical length. |
| `source_write_bounds17` | `AspisDepositSourceBounds17.lean:50` | Local source extraction; assumes only the exact append equation and write-stage success. Supplies both length reads and all numeric guards. |
| `write_preserves_length17` | `AspisDepositAdmission17.lean:16` | Local physical splice fact; assumes guards, the adopted occurrence write row and actual write success. Supplies equal pre/post data lengths. |
| `write_physical_admission17` | `AspisDepositAdmission17.lean:35` | Source-to-physical admission refinement; assumes precisely original antecedent and adopted occurrence frame. Supplies all three physical numeric guard triples. |
| `deposit_layer1_17` | `AspisDepositLayer1Statement17.lean:38` | Complete execution-local Layer 1 refinement at Statement17, relative to its explicit adopted/domain/observation premises. Supplies the entire original conclusion; no composed release-security theorem. |
| `witness_token_frame17` | `AspisDepositWitnessFrame17.lean:18` | Unconditional physical witness fact for supplied values; no logical premise. Supplies the frame at its actual CPI; no deployed SDK existence claim. |
| `relative_whole_and_consistent17` | `AspisDepositRelativeWitness17.lean:22` | Joint relative satisfier of the strengthened antecedent with independent finite observation consistency. Outer/conditional premises are all listed above; no Closed or admission hypothesis. |
| `deposit_layer2_plug17` | `AspisDepositLayer2Plug17.lean:20` | Composition to PhysicalTransaction and the same one-transaction solvency conclusion, under the listed unchanged transaction facts. No claim for other execution/transaction kinds. |

Each theorem's complete statement is in STATEMENTS.md, with every binder and imported namespace visible. The original antecedent and key imported predicates are reproduced there as well. Local precursor equations in helper statements are discharged at their consumers; none is installed as an extra top-level source-success or physical conclusion hypothesis.

## Validation and reuse

Read in full: repository AGENTS.md; rounds 10–16 lead reviews; round-10 through round-14 records and Lean files; all three POOL-HASH lead reviews and its round-3 record; round-12 EXTERNAL-SITES.md. The initial merge was already current. The final lead merge incorporated RR-172 only; it changed no dependency of these proofs. Existing runner and reference links are reused.

Environment: X21 pin `25693841f3e`. Rechecked installed Pool Funs/Types digests: `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` / `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`. The [ordered relative path list](BORROW-FIX-ROUND17-20261118-evidence/LEAN-PATH.txt), SHA256 `3b1232a43217f861bf52ed1f6cc12444f706e18351ef93b189cc2212480f083a`, has the lane X21 overlay first, then read-only POOL-HASH, state-rekey, rekey, vault, vcons, sraw and installed X21 joint/library roots. The X21 joint list digest is `f622813c50e1b0cbf0055854cd0ef93a2f3619084e0254638e54e0672a905a5d`. Objects were referenced, not copied or rebuilt.

Every launch checked HOLD absent and used a fresh attempt, one capped scope at a time: MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Each compile was the focused single-module Lean target through the existing runner; the slot used its existing per-module single-threaded settings. There were 13 attempts, eight final clean modules and eleven printed theorem axiom outputs. The final receipts are:

| Module | Attempt | Exit | Wall | Peak RSS KiB |
|---|---|---:|---:|---:|
| `AspisDepositAdmission17.lean` | `BFIX17-admission-02` | 0 | 0:01.79 | 4,633,568 |
| `AspisDepositCpiFrame17.lean` | `BFIX17-frame-occurrence-02` | 0 | 0:01.57 | 4,619,676 |
| `AspisDepositLayer1Statement17.lean` | `BFIX17-layer1-01` | 0 | 0:01.53 | 4,612,108 |
| `AspisDepositLayer2Plug17.lean` | `BFIX17-layer2-01` | 0 | 0:01.54 | 4,613,012 |
| `AspisDepositRelativeWitness17.lean` | `BFIX17-joint-witness-01` | 0 | 0:01.65 | 4,748,680 |
| `AspisDepositSourceBounds17.lean` | `BFIX17-source-bounds-04` | 0 | 0:01.66 | 4,625,224 |
| `AspisDepositWitnessFrame17.lean` | `BFIX17-witness-frame-01` | 0 | 0:01.51 | 4,608,676 |
| `RuntimeCpi_unpassedAccountsAt17.lean` | `BFIX17-frame-row-01` | 0 | 0:01.46 | 4,553,036 |

Every swap is zero. Final exact-source closures contain only `propext`, `Classical.choice`, `Quot.sound` and the same 52 pinned emitted declarations individually mapped in AXIOMS.md. All eleven theorem outputs are retained in COMPILES.json. There is no additional non-emission axiom. Failed recovery terms are diagnostic only and are not accepted theorem evidence.

The five unsuccessful attempts were local membership, scalar-index, tactic-syntax or state-name elaboration issues, including one dependent launch before its missing predecessor object was available. Later attempts changed the source or supplied the newly compiled predecessor. No failed proof attempt was interpreted as a false obligation; no mathematical sub-claim was refuted in this round. There was no memory kill, reboot interruption, large arithmetic evaluation, raised limit, package replay or unchanged compile.

Accepted evidence reused: round-16 source extraction, six clause proofs under derived admission and corrected consumer; round-15 joint witness; round-14 finite check/source composition; round-12 length/write precursors; round-10 physical reconstruction and source-identification helpers; POOL-HASH rounds 1–3 computation/codec closure; round-7 Layer 2 theorem. Their receipts remain in the linked prior ledgers; their unchanged compiles were not rerun. Raw round-17 logs remain on the build host under `receipts/BFIX17-.../`. The lane footprint remains below its 3 GB allocation. Mac free space was checked before every commit and merge, above 160 GiB. New proof/evidence files are additions; the requested Round 17 append is the sole authored older-file edit. No wallet, account key, balance or authority operation occurred.

## Suspension boundary and next decision

There is no remaining local write-admission or Layer 1 clause obligation for this ExistingSamePage domain. To lift VAULT-CONS for this execution kind, the owner must resolve candidate rows A and B by adoption or by a proved/justified replacement, and the lead must review and explicitly accept the COMPLETE `Statement17` theorem plus its joint satisfier and the stated domain/observation boundary. The source/runtime occurrence identification and primitive observations must be the actual execution's as required by the adopted join; finite consistency is not an unconditional deployed observation-existence theorem. For the one-transaction consumer, the unchanged transaction assembly/preprocessing facts listed above remain required. A lift for other execution kinds or transaction scopes would require their own complete coverage and joint satisfiers.

This round requests no automatic lift and records none. The next deliverable is the owner disposition of A/B and lead review of this completed deposit result, not another proof of the same local admission.

Out of scope: other execution kinds; P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments; installing the corrected failed-transaction relation. No suspension is lifted.

landing check exits 0.
[LANDING.json](BORROW-FIX-ROUND17-20261118-evidence/LANDING.json).

Status: target not yet established.
