Consumer: Layer 2, through `deposit_layer2_plug11` for the deposit as before; for the rollover mode with the program-owned zeroed next page the tail is `layer2_of_local26` through the new `deposit_layer2_plug34` (AspisRolloverOwnedStatement34.lean), whose Layer 1 input is the proved `deposit_layer1_34`.

Answer (3): **handler success holds, and `deposit_layer1_34` has a one-tuple joint witness, relative to adopted rows, domain conditions and the observation list `Obs34` (observations at the tuple's own arguments), and independently of candidate row S, of every System-builder fact and of the owner's answer on row S.** `rollover_owned_witness34` (AspisRolloverOwnedWhole34.lean:59).

# Round 34 -- the FreshRollover deposit with the program-owned zeroed page

21 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND34-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND34-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND34-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND34-20261118-evidence/AXIOMS.md).

## Item 1: does the rollover path with the program-owned zeroed preparation make any System call?

**No.** From the emitted code, AspisX2 Funs.lean of the X21 environment (W/x21env/joint/src/AspisX2/Funs.lean, sha256 610cf434cf...):

* `pair_forest.prepare_deposit_writable_page_v1` (Funs.lean line 18168, source `programs/aspis-pool/src/pair_forest.rs` 1560-1659), branch `FreshRollover preparation next_page_number bump`. After `require_payer_and_system_program ai1 ai2` (pure, takes two accounts and no runtime) it tests `preparation = CreateOrAllocateSystemOwned`. Only the `then` branch calls `processor.create_or_allocate_pda_copy_v1 processorPoolCpiRuntimeV1Inst runtime ai1 ai ai2 i program_id seeds`, the one call in the function that takes the runtime (that is where every System instruction of the preparation is made). The `else` branch (`ProgramOwnedZeroed`) is `pair_forest.require_program_owned_zeroed ai program_id i rent` followed by `ok (Ok (3#usize, none), runtime)`: the runtime is returned as it came in.
* `pair_forest.require_program_owned_zeroed` (Funs.lean line 15296, source `pair_forest.rs` 410-428) has the signature `(account, program_id, exact_bytes, rent)`: no runtime parameter. It calls `history.require_program_account`, `try_borrow_data`, `Slice.len`, `history.page_bytes_are_zero`, `AccountInfo.impl.lamports` and `Rent.is_exempt`; none of them is a CPI.
* The remaining stages of `process_pair_forest_deposit_with_runtime_v1` are unchanged from the other rollover mode: `settle_deposit_transfer_v1` makes the one Token call, and `write_deposit_accounts_v1` makes two account writes.

Formal counterparts: `prepare_zeroed_inv34` (AspisRolloverOwnedStages34.lean:71) proves, from success of the emitted function on `FreshRollover ProgramOwnedZeroed next bump`, `idx = 3 ∧ len = none ∧ runtime1 = runtime`; `PrefixShape26 .. .ProgramOwnedZeroed sys` is `sys = []` (AspisDepositFresh26.lean), and `shape34` obtains the tree with an empty prefix. So the statement does not need `SystemBodies26` (row S) at any node, and the System instruction builders do not occur.

## Item 2: `deposit_layer1_34` and `deposit_layer2_plug34`

`Antecedent34` (AspisRolloverOwnedStages34.lean:34) is `Antecedent26 .rollover pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top ∧ PageProgramOwned34 pool a root`, where `PageProgramOwned34 pool a root := (root.pre (a 3).key).copied_owner = pool` (line 28), the analogue of `PageProgramOwned29`.

`Statement34` (AspisRolloverOwnedStatement34.lean:177): for all `pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top`, `Antecedent34 ... → CpiFrames26 root →` the conclusion of `Statement26 .rollover` verbatim: `LocalPhysical10 pool token (a 7).key root ∧ depth = 1 ∧ ∃ inputs prep bump plan prefixBytes, SourceSites26 pool .rollover a data inputs prep bump plan prefixBytes ∧ plan.instruction.program_id = token ∧ plan.source = (a 5).key ∧ plan.mint = (a 4).key ∧ plan.vault = (a 7).key ∧ plan.authority = (a 6).key ∧ plan.amount.val = inputs.amount.val ∧ TransferChecked10 ... = .ok plan.instruction ∧ scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧ ∃ bump', vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 7).key,bump')` (the indices are those of `layout26 .rollover`).

Before/after relative to `Statement33` (System-created page): the hypotheses `poolSystemTokenDistinct`, `systemMetas33`, `SystemBodies26 system root` and the extra antecedent conjuncts `pool ≠ system`, `PageSystemOwned30`, `ReadBack30`/`HelperLink31`, `LastSystemCopyRow33`, `SysMetas30` are not taken; the added conjunct is `PageProgramOwned34`. The conclusion is unchanged except that the preparation in the existential is `ProgramOwnedZeroed`. The restriction `PageProgramOwned34` selects the zeroed disjunct of `PageFresh26`, as `PageProgramOwned29` does for genesis; `Antecedent26` itself is kept whole.

Theorems (file:line, final sources, all exit 0):

* `select_eleven34`, `prepare_zeroed_inv34`, `write_zeroed_inv34`, `stages34` (AspisRolloverOwnedStages34.lean:44, 71, 90, 131): from the one handler success, selection with count eleven and the next page owned by the pool is `FreshRollover ProgramOwnedZeroed next bump` at start four; the preparation is `(3, none)`; the write stage is the lane write and the 96-byte prefix write, with the fit check of the page read from the page's own data length. Reused unchanged from earlier rounds: `plan_fresh_zeroed29`, `handler_decompose30`, `plan_count30`, `plan_facts30`, `plan_of_source30`, `source_sites_unique30`, `entry_index30`, `unpassed30`, `ne30`, `transfer_metas29`, `entry_length29`.
* `shape34` (AspisRolloverOwnedShape34.lean:31): the execution tree `.call ix (Entry26 ..) [] b w2 true (.seq (Token call) (.seq (atom c w1) (atom w1 w2)))`; `depth34`, `shared34`, `vault34`, `transferChecked34`, `source_sites34`, `receipts34`.
* `rootSuccess34`, `endpoints34`, `nested34`, `scope34`, `tokenEffects34`, `frames34` (AspisRolloverOwnedStatement34.lean; `frames34` at line 127). `Frames4` uses the METAS-form clause at the one Token call (lane and next page are not among the accounts of the TransferChecked instruction) and the fit guards of the two writes, the next page's from its own entry data length (`entry_length29`).
* `deposit_layer1_34 : Statement34` (line 213) and `deposit_layer2_plug34` (line 222; `layer2_of_local26` from `deposit_layer1_34`). Every clause of the conclusion is proved; no clause was false in this mode.

## Item 3: `rollover_owned_witness34` (AspisRolloverOwnedWhole34.lean:59)

On one eleven-account tuple (`Accounts34`: the tables of round 30 except that the next page, index 3, is owned by the pool; its cell image is 8256 zero bytes, `EntryImages34`; the lane at index 255, the current page with 256 roots, the 96-byte prefix write) the theorem gives the finite consistency check `ObsConsistent34` of the observation list, and, under `PoolBorrowCarried`, `poolAccountInfoClone` and `Obs34`: `HandlerSuccess34`, `Antecedent34 ... (OwnedRoot34 c)` (so `Antecedent26 .rollover`, `PageProgramOwned34`) and `CpiFrames26 (OwnedRoot34 c)`, on the same root. Pieces new this round: `Accounts34` and its view lemmas (Tables34), `load_relative34`, `plan_relative34`, `settle_relative34` (the round 30 statements on `Accounts34`), `select_rollover34` (Select34:37), `payer34`, `prepare_rollover34` (Prepare34:45), `write_rollover34`, `OwnedRoot34`, `Obs34`, `ObsConsistent34`, `obs_consistent34` (World34), `sites34`, `token_frame34`, `owned_cpi_frames34`, `owned_antecedent34` (Sites34, Antecedent34), `handler_rollover34`.

Hypotheses by class (PREMISES.md has the full table):

* adopted rows: `Fixed10`, `PubkeyBytesTotality14`, `poolChunksM31_12`, `poolAccountsAt30` (item 13, eleven infos), and inside the final implication `PoolBorrowCarried`, `poolAccountInfoClone`;
* domain conditions and key choices of the tuple: `pool ≠ token`, `Distinct30` (eleven distinct keys), `tokenKey`, `systemKey`, `NonzeroKeyDomain30`, `nonzeroBindings`;
* observations at the tuple's own arguments: `Obs34` (load, selection, plan, settlement, preparation with the next page's borrow, balance and the Rent exemption check at that balance, the two writes, the per-account tables, heights, identifiers). No statement about the behaviour of an opaque function at any other argument.

Not hypotheses: any System builder row or projection, `poolSystemTokenDistinct`, `poolNotSystem`, row S, `zeroLamports`. Unlike the round 30 and 33 tuples the next page is not created in the transaction: its lamports are whatever the tuple's balance table holds, subject to the exemption observation.

## What this round does not establish

The System-created rollover page (round 33, still relative to row S); the owner's answer on row S; the lead's classification of `LastSystemCopyRow33` and the two builder contracts; adoption of anything; transactions with several roots; other execution kinds; P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments; the corrected failed-transaction relation. `Antecedent26`'s source-supplied occurrence `AtSuccessfulSites26` is retained as in round 29. No suspension is lifted.

## Validation

`origin/future-version` merged (already contained in the branch). Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (ordered list in LEAN-PATH.txt, SHA256 `3b1232a43217f861bf52ed1f6cc12444f706e18351ef93b189cc2212480f083a`, the list of round 33). Thirteen new Lean modules, each compiled in its final form against the objects of its final dependencies; every cited attempt exit 0, capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, one job at a time, Lean with one worker and 7000 MiB). Peak RSS at most 4,814,456 KiB, cgroup peak at most 456,818,688 bytes, swap 0, wall time at most 3.14 s. No memory kill, no raised limit. Earlier attempts of changed sources, not cited: `BFIX34-AspisRolloverOwnedStages34-01` and `-02` (exit 1, an import that did not provide `entry_index30`), `BFIX34-AspisRolloverOwnedSelect34-01` and `-02` (exit 1, the final `simp` hit the recursion limit while normalising the zero page; repaired with `-List.reduceReplicate`, attempt 03), `BFIX34-AspisRolloverOwnedPrepare34-01` (exit 1, a residual `if false = true`), `BFIX34-AspisRolloverOwnedAntecedent34-01` and `-02` (exit 1, a missing `open` and a wrong projection). No byte list, tree or hash was evaluated; the zero page is a symbolic `zeroBytes3 8256`. No package-wide build or adversarial suite was run.

## Handoff

Established: the emitted rollover path with the program-owned zeroed preparation makes no System call; `deposit_layer1_34` and `deposit_layer2_plug34`, relative to adopted rows only (the same set as the genesis result of round 29, plus the eleven-account tables); `rollover_owned_witness34`, a one-tuple joint witness of every premise of `deposit_layer1_34`. Added hypotheses: none beyond those listed. Removed against round 33: the System-builder projections, `LastSystemCopyRow33`, `HelperLink31`, row S and `poolSystemTokenDistinct`. Remaining: row S for the System-created page (owner); the lead's classification of the round 33 projections. Delivered in order, nothing stopped before the end.

landing check exits 0.

Status: target not yet established.
