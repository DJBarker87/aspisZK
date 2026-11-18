# Round 10 — deposit Layer 1 statement and one-execution hypothesis witness

18 November 2026. Status: target not yet established.

Part (b) is a compiled **definition of type Prop**, `DepositLayer1Statement10`,
not a proved theorem. Part (c) is proved in the expressly permitted fallback
form: `one_execution_satisfier_except_handler10` establishes **every antecedent
except the emitted handler-success equation**, jointly for one supplied,
real-width execution. `HandlerSuccess10` names that ONE remaining
satisfier-only assumption. No Layer 1 clause is proved by this round, no
sequence result is reinstated, and no suspension is lifted.

The statement precedes the satisfier below. The full statement, all its local
definitions, and the full signatures of every new theorem are included in the
statement appendix at the end of this record, with source line numbers. The
Lean files are the authoritative elaborated terms. Short exact compile and
axiom receipts are in [COMPILES.json](BORROW-FIX-ROUND10-20261118-evidence/COMPILES.json);
the ordered relative search path is [LEAN-PATH.txt](BORROW-FIX-ROUND10-20261118-evidence/LEAN-PATH.txt).

## Basis and scope

Read in full: repository AGENTS.md; the lead's round-7 and round-9 reviews and
round-8 note; the round-8 record; the round-7 record and LAYER1.md; the entire
JOIN-STATEMENT-20261118.md, including sections 3–7; rounds 1 and 3's carried
entry, occurrence copy, amount and stack contracts; round 2's EMITTED-SITES.md.
Round 8's ExistingSamePage source readings are reused, not re-presented as
proofs or repeated inspections. The new positive source-helper proofs below
are identified separately. Round 9 is not redone: `guarded_scope10` is just an
application of `committed_guarded_top9`. No claim about EVERY Pool call in a
full Token implementation subtree is made.

The entry is the emitted deposit HANDLER with an explicit Rent argument and
Solana runtime value; it is not the whole dispatcher. The dispatcher supplies
the accepted stack observation. No rejection fact is taken from the emission.
Clock/Rent dispatch reads, return-data clearing, and other dispatcher paths
are not silently identified with calls in this handler. All events and
states below belong to this one Pool invocation; the Token CPI is an event
inside it, not a second Aspis execution.

## (b) The statement and the physical clauses it would deliver

Source: `lean/refine/AspisDepositLayer1Statement10.lean:171`.
`DepositLayer1Statement10` quantifies pool/token keys, eight SUPPLIED
AccountInfos, instruction data, Rent, input/output Solana runtime values,
carried data/lamport maps, the physical root, its entry instruction, observed
and transaction-level heights, and the entry lane counter. Its exact
antecedent and consequent appear in the appendix. The primary conclusion is:

```lean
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

`LocalPhysical10` is EXACTLY the six successful-root clauses of
`PhysicalTransaction`: `RootSuccess`, `Endpoints4`, `Frames4`, `Nested4`,
`TokenEffects4`, and `Scope4`, all with ancestry `[]` and this execution's
actual `root.pre`/`root.post`. Their statements are imported unchanged.
`Body10` identifies the ordered Token boundary and the three physical write
occurrences. It does not assume any conservation inequality, decoded amount
effect, or successful post-copy validation.

Values shared with Layer 2 are explicit terms: the entire instruction via
`TransferChecked10` (tag 12, U64 little-endian amount, decimals and the four
ordered metas), the supplied entry/suffix/settlement lists, the empty seed
slice, copy indices 0 and 2, the source inputs/append values, and the canonical
vault derivation `vault.pool_v1_vault_token_account_address pool (a 0).key`.
The source authority is account 5, the depositor; it is not confused with the
canonical vault authority. The common PDA term is an argument-determined
SDK derivation, not a comparison of environment-dependent reads in two runs.

A single handler cannot conclude the other transaction clauses: preprocessing
and fee/nonce effects before instruction entry; equality of the transaction's
root-instruction enumeration with all entries; threading between different
roots; transaction-wide receipt-list assembly; commitment/rollback of other
instructions; or the corrected failed-transaction relation. Those concern
multiple invocations or the surrounding transaction and require Layer 2/runtime
premises. No failed transaction is being modelled by this successful-handler
statement. `AllCallsSucceeded root` is its local committed-context assumption.

### Every hypothesis, class, and quoted adopted row

These are the hypotheses of the PROP, not claims discharged by its compilation.
The class labels AD and ED below mean argument-determined and
environment-dependent as in join section 3. RT means a runtime/translation
identification or an explicitly named caller/branch precondition. Each ED row
is instantiated only for this invocation. Universal quantification inside a
row ranges over handles/values in its one interpretation, never two executions.

| Hypothesis (in statement order) | Class | Justification / adopted row quoted |
|---|---|---|
| `Fixed10.1`: `poolPubkeyEq` | AD, SdkTypeModels | “Pubkey (as Array U8 32), Hash, PubkeyError and ProgramError, with their clone/eq/as_ref/create_program_address/new_from_array/to_bytes methods, are faithful models of the pinned crates” (census D:578). Equality is the 32-byte value equality. |
| `Fixed10`: `poolPubkeyBytes` | AD, SdkTypeModels | Same quoted row; successful to_bytes/new_from_array inverse and construction laws, not an assumption of a PDA value. |
| `Fixed10`: `poolAccountMeta` | AD, SdkInstructionBuilders | “new(pubkey,is_signer) sets writable=true; new_readonly sets writable=false.” (census PM:28–29). |
| `Fixed10`: `poolSliceArrayEq`, `poolSliceArrayNe` | AD, CoreArraySliceOps | “The Lean definitions of Array::map, slice/array PartialEq, slice windows, slice first and the RangeFull slice-index operations are the Rust core semantics at the same toolchain, for the instantiations used” (D:584). These are the U8, length-sensitive equations. |
| `Fixed10`: `poolIsOkAnd`, `poolResultOk` | AD, CoreOptionResultCombinators | “are the Rust core/alloc semantics of those items at the extraction toolchain” (D:583; census PM:13,15). |
| `Fixed10`: `poolDeposit10` | AD, CoreOptionResultCombinators | Same quote (PM:11,14,16). The new file records Option unwrap_or_default, Result is_err, and Result and_then, with explicitly supplied trait/closure interpretations. It asserts no success of an Aspis call. |
| `Fixed10`: `poolAsRef10` | AD, SdkTypeModels | D:578 quoted above: as_ref gives the same 32 bytes as to_bytes. Only successful observations are related. |
| `Fixed10`: `poolFind10` | AD, SdkAddressDerivation | “find_program_address / create_program_address / create_with_seed compute the address as SHA-256 of the stated bytes, with the off-curve rule for program addresses (syscall on SBF, SDK code on host)” (R:69). Successful find/create-with-bump projection, ANY seed count; no assumed find success. |
| `Fixed10`: `poolChunks10` | AD, CoreSliceIteratorModel | “behave as the pinned Rust core library” (D:579); P14:17 “CoreSliceIteratorModel (HM-B) new member: slice Chunks”. A fixed logical iterator view relates successful chunks/next returns, with positive chunk size. No allocation outcome is assumed fixed. |
| `entryIx.data.slice = data` | RT, argument identification | Join 4(c): “the emitted entry function applied to e's program id, accounts and instruction data returns what e returned”. This identifies the supplied data, not an extra behavioural row. |
| `pool ≠ token` | caller/domain precondition | Named distinct-program domain for this Pool/legacy Token execution, not an external contract or a conclusion about a rejected branch. |
| injectivity of the eight supplied account keys | caller/domain precondition | Explicit no-alias domain for THIS statement. The source's successful `exact_five_accounts` validates distinct token-role keys; this statement additionally selects an eight-distinct-account execution. No global uniqueness of opaque Rc handles is assumed. |
| `(a 1).owner = pool`, `(a 2).owner = pool` | entry branch/domain preconditions | Explicit Pool-owned lane/page selection. With EntryOwner these are about the entry physical owners; no field is presumed to describe every later state. |
| `SamePageEntry10 root.pre (a 1).key n` | entry branch/domain precondition | 768-byte lane, next_leaf_index bytes 88–95 equal n, n positive, n+1 below 2^64, and n/256=(n+1)/256. These name the ExistingSamePage case on ENTRY data. Successful source selection additionally validates the decoded lane/page rather than trusting an arbitrary header. |
| `NonNative3 token (root.pre (a 6).key)` | Token-domain precondition | SPL-LEGACY-EXEC21: “for an existing, initialized, non-native token account”; this is owner/token, length 165, initialized tag and absent native option. No clean-authority or no-delegate fact is inserted. |
| `PoolBorrowCarried cells` | ED, S2TrustedSdkBorrow | “data-borrow and RefCell guard semantics” (D:479); round-1 corrected form: the successful guard reads the AccountInfo's OWN carried cell. No physical-state parameter or success assertion. |
| `EntryData cells entry root` | RT, EntryData | “for each account handed to a program at the start of an instruction, the data the program sees is that account's actual data at that moment” (owner item 7, adopted 18 November). |
| `EntryLamports lamports entry root` | RT, EntryLamports | “the same, for the account's lamport balance” (owner item 7). |
| `EntryOwner entry root` | RT, EntryOwner | “at entry, the owner field a program sees for each account is that account's actual owner” (owner item 3.2). |
| `poolAccountInfoClone` | ED, S2TrustedSdkBorrow | “AccountInfo::clone is an Rc clone sharing the borrow cells” (R:107). Successful clone returns the same AccountInfo value, not deep-copied data. |
| `ReadMetadata10 cells lamports entry` | ED, S2TrustedSdkBorrow | “Contract: return the value, or abort the instruction” (R:107; census PM:23–25). Each successful data_len/data_is_empty/lamports observation agrees with the carried cell. No SDK success is inferred from the row. |
| `AtSuccessfulSites10`: root/event order and endpoints | RT, join 4(c,d), compiler/translation and runtime | “the calls and writes it makes are e's, in e's order”; “the physical pre-state and post-state that the contracts under I_e speak about are e's actual pre-state and post-state.” SourceSites is a GUARD of this identification, not an assumed source-helper success. |
| `AtSuccessfulSites10`: ONE `copyTwoDataAt` | ED, RuntimeCpi + S2TrustedSdkBorrow | “then copies out by value the owner, lamports and data of accounts passed to that call, by index; the call's error is returned unchanged (no copy on error)”; “The post-state of a call is stated against that pre-state” (R:130,132). Uses the round-1 DATA projection at settlement indices 0 and 2. Join item 9 restricts a returned error to pre-call borrow checks. |
| `AtSuccessfulSites10`: ONE `amountEffectAt` | ED, SPL-LEGACY-EXEC21 | “Transfer to a distinct destination of the same mint subtracts the encoded amount from source and adds it to destination, with checked arithmetic; self-transfer does not create a strict debit.” (AspisVaultAmountEffect3:6–22). It speaks about this selected Token call's own pre/post, never the next Pool execution. |
| `AtSuccessfulSites10`: THREE `WriteAt10` occurrences | ED, AccountWriteBoundary | “after the call, the account's data equals the old data with the stated bytes at the stated offset (or the stated fill) ... every other field of that account and every other account are unchanged; a failed borrow is an error return with nothing changed” (R:9,54). This is the once-per-write specialization of poolWriteData, preserving its explicit bounds/length/success guards. |
| `LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token` | AD, SdkConstant | “constants by value, checked by hash” (R:35; census PM:36). Concrete constant-success observation, not a variable environment value shared between runs. |
| `ReachedInvocation [root] 0 ... root` | RT, source/path identification | Join 4(c): the selected entry is this invocation, including its actual supplied infos. Index 0 is local to the singleton occurrence list. |
| `stackHeightAt ... root depth` | ED, RuntimeStackHeight | “SBF realisation the sol_get_stack_height syscall (invocation depth)” (R:77). Round-3 occurrence form; one observation at this root. |
| `TRANSACTION_LEVEL_STACK_HEIGHT = .ok top`, `top = 1#usize` | AD, SdkConstant | “host realisation is the constant TRANSACTION_LEVEL_STACK_HEIGHT = 1” (R:77). No PlatformWord64 axiom; token-slice addition is proved width-generically. |
| `depth = top` | RT, ACCEPTED check observation | RuntimeStackHeight: “Statements of the form 'accepted implies P' transfer from the emission to the deployed program; statements about rejection at this check do not” (R:77). This handler-local statement takes its dispatcher check-passed observation explicitly; it does not prove that check from handler success. |
| `AllCallsSucceeded root` | RT, RuntimeErrorAborts / committed context | “when a program that was called fails, the whole transaction fails and nothing it did is kept; the calling program never gets the chance to carry on” (join §2, owner item 9). Only this root's subtree is quantified. |
| actual emitted handler success on these arguments | requested source observation | Exactly the success equation in the brief and join 4(c). It is the ONE hypothesis not discharged by the joint satisfier. No source success is hidden in a record field. |

The statement uses none of poolTryBorrowDataBytes, copyOneState, copyTwoData,
poolArithmetic16 or RuntimeAtomic6 as a hypothesis. No Emitted...At link is
applied at two occurrences. `SourceSites10` candidates are results of the
SAME arguments under the SAME interpretation; `source_sites_unique10` only
uses single-valuedness to identify such candidates. It does not compare two
real executions. No System instruction builder or allocation success is fixed
across executions. Definitions and dormant methods in the imported concrete
runtime account for additional externals in conservative axiom closure; their
appearance is not evidence of a reached ExistingSamePage call.

## (c) The joint satisfier and the single remaining equation

Source: `AspisDepositSatisfier10.lean:320`.
`one_execution_satisfier_except_handler10` returns the WHOLE
`HypothesesExceptHandler10` conjunction, plus all three positive write SDK
observations, the actual emitted clone-based settlement reordering, 8/5 slice
widths, and a vault amount 0 before / 1 immediately after the Token call.
`witness_child_reached10` separately certifies a positive, nonempty selected
Token occurrence and both actual copy-index lookups without any source guard.

The witness is parameterized by supplied infos and their opaque handles; it
does not manufacture inhabitants of Rc, RefCell, Ref, or Pubkey. This is a
RELATIVE SDK-success witness in the round-1 sense, not an assertion that the
SDK or deployment actually produced those values. Adopted `Fixed10`,
`PoolBorrowCarried` and clone behaviour remain named row hypotheses, interpreted
once. The other relative SDK successes are explicitly named:

1. `sourceBorrow`, `sourceRead`: account 4's successful guard reads a 165-byte
   initialized non-native Token image with amount 1.
2. `vaultBorrow`, `vaultRead`: account 6's guard reads the corresponding amount-0
   image; its supplied owner is token.
3. `laneBorrow`, `laneRead`: account 1's guard reads 768 bytes with the
   next_leaf_index 1 at bytes 88–95. Header 88 and suffix 672 remain symbolic.
4. `lengths`, `empty`, `balances`: per supplied account (all eight), one
   successful data_len, data_is_empty and lamports observation of its carried
   cells. These prove `ReadMetadata10`, rather than assuming its conclusion.
5. `tokenId`, `heightSdk`, `topSdk`: separate successful observations of the
   fixed legacy Token id, this invocation's stack height 1, and the fixed
   transaction-level height 1.
6. `clone4`, `clone3`, `clone6`, `clone5`, `clone7`: FIVE separately named
   successful AccountInfo clones, in the emitted reordered list's order.
   `settlement_infos10` proves the actual emitted exact_transfer_account_infos
   call returns `[a4,a3,a6,a5,a7]`; the suffix supplied to it is
   `[a3,a4,a5,a6,a7]`.
7. `copySdk`: ONE actual emitted unsigned invoke_copy_two_v1 success, at that
   five-info list, indices 0 and 2, returning SourceCopy10/VaultCopy10. The
   numerical data change is 1→0 / 0→1 and the supplied copied metadata is
   retained. The boundary adapter is literally this external, ignoring only
   the empty signed-seed adapter argument. No arbitrary successful replacement
   function is substituted for the emitted external.
8. `writeLane`, `writeRoot`, `writeFilled`: three distinct positive SDK write
   observations at the chosen lane/append payloads, stated individually.

Each success above is an observation allowed by its quoted adopted row, NOT
another unproved Aspis helper or another desired PhysicalTransaction clause.
The explicit domain conditions are pool≠token, eight distinct keys, lane/page
Pool ownership and vault Token ownership. Input instruction data is the real
80-byte AS8D one-unit wire. Token prefixes of 64 bytes remain symbolic, so
mint/authority fields are not forced to the same fabricated zero Pubkey.
`EntryWorld10` reconstructs ONLY supplied entry accounts from their carried
cells and keeps an ARBITRARY background bank; it does not overwrite unpassed
program accounts with a uniform Token image.

`Chosen10` is total: if this SAME execution has successful SourceSites
snapshots, their unique instruction, next-lane image and root append are
used; otherwise a real-width one-unit instruction/lane/append fallback is
used (root bytes 128–159, filled bytes 56–57). This is necessary to avoid
assuming an unproved source sub-result just to establish other hypotheses.
`chosen_sites10` proves all actual successful candidates identify that same
choice. The source-guard implication may be vacuous when no successful source
snapshots exist; it is NOT evidence of source success. The selected Token
occurrence, actual positive copy SDK equation and amount movement are present
even then. Discharging HandlerSuccess10 would force the actual source branch;
that is deliberately still open.

### Exactly what remains and what would discharge it

The ONE remaining satisfier-only assumption is:

```lean
HandlerSuccess10 pool a rent runtime runtimeOut
-- i.e.
pair_forest.process_pair_forest_deposit_with_runtime_v1
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  pool (EntrySlice10 a) OneData10 rent runtime = .ok (.Ok (),runtimeOut)
```

The already-compiled `handler_of_subresults10` gives a precise sufficient list
of emitted sub-results (with start=3 and count=8):

- load_deposit_inputs_v1 succeeds with inputs;
- select_deposit_page_mode_v1 succeeds with (ExistingSamePage header,3,8);
- plan_deposit_transfer_v1 succeeds with plan;
- settle_deposit_transfer_v1 for that plan succeeds with ((),runtimeOut);
- write_deposit_accounts_v1 at the current-page index, no new page, that
  header and inputs succeeds.

ExistingSamePage preparation itself is proved to return immediately with
(current-page index,none), unchanged runtime, by `prepare_existing10`.
For the remaining list, the first load includes the real master/lane
validation, note commitment and append computation; page selection includes
the real page validation; the plan includes mint, authority, PDA, amount and
checked arithmetic validation; settlement includes exact post-copy delta
validation; final writes include caller bounds and append validation. The
positive clone/copy/write SDK equations alone do NOT prove those sub-results.
`decoded_request_amount10`, `loaded_amount10`, `plan_wire_one10` and the
sequencing theorem are successful-direction source-helper facts only. No
large concrete tree/hash calculation, no fabricated source-success contract,
and no hypothesis carrying the Layer 1 conclusion is used to bypass this work.

No pair of adopted hypotheses was found contradictory. Failed compile
attempts were elaboration/proof-development failures, not compiled
counterexamples to an obligation. Work continued to the joint fallback
satisfier rather than stopping at those failures.

## Verification, axiom audit, and reuse

Ten new Lean files have exact-source exit-0 X21 receipts, including the four
new projections of existing adopted classes. The existing slice/array equality
contract was compiled once because its needed object was missing from all
available reference roots; this is the missing-cache-artifact exception, not
an unchanged regression. No source or object tree was copied or patched.
The source/helper targets were compiled individually before their consumers.
All final theorem/definition axioms were printed. The receipt contains the
literal output, not a claim inferred from theorem names.

[AXIOMS.md](BORROW-FIX-ROUND10-20261118-evidence/AXIOMS.md) lists EVERY external
in the exact final axiom closure with its quoted row. Only propext,
Classical.choice, Quot.sound and pinned external declarations occur in final
exit-0 results. Historical failed attempts can contain Lean's error recovery
sorryAx; none is accepted as a proof or present in the final closure. No new
axiom, sorry/admit, native_decide, ofReduceBool, raised limit or patched
emission/library is committed. Pure helpers use shape/length facts before
small fixed-byte reductions; the 8-byte encoding and numeric constants are
tiny computations, not a recurrence replay.

A census correction was found during this audit: the census counts only
lines beginning `axiom ` and misses `Chunks::next`, which is declared with
`axiom` on a separate line in the SAME installed FunsExternal file
(SHA256 633b0c94ba4a5b7439c2187086a835767dc90170d241ac9fb8119fe58df627ed,
lines 171–176). Its existing row is P14:17, CoreSliceIteratorModel (HM-B),
recorded also among R:64's three Chunks members. poolChunks10 explicitly
includes it. This is a records-only census omission, not a pin change, a
new behaviour adoption, or an unidentified non-emission axiom. The old
census is not edited by this lane.

Pin 25693841f3e, X21. Rechecked installed Pool Funs/Types SHA256:
610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc /
1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8.
The overlay is first on LEAN_PATH, followed by read-only state-rekey, rekey,
vault, vcons and sraw overlays and the committed X21 joint roots. No retired
X20 lane overlay was used. The path-list hash in every receipt hashes this
round's committed LEAN-PATH.txt; entries are ordered and relative to the lane.
Raw logs remain on the build host, referenced under the lane's receipts;
the public receipt contains only the owner-authorized short fields.

Every launch checked HOLD absent, used a new attempt name, and ran one capped
scope at a time: MemoryHigh 6 GiB, MemoryMax 8 GiB, swap max 0. No memory kill,
10-minute stall, heavy arithmetic gate, cold dependency build, package replay
or unchanged compile was run. The earlier missing-import, tuple/uncurry,
namespace, finite-list and local result-destructuring errors were followed
by source changes or the identified missing-object build. Later successful
precursors were reused, not repeated unchanged.

The lead branch was fetched/merged first (already up to date at the start).
After new lead work appeared, merge fca847d99495555a7fa364c6f6a8dcefaa5c064b
incorporated base 4dc1b386c1ca498b1d1662b8e4054739cd9563d2. Only unrelated
RR modules/records changed in that merge, so the verified dependency closure
was reused. The ten authored Lean files and all round records are NEW files;
no previous record, model, Rust, emission or Aeneas file was edited. Mac free
space was checked before EVERY commit/merge, remaining over 160 GiB. No
wallet/key/authority was created, cleaned up or changed. No chain transaction
or deployment was performed; no other lane's process was manipulated.

Landing review is recorded after the record commit. It checks admission and
exact-source compile evidence, not the unproved Layer 1 target.

Out of scope: PROVING the Layer 1 statement (later rounds, clause by clause);
other execution kinds and deposit branches; the verifier's Layer 1 theorem;
STATE-RAW, VAULT-CONFIG and P1-ACC consumers; installing the corrected
failed-transaction relation; deployment observations. No suspension is lifted.

Status: target not yet established.

### Final focused receipts

All swap values are 0; all scopes have the caps stated above. Exact hashes, revisions, axioms and ordered LEAN_PATH entries are in COMPILES.json.

| Module | Attempt | Exit | Wall | Peak RSS KiB |
|---|---|---:|---:|---:|
| AspisDepositLayer1Statement10.lean | BFIX10-statement-06 | 0 | 0:02.08 | 4685948 |
| AspisDepositJointInterface10.lean | BFIX10-interface-09 | 0 | 0:02.41 | 4692744 |
| AspisDepositImages10.lean | BFIX10-images-04 | 0 | 0:01.92 | 4680896 |
| AspisDepositPlan10.lean | BFIX10-plan-04 | 0 | 0:03.15 | 4703004 |
| AspisDepositWire10.lean | BFIX10-wire-05 | 0 | 0:04.03 | 4738688 |
| AspisDepositSatisfier10.lean | BFIX10-satisfier-06 | 0 | 0:02.31 | 4695984 |
| CoreOptionResultCombinators_poolDeposit10.lean | BFIX10-combinators-01 | 0 | 0:03.84 | 2713492 |
| CoreSliceIteratorModel_poolChunks10.lean | BFIX10-chunks-01 | 0 | 0:02.98 | 2713720 |
| SdkAddressDerivation_poolFind10.lean | BFIX10-find-01 | 0 | 0:03.33 | 2713940 |
| SdkTypeModels_poolAsRef10.lean | BFIX10-asref-01 | 0 | 0:02.72 | 2714440 |

## Full statement appendix

This appendix records the exact source-level definitions and theorem
signatures, without proof bodies. `solana` is the local notation for
`processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1`.
Namespaces/opens are those in the linked sources. All the displayed theorem
premises are explicit parameters or named row/caller facts; none is an
unnamed axiom. Helper premises are local equations from which the main
satisfier derives the target hypotheses, not additional assumptions in (b).

The statement file defines the unproved refinement TARGET. The joint-interface
file supplies entry/copy/write and source-sequencing helpers; its prototype
uniform-bank token/boundary fixtures alone are NOT the final satisfier.
Images gives symbolic layout/arithmetic facts. Plan and Wire give local
successful-source parsing/builder facts. Satisfier constructs and proves the
joint relative witness using an arbitrary background bank. The four contract
files encode only successful projections of existing adopted classes.
No helper theorem alone establishes a PhysicalTransaction or the Layer 1
statement; `guarded_scope10` only reuses the existing Layer 2 guarded lemma.

### [AspisDepositLayer1Statement10.lean](../lean/refine/AspisDepositLayer1Statement10.lean)

`EntrySlice10`, source line 39.

```lean
def EntrySlice10 (a : Fin 8 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7] (by scalar_tac)
def SettlementSlice10 (a : Fin 8 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 4,a 3,a 6,a 5,a 7] (by scalar_tac)
def TokenSlice10 (a : Fin 8 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 3,a 4,a 5,a 6,a 7] (by scalar_tac)
```

`SettlementSlice10`, source line 41.

```lean
def SettlementSlice10 (a : Fin 8 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 4,a 3,a 6,a 5,a 7] (by scalar_tac)
def TokenSlice10 (a : Fin 8 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 3,a 4,a 5,a 6,a 7] (by scalar_tac)
```

`TokenSlice10`, source line 43.

```lean
def TokenSlice10 (a : Fin 8 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 3,a 4,a 5,a 6,a 7] (by scalar_tac)
```

`EmptySeeds10`, source line 46.

```lean
def EmptySeeds10 : Slice (Slice (Slice U8)) := Slice.from [] (by scalar_tac)
```

`TransferChecked10`, source line 50.

```lean
def TransferChecked10 (token source mint vault authority : solana_pubkey.Pubkey)
    (amount : U64) (decimals : U8) : Result solana_instruction.Instruction := do
  let bytes ← lift (core.num.U64.to_le_bytes amount)
  let data := Slice.from (12#u8 :: (bytes.val ++ [decimals])) (by
    have width := bytes.length_eq
    simp only [List.length_cons,List.length_append,List.length_nil] at *
    scalar_tac)
  .ok { program_id := token
        accounts := ⟨Array.to_slice (Array.make 4#usize
          [⟨source,false,true⟩,⟨mint,false,false⟩,⟨vault,false,true⟩,⟨authority,true,false⟩])⟩
        data := ⟨data⟩ }
```

`WriteAt10`, source line 64.

```lean
def WriteAt10 (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before after : PhysicalAccountState) : Prop :=
  start.val ≤ stop.val → stop.val - start.val = bytes.val.length →
  stop.val ≤ (before a.key).copied_data.deref.val.length →
  account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()) →
  (after a.key).copied_owner = (before a.key).copied_owner ∧
  (after a.key).copied_lamports = (before a.key).copied_lamports ∧
  (after a.key).copied_data.deref.val =
    (before a.key).copied_data.deref.val.take start.val ++ bytes.val ++
      (before a.key).copied_data.deref.val.drop stop.val ∧
  ∀ key, key ≠ a.key → after key = before key
```

`ReadMetadata10`, source line 78.

```lean
def ReadMetadata10 (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (accounts : Slice solana_account_info.AccountInfo) : Prop :=
  ∀ i a, Slice.index_usize accounts i = .ok a →
    (∀ n, solana_account_info.AccountInfo.data_len a = .ok n → n.val = (cells a.data).val.length) ∧
    (∀ b, solana_account_info.AccountInfo.data_is_empty a = .ok b →
      b = decide ((cells a.data).val = [])) ∧
    (∀ n, solana_account_info.AccountInfo.impl.lamports a = .ok n → n = lamports a.lamports)
```

`Fixed10`, source line 88.

```lean
def Fixed10 : Prop :=
  AspisContracts.SdkTypeModels.poolPubkeyEq ∧
  AspisContracts.SdkTypeModels.poolPubkeyBytes ∧
  AspisContracts.SdkInstructionBuilders.poolAccountMeta ∧
  AspisContracts.CoreArraySliceOps.poolSliceArrayEq ∧
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe ∧
  AspisContracts.CoreOptionResultCombinators.poolIsOkAnd ∧
  AspisContracts.CoreOptionResultCombinators.poolResultOk ∧
  AspisContracts.CoreOptionResultCombinators.poolDeposit10 ∧
  AspisContracts.SdkTypeModels.poolAsRef10 ∧
  AspisContracts.SdkAddressDerivation.poolFind10 ∧
  AspisContracts.CoreSliceIteratorModel.poolChunks10
```

`SamePageEntry10`, source line 104.

```lean
def SamePageEntry10 (before : PhysicalAccountState) (lane : solana_pubkey.Pubkey)
    (n : Nat) : Prop :=
  (before lane).copied_data.deref.val.length = 768 ∧
  littleEndian1 (((before lane).copied_data.deref.val.drop 88).take 8) = n ∧
  0 < n ∧ n + 1 < 2^64 ∧ n / 256 = (n+1) / 256
```

`Body10`, source line 112.

```lean
def Body10 (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (b c w1 w2 w3 : PhysicalAccountState)
    (tokenBody : Execution21) : Execution21 :=
  .seq (.call ix infos signers b c true tokenBody)
    (.seq (.atom c w1) (.seq (.atom w1 w2) (.atom w2 w3)))
```

`LocalPhysical10`, source line 121.

```lean
def LocalPhysical10 (pool token key : solana_pubkey.Pubkey) (root : Execution21) : Prop :=
  root.RootSuccess ∧ Endpoints4 pool token [] root ∧
  Frames4 pool token key [] root ∧ Nested4 pool token [] root ∧
  TokenEffects4 pool token key [] root ∧ Scope4 pool token key [] root
```

`SourceSites10`, source line 129.

```lean
def SourceSites10 (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.DepositInputsV1)
    (header : history.RootPageHeaderV1) (plan : vault.LegacyDepositTransferPlanV1)
    (append : history.RootPageAppendOneV1) : Prop :=
  pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) data = .ok (.Ok inputs) ∧
  pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2)
    inputs.lane inputs.append.root_sequence = .ok (.Ok (.ExistingSamePage header,3#usize,8#usize)) ∧
  pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize = .ok (.Ok plan) ∧
  history.root_page_append_one_v1 header inputs.append.root = .ok append
```

`AtSuccessfulSites10`, source line 145.

```lean
def AtSuccessfulSites10 (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (data : Slice U8)
    (root : Execution21) : Prop :=
  ∀ inputs header plan append, SourceSites10 pool a data inputs header plan append →
  ∃ (b c w1 w2 w3 : PhysicalAccountState) (tokenBody : Execution21)
      (signers : List solana_pubkey.Pubkey) (entryIx : solana_instruction.Instruction),
    entryIx.program_id = pool ∧
    root = .call entryIx (EntrySlice10 a) [] b w3 true
      (Body10 plan.instruction (SettlementSlice10 a) signers b c w1 w2 w3 tokenBody) ∧
    (let child := Execution21.call plan.instruction (SettlementSlice10 a) signers b c true tokenBody
     let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
       account_write.invoke_copy_two_v1 ix infos first second
     AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
       plan.instruction (SettlementSlice10 a) EmptySeeds10 0#usize 2#usize child ∧
     AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0
       plan.instruction (SettlementSlice10 a) child) ∧
    WriteAt10 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c w1 ∧
    WriteAt10 (a 2) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 w2 ∧
    WriteAt10 (a 2) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 w3
```

`DepositLayer1Statement10`, source line 171.

```lean
def DepositLayer1Statement10 : Prop :=
  ∀ (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat),
  Fixed10 →
  entryIx.data.slice = data →
  pool ≠ token → Function.Injective (fun i => (a i).key) →
  (a 1).owner = pool → (a 2).owner = pool →
  SamePageEntry10 root.pre (a 1).key n →
  NonNative3 token (root.pre (a 6).key) →
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
  AspisContracts.EntryData cells (EntrySlice10 a) root →
  AspisContracts.EntryLamports lamports (EntrySlice10 a) root →
  AspisContracts.EntryOwner (EntrySlice10 a) root →
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
  ReadMetadata10 cells lamports (EntrySlice10 a) →
  AtSuccessfulSites10 pool token a data root →
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token →
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (EntrySlice10 a) root →
  AspisContracts.RuntimeStackHeight.stackHeightAt
    (fun _ => processor.runtime_stack_height_v1) [root] 0 entryIx (EntrySlice10 a) root depth →
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top →
  depth = top → top = 1#usize →
  AllCallsSucceeded root →
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (EntrySlice10 a) data rent runtime =
    .ok (.Ok (),runtimeOut) →
  LocalPhysical10 pool token (a 6).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
      (plan : vault.LegacyDepositTransferPlanV1) (append : history.RootPageAppendOneV1),
    SourceSites10 pool a data inputs header plan append ∧
    plan.instruction.program_id = token ∧
    plan.source = (a 4).key ∧ plan.mint = (a 3).key ∧
    plan.vault = (a 6).key ∧ plan.authority = (a 5).key ∧
    plan.amount.val = inputs.amount.val ∧
    TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key
      plan.amount plan.decimals = .ok plan.instruction ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 6).key,bump)
```

`guarded_scope10`, source line 213.

```lean
theorem guarded_scope10 (pool token key : solana_pubkey.Pubkey)
    (t : AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
    (rss : List (List Receipt1))
    (physical : PhysicalTransaction pool token key t rss) (committed : t.1.committed = true) :
    ∀ e ∈ t.1.instructions, GuardedPoolScopesTop9 pool token [] e
```


### [AspisDepositJointInterface10.lean](../lean/refine/AspisDepositJointInterface10.lean)

`InfoCopy10`, source line 18.

```lean
def InfoCopy10 (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (a : solana_account_info.AccountInfo) : account_write.AccountCopyV1 :=
  ⟨a.owner,lamports a.lamports,⟨cells a.data⟩⟩
```

`EntryState10`, source line 24.

```lean
def EntryState10 (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) : PhysicalAccountState := fun key =>
  if h : ∃ i, (a i).key = key then InfoCopy10 cells lamports (a (Classical.choose h)) else base
```

`entry_state_at10`, source line 29.

```lean
theorem entry_state_at10 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (i : Fin 8) :
    EntryState10 a cells lamports base (a i).key = InfoCopy10 cells lamports (a i)
```

`entry_selected10`, source line 41.

```lean
theorem entry_selected10 (a : Fin 8 → solana_account_info.AccountInfo)
    (i : Usize) (b : solana_account_info.AccountInfo)
    (member : Slice.index_usize (EntrySlice10 a) i = .ok b) : ∃ j : Fin 8, b = a j
```

`entry_joint10`, source line 57.

```lean
theorem entry_joint10 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
    (after : PhysicalAccountState) (body : Execution21) :
    let b := EntryState10 a cells lamports base
    let root := Execution21.call ix (EntrySlice10 a) [] b after true body
    AspisContracts.EntryData cells (EntrySlice10 a) root ∧
    AspisContracts.EntryLamports lamports (EntrySlice10 a) root ∧
    AspisContracts.EntryOwner (EntrySlice10 a) root
```

`metadata_joint10`, source line 80.

```lean
theorem metadata_joint10 (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (lengths : ∀ j, solana_account_info.AccountInfo.data_len (a j) = .ok (Slice.len (cells (a j).data)))
    (empty : ∀ j, solana_account_info.AccountInfo.data_is_empty (a j) =
      .ok (decide ((cells (a j).data).val = [])))
    (balances : ∀ j, solana_account_info.AccountInfo.impl.lamports (a j) = .ok (lamports (a j).lamports)) :
    ReadMetadata10 cells lamports (EntrySlice10 a)
```

`Splice10`, source line 100.

```lean
def Splice10 (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState) : PhysicalAccountState := fun key =>
  let xs := (before key).copied_data.deref.val.take start.val ++ bytes.val ++
    (before key).copied_data.deref.val.drop stop.val
  if key = a.key then
    if h : xs.length ≤ Usize.max then {before key with copied_data := ⟨Slice.from xs h⟩}
    else before key
  else before key
```

`write_joint10`, source line 109.

```lean
theorem write_joint10 (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState) :
    WriteAt10 a start stop bytes before (Splice10 a start stop bytes before)
```

`slice_widths10`, source line 132.

```lean
theorem slice_widths10 (a : Fin 8 → solana_account_info.AccountInfo) :
    (EntrySlice10 a).val.length = 8 ∧ (TokenSlice10 a).val.length = 5 ∧
    (SettlementSlice10 a).val.length = 5 ∧
    Slice.index_usize (SettlementSlice10 a) 0#usize = .ok (a 4) ∧
    Slice.index_usize (SettlementSlice10 a) 2#usize = .ok (a 6)
```

`copy_joint10`, source line 142.

```lean
theorem copy_joint10 (a : Fin 8 → solana_account_info.AccountInfo)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (b c : PhysicalAccountState) (body : Execution21)
    (v d : account_write.AccountCopyV1)
    (sdk : account_write.invoke_copy_two_v1 ix (SettlementSlice10 a) 0#usize 2#usize = .ok (.Ok (v,d)))
    (source : v.copied_data.deref = (c (a 4).key).copied_data.deref)
    (vault : d.copied_data.deref = (c (a 6).key).copied_data.deref) :
    let child := Execution21.call ix (SettlementSlice10 a) signers b c true body
    let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
      account_write.invoke_copy_two_v1 ix infos first second
    ReachedCall [child] 0 ix (SettlementSlice10 a) child ∧
    AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
      ix (SettlementSlice10 a) EmptySeeds10 0#usize 2#usize child
```

`token_joint10`, source line 171.

```lean
theorem token_joint10 (a : Fin 8 → solana_account_info.AccountInfo)
    (base : account_write.AccountCopyV1) (token mint authority : solana_pubkey.Pubkey)
    (distinct : (a 4).key ≠ (a 6).key) :
    let ix := transferOne2 token (a 4).key mint (a 6).key authority
    let b := balanceState3 base token (a 4).key (a 6).key 3#u8 0#u8
    let c := balanceState3 base token (a 4).key (a 6).key 2#u8 1#u8
    let child := transferCall3 ix (SettlementSlice10 a) b c
    AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0 ix (SettlementSlice10 a) child
```

`source_sites_unique10`, source line 187.

```lean
theorem source_sites_unique10 (pool : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (data : Slice U8)
    (i j : pair_forest.DepositInputsV1) (h k : history.RootPageHeaderV1)
    (p q : vault.LegacyDepositTransferPlanV1) (x y : history.RootPageAppendOneV1)
    (one : SourceSites10 pool a data i h p x)
    (two : SourceSites10 pool a data j k q y) : i = j ∧ h = k ∧ p = q ∧ x = y
```

`prepare_existing10`, source line 204.

```lean
theorem prepare_existing10 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (header : history.RootPageHeaderV1) (rent : solana_rent.Rent) (runtime : R) :
    pair_forest.prepare_deposit_writable_page_v1 inst pool (EntrySlice10 a) (a 1) (a 2)
      (.ExistingSamePage header) rent runtime =
        .ok (.Ok (pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX,none),runtime)
```

`handler_of_subresults10`, source line 214.

```lean
theorem handler_of_subresults10 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1) (start count : Usize)
    (plan : vault.LegacyDepositTransferPlanV1)
    (load : pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) data = .ok (.Ok inputs))
    (select : pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2)
      inputs.lane inputs.append.root_sequence = .ok (.Ok (.ExistingSamePage header,start,count)))
    (planOk : pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs start count = .ok (.Ok plan))
    (settle : pair_forest.settle_deposit_transfer_v1 inst runtime (EntrySlice10 a) start plan =
      .ok (.Ok (),runtimeOut))
    (writes : pair_forest.write_deposit_accounts_v1 (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX none
      (.ExistingSamePage header) inputs = .ok (.Ok ())) :
    pair_forest.process_pair_forest_deposit_with_runtime_v1 inst pool (EntrySlice10 a) data rent runtime =
      .ok (.Ok (),runtimeOut)
```

`settlement_infos10`, source line 251.

```lean
theorem settlement_infos10 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (back4 back3 back6 back5 back7 : solana_account_info.AccountInfo → Unit)
    (clone4 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 4) = .ok (a 4,back4))
    (clone3 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 3) = .ok (a 3,back3))
    (clone6 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 6) = .ok (a 6,back6))
    (clone5 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 5) = .ok (a 5,back5))
    (clone7 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 7) = .ok (a 7,back7)) :
    ∃ back, vault.exact_transfer_account_infos_v1 (TokenSlice10 a) =
      .ok (.Ok (Array.make 5#usize [a 4,a 3,a 6,a 5,a 7]),back)
```

`CopiesPost10`, source line 270.

```lean
def CopiesPost10 (a : Fin 8 → solana_account_info.AccountInfo)
    (before : PhysicalAccountState) (source vault : account_write.AccountCopyV1) : PhysicalAccountState :=
  fun key => if key = (a 4).key then source else if key = (a 6).key then vault else before key
```

`boundaries_joint10`, source line 277.

```lean
theorem boundaries_joint10 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (entryIx ix : solana_instruction.Instruction) (v d : account_write.AccountCopyV1)
    (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) (filled : Array U8 2#usize)
    (lengths : ∀ j, solana_account_info.AccountInfo.data_len (a j) = .ok (Slice.len (cells (a j).data)))
    (empty : ∀ j, solana_account_info.AccountInfo.data_is_empty (a j) = .ok (decide ((cells (a j).data).val = [])))
    (balances : ∀ j, solana_account_info.AccountInfo.impl.lamports (a j) = .ok (lamports (a j).lamports))
    (copySdk : account_write.invoke_copy_two_v1 ix (SettlementSlice10 a) 0#usize 2#usize = .ok (.Ok (v,d)))
    (heightSdk : processor.runtime_stack_height_v1 = .ok (1#usize)) :
    let b := EntryState10 a cells lamports base
    let c := CopiesPost10 a b v d
    let w1 := Splice10 (a 1) 0#usize 768#usize (Array.to_slice lane) c
    let w2 := Splice10 (a 2) 128#usize 160#usize (Array.to_slice pageRoot) w1
    let w3 := Splice10 (a 2) 56#usize 58#usize (Array.to_slice filled) w2
    let child := Execution21.call ix (SettlementSlice10 a) [] b c true (.atom b c)
    let root := Execution21.call entryIx (EntrySlice10 a) [] b w3 true
      (Body10 ix (SettlementSlice10 a) [] b c w1 w2 w3 (.atom b c))
    let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
      account_write.invoke_copy_two_v1 ix infos first second
    (AspisContracts.EntryData cells (EntrySlice10 a) root ∧
      AspisContracts.EntryLamports lamports (EntrySlice10 a) root ∧
      AspisContracts.EntryOwner (EntrySlice10 a) root) ∧
    ReadMetadata10 cells lamports (EntrySlice10 a) ∧
    (ReachedCall [child] 0 ix (SettlementSlice10 a) child ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
        ix (SettlementSlice10 a) EmptySeeds10 0#usize 2#usize child) ∧
    WriteAt10 (a 1) 0#usize 768#usize (Array.to_slice lane) c w1 ∧
    WriteAt10 (a 2) 128#usize 160#usize (Array.to_slice pageRoot) w1 w2 ∧
    WriteAt10 (a 2) 56#usize 58#usize (Array.to_slice filled) w2 w3 ∧
    ReachedInvocation [root] 0 entryIx (EntrySlice10 a) root ∧
    AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => processor.runtime_stack_height_v1)
      [root] 0 entryIx (EntrySlice10 a) root (1#usize) ∧
    AspisRefine.BorrowFix6Corrected.AllCallsSucceeded root
```


### [AspisDepositImages10.lean](../lean/refine/AspisDepositImages10.lean)

`TokenImage10`, source line 15.

```lean
def TokenImage10 (base : account_write.AccountCopyV1) (token : solana_pubkey.Pubkey) (headBytes : Array U8 64#usize) (n : U8) :
    account_write.AccountCopyV1 :=
  {base with copied_owner := token, copied_data := ⟨Slice.from
    (headBytes.val ++ [n] ++ List.replicate 43 (0#u8) ++
      [1#u8] ++ List.replicate 56 (0#u8)) (by
        simp only [headBytes.length_eq,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
        scalar_tac)⟩}
```

`token_image_amount10`, source line 23.

```lean
theorem token_image_amount10 (base : account_write.AccountCopyV1)
    (token : solana_pubkey.Pubkey) (headBytes : Array U8 64#usize) (n : U8) :
    NonNative3 token (TokenImage10 base token headBytes n) ∧
      vaultAmount1 (TokenImage10 base token headBytes n) = some n.val
```

`LaneCounter10`, source line 62.

```lean
def LaneCounter10 (header : Array U8 88#usize) (tail : Array U8 672#usize) : Slice U8 :=
  Slice.from (header.val ++ (1#u8 :: List.replicate 7 (0#u8)) ++ tail.val) (by
    have h := header.length_eq
    have t := tail.length_eq
    simp only [List.length_append,List.length_cons,List.length_replicate] at *
    scalar_tac)
```

`lane_counter10`, source line 69.

```lean
theorem lane_counter10 (header : Array U8 88#usize) (tail : Array U8 672#usize) :
    (LaneCounter10 header tail).val.length = 768 ∧
    littleEndian1 (((LaneCounter10 header tail).val.drop 88).take 8) = 1
```

`little_endian_bound10`, source line 80.

```lean
theorem little_endian_bound10 (bytes : List U8) : littleEndian1 bytes < 256^bytes.length
```

`unchanged_transfer10`, source line 91.

```lean
theorem unchanged_transfer10 (token src dst key : solana_pubkey.Pubkey)
    (amount : Nat) (different : src ≠ dst) (ks : key ≠ src) (kd : key ≠ dst)
    (before : account_write.AccountCopyV1) (domain : NonNative3 token before) :
    RawEffect3 (.transfer src dst amount) key before before
```


### [AspisDepositPlan10.lean](../lean/refine/AspisDepositPlan10.lean)

`AmountArray10`, source line 16.

```lean
def AmountArray10 (n : U8) : Array U8 8#usize :=
  Array.make 8#usize [n,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
```

`token_array_slice10`, source line 19.

```lean
theorem token_array_slice10 {N : Usize} (a : Array U8 N) :
    vault.token_array N (Array.to_slice a) = .ok (.Ok a)
```

`amount_slice10`, source line 24.

```lean
theorem amount_slice10 (base : account_write.AccountCopyV1)
    (token : solana_pubkey.Pubkey) (headBytes : Array U8 64#usize) (n : U8) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (TokenImage10 base token headBytes n).copied_data.deref
      {start := vault.TOKEN_ACCOUNT_AMOUNT_OFFSET, «end» := vault.TOKEN_ACCOUNT_DELEGATE_OFFSET} =
      .ok (Array.to_slice (AmountArray10 n))
```

`OneData10`, source line 38.

```lean
def OneData10 : Slice U8 := Slice.from
  ([65#u8,83#u8,56#u8,68#u8,1#u8,0#u8,0#u8,0#u8] ++
    List.replicate 32 (0#u8) ++ [1#u8,0#u8,0#u8,0#u8] ++
    List.replicate 4 (0#u8) ++ List.replicate 32 (0#u8)) (by simp; scalar_tac)
```

`RequestAmount10`, source line 43.

```lean
def RequestAmount10 : Array U8 4#usize := Array.make 4#usize [1#u8,0#u8,0#u8,0#u8]
```

`copy_array_slice10`, source line 45.

```lean
theorem copy_array_slice10 {N : Usize} (a : Array U8 N) :
    core.array.TryFromArrayCopySlice.try_from N core.marker.CopyU8 (Array.to_slice a) = .ok (.Ok a)
```

`request_amount_slice10`, source line 49.

```lean
theorem request_amount_slice10 :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) OneData10
      {start := deposit_transport.INSTRUCTION_AMOUNT_OFFSET, «end» := 44#usize} =
      .ok (Array.to_slice RequestAmount10)
```

`mapped_source_ok10`, source line 58.

```lean
theorem mapped_source_ok10 {T E E' F : Type}
    (inst : core.ops.function.FnOnce F E E') (source : Result (core.result.Result T E))
    (r : core.result.Result T E) (f : F) (value : T)
    (observed : source = .ok r)
    (mapped : core.result.Result.map_err inst r f = .ok (.Ok value)) :
    source = .ok (.Ok value)
```

`map_ok10`, source line 74.

```lean
theorem map_ok10 {T E E' F : Type} (inst : core.ops.function.FnOnce F E E') (f : F) (value : T) :
    core.result.Result.map_err inst (.Ok value : core.result.Result T E) f = .ok (.Ok value)
```

`try_ok10`, source line 77.

```lean
theorem try_ok10 {T E : Type} (value : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok value : core.result.Result T E) = .ok (.Continue value)
```

`request_scalar10`, source line 80.

```lean
theorem request_scalar10 : core.num.U32.from_le_bytes RequestAmount10 = 1#u32
```

`decoded_request_amount10`, source line 82.

```lean
theorem decoded_request_amount10 (request : deposit.DepositRequestV1)
    (success : pair_forest.decode_pair_forest_deposit_instruction_v1 OneData10 = .ok (.Ok request)) :
    request.amount = 1#u32
```

`loaded_amount10`, source line 97.

```lean
theorem loaded_amount10 (pool : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1)
    (success : pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) OneData10 = .ok (.Ok inputs)) :
    inputs.amount = 1#u32
```


### [AspisDepositWire10.lean](../lean/refine/AspisDepositWire10.lean)

`push_values10`, source line 14.

```lean
theorem push_values10 {T : Type} (v out : alloc.vec.Vec T) (x : T)
    (success : alloc.vec.Vec.push v x = .ok out) : out.val = v.val ++ [x]
```

`extend_bytes10`, source line 24.

```lean
theorem extend_bytes10 (v out : alloc.vec.Vec U8) (bytes : Slice U8)
    (success : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v bytes = .ok out) :
    out.val = v.val ++ bytes.val
```

`decode_built_one10`, source line 38.

```lean
theorem decode_built_one10 (token src mint dst authority : solana_pubkey.Pubkey)
    (metas : alloc.vec.Vec solana_instruction.account_meta.AccountMeta) (decimals : U8)
    (first middle out : alloc.vec.Vec U8)
    (metaValues : metas.val = [⟨src,false,true⟩,⟨mint,false,false⟩,⟨dst,false,true⟩,⟨authority,true,false⟩])
    (beginOk : alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 10#usize) 12#u8 = .ok first)
    (extendOk : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 first (Array.to_slice (AmountArray10 1#u8)) = .ok middle)
    (lastOk : alloc.vec.Vec.push middle decimals = .ok out) :
    instructionOp3 ({program_id := token,accounts := metas,data := out},[]) = some (.transfer src dst 1)
```

`exact_five10`, source line 55.

```lean
theorem exact_five10 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    vault.exact_five_accounts (TokenSlice10 a) =
      .ok (.Ok (Array.make 5#usize [a 3,a 4,a 5,a 6,a 7]),fun _ => ())
```

`promote_one10`, source line 63.

```lean
theorem promote_one10 : core.convert.num.FromU64U32.from (1#u32) = 1#u64
```

`encoded_one10`, source line 64.

```lean
theorem encoded_one10 : core.num.U64.to_le_bytes (1#u64) = AmountArray10 (1#u8)
```

`identity_wire_one10`, source line 84.

```lean
theorem identity_wire_one10 (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (plan : vault.LegacyDepositTransferPlanV1)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metaRow : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (success : vault.plan_legacy_deposit_transfer_from_identity_v1 pool (a 0).key identity
      (TokenSlice10 a) 1#u32 = .ok (.Ok plan)) :
    plan.instruction.program_id = token ∧
    instructionOp3 (plan.instruction,[]) = some (.transfer (a 4).key (a 6).key 1)
```

`token_end10`, source line 117.

```lean
theorem token_end10 : Usize.wrapping_add (3#usize) (5#usize) = 8#usize
```

`token_suffix10`, source line 124.

```lean
theorem token_suffix10 (a : Fin 8 → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (EntrySlice10 a) {start := 3#usize, «end» := 8#usize} = .ok (TokenSlice10 a)
```

`plan_wire_one10`, source line 130.

```lean
theorem plan_wire_one10 (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (inputs : pair_forest.DepositInputsV1) (plan : vault.LegacyDepositTransferPlanV1)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metaRow : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (amountOne : inputs.amount = 1#u32)
    (success : pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize = .ok (.Ok plan)) :
    plan.instruction.program_id = token ∧
    instructionOp3 (plan.instruction,[]) = some (.transfer (a 4).key (a 6).key 1)
```


### [AspisDepositSatisfier10.lean](../lean/refine/AspisDepositSatisfier10.lean)

`Snapshot10`, source line 15.

```lean
abbrev Snapshot10 := pair_forest.DepositInputsV1 × history.RootPageHeaderV1 ×
  vault.LegacyDepositTransferPlanV1 × history.RootPageAppendOneV1
```

`SnapshotExists10`, source line 18.

```lean
def SnapshotExists10 (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo) : Prop :=
  ∃ s : Snapshot10, SourceSites10 pool a OneData10 s.1 s.2.1 s.2.2.1 s.2.2.2
```

`Chosen10`, source line 24.

```lean
def Chosen10 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) :
    solana_instruction.Instruction × Array U8 768#usize × history.RootPageAppendOneV1 :=
  if h : SnapshotExists10 pool a then
    let s := Classical.choose h
    (s.2.2.1.instruction,s.1.next_lane_image,s.2.2.2)
  else
    (transferOne2 token (a 4).key (a 3).key (a 6).key (a 5).key,lane,
      ⟨128#usize,160#usize,pageRoot,56#usize,58#usize,Array.make 2#usize [3#u8,0#u8]⟩)
```

`chosen_sites10`, source line 34.

```lean
theorem chosen_sites10 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize)
    (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
    (plan : vault.LegacyDepositTransferPlanV1) (append : history.RootPageAppendOneV1)
    (source : SourceSites10 pool a OneData10 inputs header plan append) :
    Chosen10 pool token a lane pageRoot = (plan.instruction,inputs.next_lane_image,append)
```

`chosen_wire10`, source line 47.

```lean
theorem chosen_wire10 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metaRow : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token) :
    (Chosen10 pool token a lane pageRoot).1.program_id = token ∧
    instructionOp3 ((Chosen10 pool token a lane pageRoot).1,[]) = some (.transfer (a 4).key (a 6).key 1)
```

`EntryInstruction10`, source line 64.

```lean
def EntryInstruction10 (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo) :
    solana_instruction.Instruction :=
  { program_id := pool
    accounts := ⟨Array.to_slice (Array.make 8#usize
      [⟨(a 0).key,(a 0).is_signer,(a 0).is_writable⟩,
       ⟨(a 1).key,(a 1).is_signer,(a 1).is_writable⟩,
       ⟨(a 2).key,(a 2).is_signer,(a 2).is_writable⟩,
       ⟨(a 3).key,(a 3).is_signer,(a 3).is_writable⟩,
       ⟨(a 4).key,(a 4).is_signer,(a 4).is_writable⟩,
       ⟨(a 5).key,(a 5).is_signer,(a 5).is_writable⟩,
       ⟨(a 6).key,(a 6).is_signer,(a 6).is_writable⟩,
       ⟨(a 7).key,(a 7).is_signer,(a 7).is_writable⟩])⟩
    data := ⟨OneData10⟩ }
```

`PutData10`, source line 78.

```lean
def PutData10 (base : account_write.AccountCopyV1) (bytes : Slice U8) : account_write.AccountCopyV1 :=
  {base with copied_data := ⟨bytes⟩}
```

`amount_from_data10`, source line 81.

```lean
theorem amount_from_data10 (base tokenBase : account_write.AccountCopyV1)
    (token : solana_pubkey.Pubkey) (headBytes : Array U8 64#usize) (n : U8)
    (same : base.copied_data.deref = (TokenImage10 tokenBase token headBytes n).copied_data.deref) :
    vaultAmount1 base = some n.val
```

`EntryWorld10`, source line 91.

```lean
def EntryWorld10 (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState) : PhysicalAccountState := fun key =>
  if h : ∃ i, (a i).key = key then InfoCopy10 cells lamports (a (Classical.choose h)) else rest key
```

`entry_world_at10`, source line 95.

```lean
theorem entry_world_at10 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState) (i : Fin 8) :
    EntryWorld10 a cells lamports rest (a i).key = InfoCopy10 cells lamports (a i)
```

`entry_world_rows10`, source line 104.

```lean
theorem entry_world_rows10 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (ix : solana_instruction.Instruction) (after : PhysicalAccountState) (body : Execution21) :
    let root := Execution21.call ix (EntrySlice10 a) [] (EntryWorld10 a cells lamports rest) after true body
    AspisContracts.EntryData cells (EntrySlice10 a) root ∧
    AspisContracts.EntryLamports lamports (EntrySlice10 a) root ∧
    AspisContracts.EntryOwner (EntrySlice10 a) root
```

`entry_read10`, source line 123.

```lean
theorem entry_read10 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (j : Fin 8) (guard release bytes)
    (borrow : solana_account_info.AccountInfo.try_borrow_data (a j) = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes) :
    (EntryWorld10 a cells lamports rest (a j).key).copied_data.deref = bytes
```

`transfer_one_observations10`, source line 135.

```lean
theorem transfer_one_observations10 (token src dst : solana_pubkey.Pubkey) (different : src ≠ dst)
    (b c : PhysicalAccountState)
    (beforeSource : vaultAmount1 (b src) = some 1) (beforeVault : vaultAmount1 (b dst) = some 0)
    (afterSource : vaultAmount1 (c src) = some 0) (afterVault : vaultAmount1 (c dst) = some 1)
    (frame : ∀ key, key ≠ src → key ≠ dst → c key = b key) :
    ∀ key, NonNative3 token (b key) → RawEffect3 (.transfer src dst 1) key (b key) (c key)
```

`SourceCopy10`, source line 155.

```lean
def SourceCopy10 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (headBytes : Array U8 64#usize) : account_write.AccountCopyV1 :=
  PutData10 (InfoCopy10 cells lamports (a 4)) (TokenImage10 base token headBytes 0#u8).copied_data.deref
```

`VaultCopy10`, source line 160.

```lean
def VaultCopy10 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (headBytes : Array U8 64#usize) : account_write.AccountCopyV1 :=
  PutData10 (InfoCopy10 cells lamports (a 6)) (TokenImage10 base token headBytes 1#u8).copied_data.deref
```

`CpiAfter10`, source line 165.

```lean
def CpiAfter10 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) : PhysicalAccountState :=
  CopiesPost10 a (EntryWorld10 a cells lamports rest)
    (SourceCopy10 token a cells lamports base sourceHead) (VaultCopy10 token a cells lamports base vaultHead)
```

`LaneAfter10`, source line 171.

```lean
def LaneAfter10 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) : PhysicalAccountState :=
  Splice10 (a 1) 0#usize 768#usize (Array.to_slice (Chosen10 pool token a lane pageRoot).2.1)
    (CpiAfter10 token a cells lamports base rest sourceHead vaultHead)
```

`PageRootAfter10`, source line 177.

```lean
def PageRootAfter10 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) : PhysicalAccountState :=
  let append := (Chosen10 pool token a lane pageRoot).2.2
  Splice10 (a 2) append.root_start append.root_end (Array.to_slice append.root_bytes)
    (LaneAfter10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot)
```

`FinalAfter10`, source line 184.

```lean
def FinalAfter10 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) : PhysicalAccountState :=
  let append := (Chosen10 pool token a lane pageRoot).2.2
  Splice10 (a 2) append.filled_start append.filled_end (Array.to_slice append.filled_bytes)
    (PageRootAfter10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot)
```

`WitnessRoot10`, source line 191.

```lean
def WitnessRoot10 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) : Execution21 :=
  let b := EntryWorld10 a cells lamports rest
  let c := CpiAfter10 token a cells lamports base rest sourceHead vaultHead
  let w1 := LaneAfter10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot
  let w2 := PageRootAfter10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot
  let w3 := FinalAfter10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot
  .call (EntryInstruction10 pool a) (EntrySlice10 a) [] b w3 true
    (Body10 (Chosen10 pool token a lane pageRoot).1 (SettlementSlice10 a) [(a 5).key]
      b c w1 w2 w3 (.atom b c))
```

`HandlerSuccess10`, source line 205.

```lean
def HandlerSuccess10 (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) : Prop :=
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (EntrySlice10 a) OneData10 rent runtime =
    .ok (.Ok (),runtimeOut)
```

`HypothesesExceptHandler10`, source line 212.

```lean
def HypothesesExceptHandler10 (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (cells : PoolCellBytes)
    (lamports : PoolCellLamports) (root : Execution21) : Prop :=
  Fixed10 ∧ (EntryInstruction10 pool a).data.slice = OneData10 ∧
  pool ≠ token ∧ Function.Injective (fun i => (a i).key) ∧
  (a 1).owner = pool ∧ (a 2).owner = pool ∧
  SamePageEntry10 root.pre (a 1).key 1 ∧
  NonNative3 token (root.pre (a 6).key) ∧
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells ∧
  AspisContracts.EntryData cells (EntrySlice10 a) root ∧
  AspisContracts.EntryLamports lamports (EntrySlice10 a) root ∧
  AspisContracts.EntryOwner (EntrySlice10 a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (EntrySlice10 a) ∧
  AtSuccessfulSites10 pool token a OneData10 root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  ReachedInvocation [root] 0 (EntryInstruction10 pool a) (EntrySlice10 a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => processor.runtime_stack_height_v1)
    [root] 0 (EntryInstruction10 pool a) (EntrySlice10 a) root (1#usize) ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok (1#usize) ∧
  (1#usize) = 1#usize ∧ (1#usize) = 1#usize ∧ AllCallsSucceeded root
```

`WriteSuccesses10`, source line 236.

```lean
def WriteSuccesses10 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) : Prop :=
  let site := Chosen10 pool token a lane pageRoot
  account_write.write_account_data_v1 (a 1) 0#usize 768#usize (Array.to_slice site.2.1) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 2) site.2.2.root_start site.2.2.root_end
    (Array.to_slice site.2.2.root_bytes) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 2) site.2.2.filled_start site.2.2.filled_end
    (Array.to_slice site.2.2.filled_bytes) = .ok (.Ok ())
```

`sites_joint10`, source line 248.

```lean
theorem sites_joint10 (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metaRow : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (beforeSource : vaultAmount1 (EntryWorld10 a cells lamports rest (a 4).key) = some 1)
    (beforeVault : vaultAmount1 (EntryWorld10 a cells lamports rest (a 6).key) = some 0)
    (copySdk : account_write.invoke_copy_two_v1 (Chosen10 pool token a lane pageRoot).1
      (SettlementSlice10 a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 token a cells lamports base sourceHead,VaultCopy10 token a cells lamports base vaultHead))) :
    AtSuccessfulSites10 pool token a OneData10
      (WitnessRoot10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot)
```

`one_execution_satisfier_except_handler10`, source line 320.

```lean
theorem one_execution_satisfier_except_handler10
    (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize)
    (laneHeader : Array U8 88#usize) (laneTail : Array U8 672#usize)
    (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize)
    (fixed : Fixed10) (programsDifferent : pool ≠ token)
    (unique : Function.Injective (fun i => (a i).key))
    (laneOwner : (a 1).owner = pool) (pageOwner : (a 2).owner = pool)
    (vaultOwner : (a 6).owner = token)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (sourceGuard vaultGuard laneGuard : core.cell.Ref (Slice U8))
    (sourceRelease vaultRelease laneRelease :
      core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (sourceBorrow : solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok sourceGuard,sourceRelease))
    (sourceRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref sourceGuard =
      .ok (TokenImage10 base token sourceHead 1#u8).copied_data.deref)
    (vaultBorrow : solana_account_info.AccountInfo.try_borrow_data (a 6) = .ok (.Ok vaultGuard,vaultRelease))
    (vaultRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref vaultGuard =
      .ok (TokenImage10 base token vaultHead 0#u8).copied_data.deref)
    (laneBorrow : solana_account_info.AccountInfo.try_borrow_data (a 1) = .ok (.Ok laneGuard,laneRelease))
    (laneRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref laneGuard = .ok (LaneCounter10 laneHeader laneTail))
    (lengths : ∀ j, solana_account_info.AccountInfo.data_len (a j) = .ok (Slice.len (cells (a j).data)))
    (empty : ∀ j, solana_account_info.AccountInfo.data_is_empty (a j) = .ok (decide ((cells (a j).data).val = [])))
    (balances : ∀ j, solana_account_info.AccountInfo.impl.lamports (a j) = .ok (lamports (a j).lamports))
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (heightSdk : processor.runtime_stack_height_v1 = .ok (1#usize))
    (topSdk : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok (1#usize))
    (back4 back3 back6 back5 back7 : solana_account_info.AccountInfo → Unit)
    (clone4 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 4) = .ok (a 4,back4))
    (clone3 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 3) = .ok (a 3,back3))
    (clone6 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 6) = .ok (a 6,back6))
    (clone5 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 5) = .ok (a 5,back5))
    (clone7 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 7) = .ok (a 7,back7))
    (copySdk : account_write.invoke_copy_two_v1 (Chosen10 pool token a lane pageRoot).1
      (SettlementSlice10 a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 token a cells lamports base sourceHead,VaultCopy10 token a cells lamports base vaultHead)))
    (writeLane : account_write.write_account_data_v1 (a 1) 0#usize 768#usize
      (Array.to_slice (Chosen10 pool token a lane pageRoot).2.1) = .ok (.Ok ()))
    (writeRoot : account_write.write_account_data_v1 (a 2)
      (Chosen10 pool token a lane pageRoot).2.2.root_start (Chosen10 pool token a lane pageRoot).2.2.root_end
      (Array.to_slice (Chosen10 pool token a lane pageRoot).2.2.root_bytes) = .ok (.Ok ()))
    (writeFilled : account_write.write_account_data_v1 (a 2)
      (Chosen10 pool token a lane pageRoot).2.2.filled_start (Chosen10 pool token a lane pageRoot).2.2.filled_end
      (Array.to_slice (Chosen10 pool token a lane pageRoot).2.2.filled_bytes) = .ok (.Ok ())) :
    let root := WitnessRoot10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot
    HypothesesExceptHandler10 pool token a cells lamports root ∧
    WriteSuccesses10 pool token a lane pageRoot ∧
    (∃ back, vault.exact_transfer_account_infos_v1 (TokenSlice10 a) =
      .ok (.Ok (Array.make 5#usize [a 4,a 3,a 6,a 5,a 7]),back)) ∧
    (EntrySlice10 a).val.length = 8 ∧ (SettlementSlice10 a).val.length = 5 ∧
    vaultAmount1 (root.pre (a 6).key) = some 0 ∧
    vaultAmount1 (CpiAfter10 token a cells lamports base rest sourceHead vaultHead (a 6).key) = some 1
```

`witness_child_reached10`, source line 423.

```lean
theorem witness_child_reached10 (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) :
    let b := EntryWorld10 a cells lamports rest
    let c := CpiAfter10 token a cells lamports base rest sourceHead vaultHead
    let ix := (Chosen10 pool token a lane pageRoot).1
    let child := Execution21.call ix (SettlementSlice10 a) [(a 5).key] b c true (.atom b c)
    ReachedCall [child] 0 ix (SettlementSlice10 a) child ∧
    Slice.index_usize (SettlementSlice10 a) 0#usize = .ok (a 4) ∧
    Slice.index_usize (SettlementSlice10 a) 2#usize = .ok (a 6)
```


### [CoreOptionResultCombinators_poolDeposit10.lean](../lean/refine/contracts/CoreOptionResultCombinators_poolDeposit10.lean)

`_root_.AspisContracts.CoreOptionResultCombinators.poolDeposit10`, source line 11.

```lean
def _root_.AspisContracts.CoreOptionResultCombinators.poolDeposit10 : Prop :=
  (∀ (T : Type) (inst : core.default.Default T) (x : Option T),
    core.option.Option.unwrap_or_default inst x =
      match x with | some v => .ok v | none => inst.default) ∧
  (∀ (T E : Type) (r : core.result.Result T E),
    core.result.Result.is_err r = .ok (match r with | .Ok _ => false | .Err _ => true)) ∧
  (∀ (T E U F : Type) (inst : core.ops.function.FnOnce F T (core.result.Result U E))
      (r : core.result.Result T E) (f : F),
    core.result.Result.and_then inst r f =
      match r with | .Ok v => inst.call_once f v | .Err e => .ok (.Err e))
```


### [CoreSliceIteratorModel_poolChunks10.lean](../lean/refine/contracts/CoreSliceIteratorModel_poolChunks10.lean)

`_root_.AspisContracts.CoreSliceIteratorModel.poolChunks10`, source line 12.

```lean
def _root_.AspisContracts.CoreSliceIteratorModel.poolChunks10 : Prop :=
  ∃ view : core.slice.iter.Chunks U8 → List U8 × Nat,
    (∀ bytes size iter, 0 < size.val →
      core.slice.Slice.chunks bytes size = .ok iter → view iter = (bytes.val,size.val)) ∧
    (∀ iter answer next, 0 < (view iter).2 →
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next iter = .ok (answer,next) →
      (view next).1 = (view iter).1.drop (view iter).2 ∧
      (view next).2 = (view iter).2 ∧
      match answer with
      | none => (view iter).1 = []
      | some part => (view iter).1 ≠ [] ∧ part.val = (view iter).1.take (view iter).2)
```


### [SdkAddressDerivation_poolFind10.lean](../lean/refine/contracts/SdkAddressDerivation_poolFind10.lean)

`_root_.AspisContracts.SdkAddressDerivation.poolFind10`, source line 11.

```lean
def _root_.AspisContracts.SdkAddressDerivation.poolFind10 : Prop :=
  ∀ seeds program key bump,
    solana_pubkey.Pubkey.find_program_address seeds program = .ok (key,bump) →
    ∀ extended,
    extended.val = seeds.val ++ [Array.to_slice (Array.make 1#usize [bump])] →
    solana_pubkey.Pubkey.create_program_address extended program = .ok (.Ok key)
```


### [SdkTypeModels_poolAsRef10.lean](../lean/refine/contracts/SdkTypeModels_poolAsRef10.lean)

`_root_.AspisContracts.SdkTypeModels.poolAsRef10`, source line 9.

```lean
def _root_.AspisContracts.SdkTypeModels.poolAsRef10 : Prop :=
  ∀ key bytes, solana_pubkey.Pubkey.to_bytes key = .ok bytes →
    solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref key = .ok (Array.to_slice bytes)
```


### Imported once-only contract expansions

These predicates are reused unchanged. EntryOwner is resolved by the installed X21 EntryOwnerX21 module; its adopted owner-only predicate is shown here from the repository contract of record.

`contracts/S2TrustedSdkBorrow_PoolBorrowCarried.lean:14` (reused).

```lean
def _root_.AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried
    (cellBytes : PoolCellBytes) : Prop :=
  ∀ a guard release bytes,
    solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok guard, release) →
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes →
    bytes = cellBytes a.data
```

`contracts/EntryData.lean:11` (reused).

```lean
def _root_.AspisContracts.EntryData (cellBytes : PoolCellBytes)
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ∀ i a, Slice.index_usize accounts i = .ok a →
    cellBytes a.data = (root.pre a.key).copied_data.deref
```

`contracts/EntryLamports.lean:11` (reused).

```lean
def _root_.AspisContracts.EntryLamports (cellLamports : PoolCellLamports)
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ∀ i a, Slice.index_usize accounts i = .ok a →
    cellLamports a.lamports = (root.pre a.key).copied_lamports
```

`contracts/EntryOwner.lean:17` (reused).

```lean
def _root_.AspisContracts.EntryOwner
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ∀ (i : Usize) (a : solana_account_info.AccountInfo),
    Slice.index_usize accounts i = .ok a → (root.pre a.key).copied_owner = a.owner
```

`contracts/S2TrustedSdkBorrow_poolAccountInfoClone.lean:11` (reused).

```lean
def _root_.AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone : Prop :=
  ∀ a b back, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone a =
    .ok (b,back) → b = a
```

`contracts/RuntimeCpi_S2TrustedSdkBorrow_copyTwoDataAt.lean:11` (reused).

```lean
def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt
    (execute : Nat → SignedCopyTwoSemantics) (calls : List Execution21) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (first second : Usize) (root : Execution21) : Prop :=
  ReachedCall calls n ix infos root → ∀ v d a b,
    execute n ix infos seeds first second = .ok (.Ok (v,d)) →
    Slice.index_usize infos first = .ok a →
    Slice.index_usize infos second = .ok b →
    v.copied_data.deref = (root.post a.key).copied_data.deref ∧
    d.copied_data.deref = (root.post b.key).copied_data.deref
```

`contracts/SPL_LEGACY_EXEC21_amountEffectAt.lean:11` (reused).

```lean
def _root_.AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt
    (token : solana_pubkey.Pubkey) (calls : List Execution21) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (root : Execution21) : Prop :=
  ReachedCall calls n ix infos root → ix.program_id = token →
  ∀ key, NonNative3 token (root.pre key) →
    ∃ op, instructionOp3 (ix,[]) = some op ∧ RawEffect3 op key (root.pre key) (root.post key)
end AspisX2
```

`contracts/RuntimeStackHeight_stackHeightAt.lean:18` (reused).

```lean
def _root_.AspisContracts.RuntimeStackHeight.stackHeightAt
    (observe : Nat → Result Usize) (calls : List Execution21) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (root : Execution21) (depth : Usize) : Prop :=
  ReachedInvocation calls n ix infos root → observe n = .ok depth
end AspisX2
```

Status: target not yet established.

## Landing result

`review_landing.py HEAD origin/future-version` at reviewed head
64d37391322, against base 4dc1b386c1ca498b1d1662b8e4054739cd9563d2,
exited **0**. [LANDING.json](BORROW-FIX-ROUND10-20261118-evidence/LANDING.json)
records the tool hash and short results. The check reports 14 added files,
10 of 10 exact-source clean X21 compiles, no unverified Lean file, no
unsound construct or raised limit, no prohibited identifier, and no
exit-0 proof containing sorryAx. The subsequent record-only commit adds
this result; no source or dependency changes and no unchanged compile
or landing review is repeated.

Delivered: the compiled unproved statement and the joint relative satisfier
of every hypothesis except HandlerSuccess10. That equation remains the
only satisfier-only assumption; the sufficient emitted sub-results are
listed above. Layer 1 proofs follow later, clause by clause. No suspension
is lifted. Status: target not yet established.
