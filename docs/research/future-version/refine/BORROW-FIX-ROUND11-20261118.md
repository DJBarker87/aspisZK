# Round 11 — deposit statement consumer plug and exact load frontier

Layer 2 is the consumer: `layer2_proved7 : Layer2Statement` consumes
`PhysicalTransaction`. The statement-level plug **compiled** in X21:
`deposit_layer2_plug11` takes `DepositLayer1Statement10` as a hypothesis,
its unchanged whole antecedent, and individually named transaction facts,
and concludes both `PhysicalTransaction` and the original Layer 2 conclusion
for `[t]`. The covered transaction has exactly one root instruction and
exactly one Pool invocation in its full tree. No conclusion change is needed
for this case; no `DepositLayer1Statement11` is introduced.

Part (2) is **not complete**. Zero of the five required positive emitted
sub-results has been proved. Work stops at sub-result 1,
`pair_forest.load_deposit_inputs_v1`: the first hash computation in that load
requires symbolic success/canonicality for the emitted Poseidon permutation.
Its exact open statement is typechecked in `PermutationSuccessGoal11` below.
`HandlerSuccess10` is still unproved, and the WHOLE antecedent is still not
known jointly satisfiable. This is the brief's permitted partial outcome:
part (1), followed by an exact sub-result-1 frontier. No Layer 1 clause is
proved and no suspension is lifted.

18 November 2026. Status: target not yet established.

## (1) Compiled plug

Source: [AspisDepositLayer2Plug11.lean](../lean/refine/AspisDepositLayer2Plug11.lean:27),
`AspisRefine.BorrowFix11.deposit_layer2_plug11`.
Receipt: [COMPILES.json](BORROW-FIX-ROUND11-20261118-evidence/COMPILES.json),
attempt `BFIX11-plug-02`, exit 0, wall 0:01.78, peak RSS 4672468 KiB,
swap 0, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0.

This is a conditional composition theorem, not a proof of the Layer 1
proposition or a deployed execution. It applies that proposition once to the
same handler arguments, then uses its `LocalPhysical10` consequent for each
observed root. The root census identifies that list with `[root]`. It derives
the selected vault's preprocessing data frame from `preprocess13`, the
entry Token owner already in `NonNative3`, and `system ≠ token`: a System-owned
nonce cannot be that vault. The transaction's initial 165-byte width follows
from the same data frame and the handler's entry domain. No preprocessing
state is equated wholesale to the transaction's before state.

The failed-transaction data clause is discharged by `committed = true`.
The all-calls-success clause is the unchanged handler antecedent transported
through the singleton root census. `layer2_proved7` is then applied to `[t]`
and `[rss]`, with the actual transaction before/after, rather than to a newly
manufactured transaction. Its conclusion is unchanged:

```lean
∃ aBase aEnd : Nat,
  vaultAmount1 (t.1.before (a 6).key) = some aBase ∧
  vaultAmount1 (t.1.after (a 6).key) = some aEnd ∧
  aBase + sequenceSum17 (deposits16 pool token (a 6).key) [rss] ≤
    aEnd + sequenceSum17 (debits16 pool token (a 6).key) [rss]
```

No clause mismatch was found in this compiled composition. The only additional
restriction on the transaction chosen for this plug is the explicitly stated
single-root census; the result makes no claim for transactions containing
additional foreign root instructions. In this domain there are no other
root instructions whose success or commitment could be left unaccounted for.
This is narrower than all transactions having one Pool invocation. Layer 2
and the round-10 Layer 1 statement retain their original domains.

`PoolCalls11` (source line 19) traverses **all** call bodies, including Token
implementation bodies. `onlyPool` states its value is 1. This occurrence
restriction names the brief's selected execution kind; the accounting proof
does not need it. It is not inferred from `Nested4` or the guarded traversal
refuted in round 9. The program and entry invocation are identified by the
unchanged `ReachedInvocation` and `AtSuccessfulSites10` antecedents and the
source snapshots returned by the hypothesized statement.

### Additional transaction facts, one by one

These are RT physical/runtime identification premises. None assumes a local
vault amount effect or any of the six deposit-root clauses to be obtained
from Layer 1. Quotes refer to
[JOIN-STATEMENT-20261118.md](../JOIN-STATEMENT-20261118.md), or the adopted
RUNTIME-CUSTODY21 text quoted in `AspisVaultFreezeGap10.lean:26–46`.

| Proof name | Exact premise / class | Adopted text and use |
|---|---|---|
| `layer1` | `DepositLayer1Statement10`; requested conditional source target | Part (1) explicitly asks to take this proposition as a hypothesis. It remains unproved. |
| `systemDifferent` | `system ≠ token`; named program-domain condition | Join §7: “The fee payer and a nonce account are always System-owned accounts.” Distinguishes that owner from the Token owner of this vault. |
| `preprocess` | `AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1`; RT preprocessing projection | RUNTIME-CUSTODY21: “Full transaction endpoints also contain fee effects and, for validated durable-nonce transactions, the retained nonce advance.” Join §7: “No other account changes, and no account changes owner.” The adopted projection carries unchanged owners and unchanged data except for System-owned accounts. This concerns before-to-entry preprocessing, not a failed-transaction rollback. |
| `committed` | `t.1.committed = true`; transaction outcome observation | RUNTIME-CUSTODY21: “The ordered instruction/CPI/write trace is complete and faithful to validator execution, including every writable-account effect and success/failure result.” Selects the brief's committed transaction. |
| `rootEnumeration` | `t.1.instructions = t.2.map Prod.fst`; RT complete root enumeration | Same complete-trace quote; join §4(c): “the calls and writes it makes are e's, in e's order”. No root is omitted by observation. |
| `soleRoot` | `t.2.map Prod.fst = [root]`; RT selected transaction census | Same complete-trace quote. This names the exact transaction selected for this theorem. Together with rootEnumeration it excludes every other root instruction, so their commitment obligation is empty. |
| `threading` | `Thread21 t.1.instructions t.1.entry t.1.tentative`; RT physical endpoint threading | Join §5: “the next pre is the previous effective post”. At a singleton root this links root.pre to entry and root.post to tentative. The full Thread21 fact is explicit. |
| `receiptAssembly` | `rss = t.2.map (fun r => scopedReceipts16 token [] r.1)`; RT observation assembly | RUNTIME-CUSTODY21 complete-trace quote above and join §4(c), “in e's order”. Each root contributes exactly its observed physical receipts, in root order. No receipt amount effect is assumed. |
| `onlyPool` | `PoolCalls11 pool root = 1`; RT full-tree invocation census | Join §2: “An EXECUTION is one invocation of one deployed Aspis program”; §4(c), “the calls and writes it makes are e's”. This is the chosen one-Pool-invocation domain, including the Token subtree. |

There is no additional contract interpretation for another Aspis execution.
The transaction-level assembly facts are physical equalities, not a second
instantiation of an environment-dependent emitted external. The once-per-
execution SDK/runtime contracts in the Layer 1 antecedent remain unchanged.

### Inherited hypotheses, classes, and adopted quotes

The complete round-10 antecedent is copied verbatim into the plug's type.
Proof-binder names are `fixed`, `dataEq`, `different`, `unique`, `laneOwner`,
`pageOwner`, `samePage`, `nonnative`, `carried`, `entryData`, `entryLamports`,
`entryOwner`, `clones`, `metadata`, `sites`, `tokenId`, `reached`, `height`,
`topSdk`, `accepted`, `topOne`, `allSuccess`, and `handler`. Their justifications
are unchanged. The following is the round-10 row table; AD means argument-
determined, ED environment-dependent, and RT runtime/caller identification.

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


## (2) Whole-antecedent satisfier: stopped at load

Required order and status:

| Sub-result | Status |
|---|---|
| `pair_forest.load_deposit_inputs_v1` | NOT proved; symbolic hash-success frontier below. |
| `pair_forest.select_deposit_page_mode_v1`, ExistingSamePage | Not started; no independent next-sub-result compile. |
| `pair_forest.plan_deposit_transfer_v1` | Not started. |
| `pair_forest.settle_deposit_transfer_v1` | Not started. |
| `pair_forest.write_deposit_accounts_v1` | Not started. |

Searched the installed X21 joint source set, this lane's sources, the earlier
rekey, state-rekey, vault, vcons and sraw Pool sources, and the repository's
future-version Lean sources for the exact emitted names `hash_fields`,
`permute_optimized_untraced`, `pool_v1_note_commitment`, and
`prepare_deposit_append_v1`. No applicable positive success/totality lemma
was found. Existing deposit lemmas extract facts **from** successful loads or
simulate source logs; they do not establish a successful load. Existing
semantic Poseidon lemmas concern different model/state-only functions and
are not lemmas about these emitted Pool functions. These are source-search
findings, not Lean non-existence theorems.

Inspected the installed `AspisX2/Funs.lean` load (20262–20409), note commitment
(1815–1843), hash (1696–1809), permutation (1471–1683), deposit-lane selection
(4017 onward), and prepare-append (17733 onward). The note has 18 input words:
eight owner words, amount, asset, eight salt words. The hash absorbs chunks
of at most 8 into a 16-word state. The emitted permutation's arrays give 4
initial external rounds, 14 internal rounds, and 4 final external rounds;
external-round inner loops range over 16 entries. Its lazy linear arithmetic,
field reduction and all loop bounds need symbolic success and canonicality
invariants. A concrete hash is not the next valid proof step.

The precise first reusable pure lemma needed is `PermutationSuccessGoal11`,
spelled out below. It has no source-success hypothesis or external-function
hypothesis. It is an **open proposition**, not a theorem. Its compilation
only checks its statement. `permutation_round_bounds11` proves the three
array lengths from their types, without reducing any round.

`CommitmentComputation11` and `LaneComputation11` are literal emitted result
terms for zero owner/salt, amount 1, asset 1. They specify a possible changed
witness direction, not a completed new execution. No numeric digest or lane
is selected or evaluated. `zero_canonical11` establishes the zero digest's
canonical words only. The open `CommitmentSuccessGoal11` is also included.
The hash's `Chunks<M31>` and next are opaque std items: applying the adopted
CoreSliceIteratorModel row or permitted once-per-execution std observations
is still required. The old `poolChunks10` predicate is only a **successful
U8** projection; it cannot supply M31 iterator totality. The commitment goal
is not asserted for arbitrary unconstrained interpretations of those items.
No Aspis helper-success goal in this file is taken as a theorem hypothesis.

This frontier does NOT claim that the permutation lemma alone completes
`load_deposit_inputs_v1`. Still required in that same first sub-result are:
positive request decoding; a valid master image/SDK reads and PDA checks;
the note hash and canonicality; the computed lane's initialized bit and
validated lane image; successful single-output leaf construction and digest;
and `prepare_deposit_append_v1`, including the 20-level tree append and the
768-byte next-lane encoding. Master, lane and page validation have not been
proved for a newly constructed joint execution. Page and commitment bytes
must be defined from the corresponding emitted results when that execution
is built. This round neither assumes these successes nor fills them with
independently chosen digest bytes.

The round-10 satisfier except-handler, its 80-byte data, eight supplied infos,
five settlement infos, actual Token occurrence, positive SDK observations,
and amount 0 then 1 are **reused evidence with exactly the same limitation**.
No successful source snapshot, `HandlerSuccess10`, or whole-antecedent witness
has been added. Consequently evaluation of the statement's conclusion on a
whole-antecedent witness has not been reached. The old conditional/fallback
receipt trace is not presented as a successful emitted deposit.

### Exact typechecked open goals and defined computations

Source: [AspisDepositLoadFrontier11.lean](../lean/refine/AspisDepositLoadFrontier11.lean:12).

```lean
/-- Canonical field words, expressed without executing field arithmetic. -/
def CanonicalWords11 {N : Usize} (xs : Array aspis_core.field.M31 N) : Prop :=
  ∀ x ∈ xs.val, x.val < 2147483647

/-- Missing symbolic lemma for the exact emitted permutation. -/
def PermutationSuccessGoal11 : Prop :=
  ∀ state : Array aspis_core.field.M31 16#usize,
    CanonicalWords11 state →
    ∃ out : Array aspis_core.field.M31 16#usize,
      aspis_statement.poseidon2.permute_optimized_untraced state = .ok out ∧
      CanonicalWords11 out

def ZeroDigest11 : Array aspis_core.field.M31 8#usize :=
  Array.repeat 8#usize (0#u32)

/-- Proposed one-unit note, asset one. The output is a defined result,
not a chosen constant digest and not an assertion that the result is ok. -/
def CommitmentComputation11 : Result (Array aspis_core.field.M31 8#usize) :=
  aspis_statement.pool_v1.format.pool_v1_note_commitment ZeroDigest11 (1#u32) (1#u32) ZeroDigest11

/-- The lane is computed from that same commitment, never independently
fixed to a numeral. This target is still upstream of the lane/page images. -/
def LaneComputation11 := do
  let commitment ← CommitmentComputation11
  aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment

/-- Open commitment target after the required std observations are supplied.
This is not used as a hypothesis of any theorem in this round. -/
def CommitmentSuccessGoal11 : Prop :=
  ∃ commitment : Array aspis_core.field.M31 8#usize,
    CommitmentComputation11 = .ok commitment ∧ CanonicalWords11 commitment

```

The two proved shape facts (no hypotheses) are:

```lean
theorem zero_canonical11 : CanonicalWords11 ZeroDigest11

theorem permutation_round_bounds11 :
  aspis_statement.poseidon2.EXTERNAL_INITIAL.val.length = 4 ∧
  aspis_statement.poseidon2.INTERNAL.val.length = 14 ∧
  aspis_statement.poseidon2.EXTERNAL_FINAL.val.length = 4
```

They establish neither hash success nor a load sub-result. Source lines 43
and 50 respectively; receipt `BFIX11-load-frontier-02`, exit 0, wall 0:01.75,
peak RSS 4670584 KiB, swap 0, the same 6/8/0 GiB caps.

## Validation and reuse

[COMPILES.json](BORROW-FIX-ROUND11-20261118-evidence/COMPILES.json) contains
the per-compile fields, exact source hashes, git revisions and literal
axiom outputs. [LEAN-PATH.txt](BORROW-FIX-ROUND11-20261118-evidence/LEAN-PATH.txt)
is ordered and relative to the lane workspace; its SHA256 is
`26f0d6f2022baef1619f0c09da222aacf8c1e73b2b7d0fa125a113e07b22dd1b`.
The existing lane runner and reference object roots were reused, with the
lane's `objs-x21` first and the read-only overlays in the same order. No
unchanged compile, full manifest replay or broad regression was run.

`BFIX11-plug-01` exited 1 because the new full-tree counter needed classical
decidable equality. The source was changed and committed before the successful
`BFIX11-plug-02`. The failed attempt's recovery term is not accepted evidence.
A connection failure prevented the first frontier upload/launch; no compile
started for `BFIX11-load-frontier-01`. After the transient interval the upload
succeeded, and `BFIX11-load-frontier-02` compiled the committed source once.

All actual launches checked HOLD absent and ran one capped scope at a time,
with the existing per-module single-threaded Lean settings. The host footprint
was 15 MiB. The installed pin 25693841f3e Pool Funs/Types hashes were rechecked:
`610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` /
`1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`.
Raw logs stay on the build host under the lane receipts and the slot receipts.
No kernel hash/tree evaluation, heavy arithmetic gate, package build, wallet
operation or other-lane process operation occurred.

The final plug axiom closure is exactly the external list already audited in
round 10; [AXIOMS.md](BORROW-FIX-ROUND11-20261118-evidence/AXIOMS.md) reproduces
each external with its quoted row. The two shape theorems and permutation
goal use only propext, Classical.choice and Quot.sound. The commitment **goal**
also mentions the three emitted Chunks declarations listed there. No proof of
that goal is claimed. All final theorem axiom outputs were printed during
their focused compile, not inferred from their names.

Read the repository AGENTS.md in full, round-10 lead review, round-10 record
including (b), (c) and its statement appendix and Lean sources, the unchanged
Layer 2 corrected/proof/real-shaped satisfier files, and the join statement.
Merged origin/future-version first, at merge `5daf2c8a399`. Mac free space was
checked before each commit and the merge, remaining above 162 GiB. All Lean
sources and round-11 evidence are new files; the only pre-round file change
is the expressly requested Round 11 append to the lane record.

Out of scope: proving any clause of the Layer 1 statement; other execution
kinds; the P1-ACC payment path, STATE-RAW and VAULT-CONFIG re-establishments;
installing the corrected failed-transaction relation. No suspension is lifted.

## Exact plug statement appendix

The local `solana` notation and namespaces are those in the source. Every
binder and premise is shown; definitions imported from round 10 and Layer 2
are unchanged.

```lean
theorem deposit_layer2_plug11 (layer1 : DepositLayer1Statement10) :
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
  ∀ (system : solana_pubkey.Pubkey) (t : ObservedTransaction13) (rss : List (List Receipt1)),
  system ≠ token →
  AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1 →
  t.1.committed = true →
  t.1.instructions = t.2.map Prod.fst →
  t.2.map Prod.fst = [root] →
  Thread21 t.1.instructions t.1.entry t.1.tentative →
  rss = t.2.map (fun r => scopedReceipts16 token [] r.1) →
  PoolCalls11 pool root = 1 →
  PhysicalTransaction pool token (a 6).key t rss ∧
  SolvencyConclusion4 pool token (a 6).key [rss] t.1.before t.1.after
```

Remaining blocker: the positive first load sub-result, starting with the
symbolic emitted permutation/hash success and canonicality frontier above,
plus its still-open master/lane/source composition. Next deliverable: prove
that pure frontier with bounds and loop invariants, then build and compile
the one-execution load result before proceeding to selection.

Status: target not yet established.

landing check exits 0.
[LANDING.json](BORROW-FIX-ROUND11-20261118-evidence/LANDING.json).
