Consumer: Layer 2, through `deposit_layer2_plug11`.
handler success holds relative to Closed and Obs, and Obs is consistent

# Round 14 — one relative execution and its finite observation check

18 November 2026. Status: target not yet established.

The single deliverable is `relative_whole_and_consistent14`, in
[AspisDepositRelativeWitness14.lean:31](../lean/refine/AspisDepositRelativeWitness14.lean#L31).
It selects one common tuple, proves the independent `ObsConsistent13` check
for that tuple, and derives `HandlerSuccess10` together with the unchanged
`HypothesesExceptHandler10` from `Obs14`. Thus the five handler stages and
all round-10 antecedents belong to one execution. This remains a RELATIVE
witness: named computation targets and row hypotheses remain, including the
separately named, unadopted `PubkeyBytesTotality14` described below.

No clause of `DepositLayer1Statement10` is proved. That proposition remains
the missing Layer 1 premise of the existing Layer 2 plug. No deployed SDK
observation or unconditional execution existence is established. No
suspension is lifted.

The complete new source statements and definitions, including every binder,
are reproduced in [STATEMENTS.md](BORROW-FIX-ROUND14-20261118-evidence/STATEMENTS.md).
[THEOREMS.md](BORROW-FIX-ROUND14-20261118-evidence/THEOREMS.md) identifies each
theorem's source line and scope. Literal per-declaration axiom outputs and
exact compile revisions are in
[COMPILES.json](BORROW-FIX-ROUND14-20261118-evidence/COMPILES.json).

## The five premises checked first

`AspisDepositRows14.lean:8–35` proves all five adopted-predicate-to-premise
implications and their joint projection from unchanged `Fixed10`. No extra
hypothesis is needed to obtain any of the five premises as round 13 typed
them. They are absent as additional arguments from every subsequent new
handler-stage and joint theorem.

The exact predicates matter. `poolSliceArrayNe` and `poolPubkeyEq` assert
successful return equations for every argument of their specified
instantiations. `poolIsOkAnd` delegates its Ok case to the caller's closure;
it does not assert that an arbitrary closure returns. `poolDeposit10`
delegates `and_then` similarly and `unwrap_or_default none` to the supplied
Default instance. `is_ok_and_relative14` and `unwrap_default_relative14`
state and prove the corresponding conditional returns. This execution uses
the successful equality closure, a `some` bump, and the leaf result supplied
by the named single-output target.

`poolAsRef10` gives as_ref GIVEN successful to_bytes. The five-premise
projection therefore discharges precisely that conditional premise.
`poolPubkeyBytes` DOES NOT state successful to_bytes for every supplied key:
its first member is a successful-observation inverse, and its second member
provides a constructor key and its bytes for every byte array.

To select compatible key representations before assuming Obs, the final
check explicitly takes `keyReturnTotality14 : PubkeyBytesTotality14`:

```lean
∀ key : solana_pubkey.Pubkey, ∃ bytes : Array U8 32#usize,
  solana_pubkey.Pubkey.to_bytes key = .ok bytes
```

This is separate return content, not silently added to `poolPubkeyBytes`,
`Fixed10`, or an adopted row. It is not claimed adopted. Handler composition
`whole_relative14` needs only its finite byte observations; the extra
premise is used by the independent key-table selection. Constructor inverse
and byte injectivity then follow from the adopted predicate. No Aspis
helper's success is used as an observation.

## False request target, corrected instance, and continuation

A later merge brought the POOL-HASH round-2 finding that the old universal
`RequestCodecGoal12` is false under `poolSliceArrayNe`. Its amount domain
was positive amounts below 2147483647; the actual successful decoder domain
is `0 < amount.val ∧ amount.val < 1073741824`.

`old_request_target_false14` (AspisDepositRequestOne14.lean:20) compiles by
applying `PoolHash2.request_goal_false2`. The underlying compiled
counterexample is `request_counterexample2`, amount 1073741824, zero
owner/salt: encoding succeeds and decoding returns `InvalidAmount`.
The prior exact-source receipts in
[POOL-HASH round 2](POOL-HASH-ROUND2-20261118-evidence/COMPILES.json) are reused.
The corrected source theorem is `request_corrected_success2` on the exact
smaller domain, with `request_exact_amount_domain2` covering its complement.

This round continues with the SAME one-unit wire. `request_one14`
(AspisDepositRequestOne14.lean:11) compiles by applying that corrected theorem
at amount one and the original zero owner/salt. The false universal request
premise is removed from `load_relative14`, `Closed14`, and both final joint
theorems. It is neither renamed nor retained as an antecedent. No model,
Rust, emitted source or codec is changed. Other Closed targets are retained
with their original explicit restrictions; this round does not prove them.

## Ordered source composition

| Result | Compiled theorem / source | Exact scope |
|---|---|---|
| load | `load_relative14`, AspisDepositLoad14.lean:12 | Actual `load_deposit_inputs_v1`; master/lane images, commitment, computed lane id, leaf and append remain results selected from named computation targets. Exposes master provenance and entry-root canonicality. |
| ExistingSamePage selection | `select_relative14`, AspisDepositSelect14.lean:20 | Actual selected header is lane key, page 0, first sequence 0, filled 2; token start 3, total count 8. Uses `PageImageDecodesGoal13` as expressly authorized Closed target, with its three rows. |
| plan | `plan_relative14`, AspisDepositPlan14.lean:64 | Actual `plan_deposit_transfer_v1`, including emitted uniqueness scan, mint/source/vault parses, owners, signer/flags, loader, stored key bindings, both vault derivations and TransferChecked builder. Plan amount 1, decimals 0, source 1→0 and vault 0→1. |
| settlement | `settle_relative14`, AspisDepositSettle14.lean:64 | Actual clone order and unsigned copy; validator parses the two returned copies and checks their exact balances. No post-copy source/vault Ref borrow. Runtime output is this same runtime value. |
| writes | reused `write_existing_two12`, AspisDepositWriteEnvironment12.lean:83 | Independently compiled `BFIX12-write-07`; applies to these same inputs/header. Lane/page length reads precede all three writes. Actual root bytes are the digest encoder result; filled bytes remain the emitted U16 encoder term. |
| five stages, then handler and whole antecedent | `whole_relative14`, AspisDepositExecution14.lean:47 | Returns the five equations in order, `HandlerSuccess10`, and `HypothesesExceptHandler10` for the same `WitnessRoot10`. The stage results identify `Chosen10` with the actual plan, next-lane bytes and page append; its fallback is not used to justify success. |
| common independent check and whole antecedent | `relative_whole_and_consistent14`, AspisDepositRelativeWitness14.lean:31 | Chooses compatible key bytes before Closed/Obs; builds the own-cell interpretation, obtains the computation outputs, proves their finite check, then applies the preceding joint theorem. |

The initialized mint and absent-authority token images are proved by
`mint_parses14` and `token_parses14`, not added to Closed. `zero_scan14`
proves a bounded symbolic scan; `clone_bytes14` uses the library byte-clone
specification. No hash, large numeral, recurrence or zero suffix is expanded
as a concrete computation.

`Accounts13` retains every supplied key, data/lamport handle and rent epoch,
with the same selected owner/flag normalization as round 13. Settlement
infos are `[a4,a3,a6,a5,a7]`. The instruction wire remains `OneData10`, 80
bytes. The entry bank outside the eight supplied accounts remains arbitrary.
The physical reconstruction, entry rows, once-only copy/amount boundary,
three write occurrences, reached root and all-calls-success fact reuse round
10. `terminal_master_from_image12` and the round-12 write helper are reused
without recompiling them unchanged.

## Every hypothesis of the final theorem

The source statement in STATEMENTS.md is authoritative. Its non-row domains
are: pool ≠ Token; eight distinct supplied keys; account 7's key is Token;
nonzero master/mint/Token keys in the zero-constructor sense
`NonzeroKeyDomain14`; four nonzero deployment/policy byte bindings; and the
named supplied-handle conditions `dataHandlesDistinct14` and
`refGuardsDistinct14`. The latter require injective data handles and Ref
guards on the supplied eight-position families. This is an explicit
no-alias shape, not a consequence asserted from distinct account keys.
`master_lane_handles14` derives the specific master/lane inequality from
that named domain. Its reason is the own-carried-cell row: unequal required
images cannot occupy one cell. Reusing the exact same guard/release at
repeated reads is mandatory. The no-alias shape is sufficient, not claimed
minimal; unused guard positions are also separated.

`NonzeroKeyDomain14` is the key-domain form of the original nonzero identity
byte restrictions, not an SDK success hypothesis. The selected key bytes
and constructor inverse prove those original restrictions. The supplied
lamport interpretation, base account, background bank, Rent and runtime
values remain arbitrary. No opaque carrier inhabitant is manufactured.

The row hypotheses are unchanged `Fixed10`, separately named adopted M31
Chunks totality, separately named unadopted key-byte return totality, and,
after cells have been constructed, `PoolBorrowCarried cells` and
`poolAccountInfoClone`. The finite check proves compatibility with their
listed own-cell and clone requirements; it does not claim global SDK
fidelity for every unobserved call.

`Closed14` is exactly this nine-target conjunction:
`MasterCodecGoal12`, `NoteCommitmentGoal12`, `DepositLaneGoal12`,
`SingleOutputGoal12`, `EntryLaneCodecGoal12`, `PrepareAppendGoal12`,
`DigestEncodingGoal12`, `PageImageDecodesGoal13`, `RootLocationGoal12`.
The pure targets retain their original row and canonicality conditions.
No physical clause, successful handler/helper, parser-with-SDK goal or Layer
1 conclusion is hidden in that package.

## Final Obs and its independent finite check

`Obs14` is fully expanded through `ObsLoad13`, `ObsSelect14`, `ObsPlan14`,
`ObsSettle14` and `ObsWrite13` in the source appendix. Each of its equations
is one primitive SDK/runtime observation at a named site. Equations reused
at repeated sites are the SAME equation, not fresh outcomes.

| External in final Obs | Complete argument family / result | Quoted adopted row |
|---|---|---|
| AccountInfo borrow | master 0; lane 1 twice in load and once for write length; page 2 for selection and write length; mint 3, source 4, vault 6 | S2TrustedSdkBorrow: “data-borrow and RefCell guard semantics” (D:479). Each returns the supplied guard and entire release function. |
| Ref deref | matching guards at those sites; M=384, L=768, P=8256, mint=82, source/vault=165; entry amounts 1/0 | Same row: successful read is the AccountInfo's OWN carried cell. |
| Pubkey to_bytes | master key, lane key, Token key; row closure also covers the constructed mint/authorities and zero key | SdkTypeModels: “Pubkey (as Array U8 32) ... with their ... new_from_array/to_bytes methods, are faithful models of the pinned crates” (D:578). |
| Pubkey constructor | mint bytes→a3, source-authority bytes→a5, vault-authority bytes→the supplied authority; page lane-key constructor and zero constructor are obtained from the row | Same D:578; repetitions in source/copy parsing specify the identical key. |
| CREATE | `(MasterSeeds12 mint masterBump,pool)`→a0; `(LaneSeeds13 lane.master lane.id lane.bump,pool)`→a1 | SdkAddressDerivation: “find_program_address / create_program_address / create_with_seed compute the address as SHA-256 of the stated bytes, with the off-curve rule for program addresses” (R:69). |
| FIND | page `[ROOT_PAGE_SEED,laneBytes,le64(0)]`→(a2,pageBump); vault `[VAULT_TOKEN_ACCOUNT_SEED,masterBytes]`→(a6,vaultBump); authority `[VAULT_AUTHORITY_SEED,masterBytes]`→(vaultAuthority,authorityBump); all with pool program | Same R:69; the check includes their three row-implied bump-extended CREATE assignments. |
| loader id | `bpf_loader.id`, no arguments→loader | SdkConstant: “constants by value, checked by hash” (R:35). |
| Token id | repeated fixed legacy Token literal, no varying operand→Token | Same R:35; every occurrence specifies the same result. |
| clone | a4,a3,a6,a5,a7, in this order→the same info and its supplied backwards function | S2TrustedSdkBorrow: “AccountInfo::clone is an Rc clone sharing the borrow cells” (R:107). |
| copy | `(Plan14.instruction,SettlementSlice10 a,0,2)`→the two defined SourceCopy10/VaultCopy10 values | RuntimeCpi + S2TrustedSdkBorrow: “then copies out by value the owner, lamports and data ... by index; the call's error is returned unchanged” (R:130); “post-state ... against that pre-state” (R:132). |
| write | `(a1,0,768,next_lane_image)`; `(a2,128,160,rootBytes)`; `(a2,56,58,U16.to_le_bytes(2+1))`→Ok Unit | AccountWriteBoundary: “after the call ... old data with the stated bytes at the stated offset ... every other field ... and every other account are unchanged” (R:9,54). |
| metadata | each a0…a7: data_len→length of own cell; data_is_empty→own cell is empty; lamports→supplied lamport-cell interpretation | S2TrustedSdkBorrow: “return the value, or abort the instruction” (R:107). |
| stack height and transaction height | separate zero-argument externals→1#usize, one observation each | RuntimeStackHeight: “invocation depth”; transaction-level constant “= 1” (R:77). |

No comparison/combinator success is added to Obs: those equations are
derived from the explicitly retained row predicates and the actual closure
results. as_ref is derived from the selected to_bytes results. The SDK-bearing
mint/token parsers are proved locally. The page decoder remains the expressly
named row-relative Closed target.

`ObsConsistent13` is a finite assignment predicate, not an opaque external
equation. `obs_consistent13` proves it before Obs is assumed. The seven key
roles are master, lane, Token, mint, source authority, vault authority, zero.
`key_assignments_from_totality14` selects their bytes from the separately
named return premise and verifies both directions of the byte relation,
including injectivity and as_ref's common byte content. It does not conclude
consistency by assuming the final Obs equations.

Borrow tables explicitly repeat the lane and page arguments and include the
whole return tuple, release functions included. Distinct supplied keys imply
distinct AccountInfo arguments. The named guard separation makes all unequal
Ref arguments distinct; repeated indices have identical results. `Cells14`
constructs the interpretation and `cells_at14` proves its value at EVERY
supplied handle, so the own-cell check is independent of the assumed borrow
observations. Equal lamport handles use the same supplied function value.

The five CREATE families have different literal first seeds, including the
equal-length lane/vault pair whose byte contents differ. All three FIND
arguments likewise differ. `find_create_alignment14` proves their exact
bump extension and returned-key agreement. Other extended slices with the
same list are equal by Slice extensionality. This checks the adopted
find-to-create relation as well as each external's single-valuedness.

The clone table checks its returned-info projection. Copy is a singleton;
all three write results are the same Unit value even if arguments were to
coincide. Metadata tables cover all eight entries. Constant and height
externals have separate singleton tables. Round 10's reused once-only
physical boundary/write proofs supply compatibility with their occurrence
rows on the same constructed states. This is the requested finite
functionality/cross-call check; it is not a SHA-256 evaluation or a proof that
the deployment produced these observations.

## Projection and totality table for the lead

TOTALITY below means the actual predicate contains a return equation or
existential. Delegating equations are total only relative to the specified
closure or Default method. No broader class-wide totality is inferred.

| Row-relative Closed target or request instance | Adopted row form | Totality needed / source |
|---|---|---|
| `MasterCodecGoal12` | CoreArraySliceOps byte Ne predicate: TOTALITY equation | Yes, from `Fixed10`; five-premise projection compiled. |
| `EntryLaneCodecGoal12` | same | Yes, same adopted predicate. |
| `NoteCommitmentGoal12` | M31 Chunks: PROJECTION + TOTALITY, adopted owner item 11 | Yes, separately named `chunks`. |
| `PageImageDecodesGoal13` | byte Ne TOTALITY; Pubkey Eq TOTALITY; deposit combinators relative to supplied methods | Yes, those three unchanged row predicates are explicit in this authorized Closed target. |
| `HashFieldsGoal12` | M31 Chunks PROJECTION + TOTALITY | Not used directly; upstream named target remains row-relative. |
| `LaneEncodingGoal12` | byte Ne TOTALITY | Not used directly. |
| old `RequestCodecGoal12` | byte Ne TOTALITY | Removed after the compiled counterexample. |
| `request_one14`, corrected exact instance | byte Ne TOTALITY | Discharged by POOL-HASH's corrected-domain theorem; not in final Closed. |

| Row used in Obs or retained Fixed10 | ADOPTED form | Does this round need return totality? |
|---|---|---|
| S2 borrow/Ref and own-cell | PROJECTION | Selected successful borrows/reads in Obs; no global totality. |
| S2 clone | PROJECTION | Five successes in Obs; no global totality. |
| S2 metadata | PROJECTION | Three finite eight-entry success families in Obs. |
| SdkTypeModels `poolPubkeyBytes` | successful-to_bytes inverse PROJECTION; constructor/bytes TOTALITY for every byte array | Constructor existence is used for zero; inverse is used for all selected keys. Arbitrary-key to_bytes totality is absent. |
| SdkTypeModels, additional `PubkeyBytesTotality14` | NOT ADOPTED; separately named new TOTALITY premise | Yes, only to select a compatible key table independently of Obs. |
| SdkTypeModels `poolPubkeyEq` | TOTALITY, exact equality equation | Yes, from `Fixed10`; no additional premise. |
| SdkTypeModels `poolAsRef10` | PROJECTION premise on successful to_bytes, then a return equation | Successful byte observations discharge the condition; no unconditional as_ref totality added. |
| CoreArraySliceOps byte Eq/Ne | TOTALITY at these exact instantiations | Ne is used; Eq remains in unchanged Fixed10. |
| CoreOptionResultCombinators `poolIsOkAnd` | return equation delegating Ok to supplied closure | Equality-closure success proved from Pubkey Eq. No arbitrary closure totality assumed. |
| CoreOptionResultCombinators `poolDeposit10` | `is_err` TOTALITY; `some` unwrap TOTALITY; Default/and_then delegate to supplied methods | Used with `some` and the named single-output result. No new Default or closure hypothesis. |
| CoreOptionResultCombinators `poolResultOk` | adopted exact return equation, TOTALITY | Retained in Fixed10; no separate return observation. |
| CoreSliceIteratorModel U8 chunks | PROJECTION only | Retained unused; no U8 iterator totality added. |
| CoreSliceIteratorModel M31 chunks | PROJECTION + TOTALITY, owner item 11 | Yes, separately named as above. |
| SdkAddressDerivation `poolFind10` | FIND-success-to-bump-extended-CREATE PROJECTION | Two CREATE and three FIND successes are finite Obs; no global find/create totality. |
| SdkInstructionBuilders AccountMeta | TOTALITY constructor equations at the used new/new_readonly methods | Yes, from Fixed10 during plan construction. No System builder success on this branch. |
| SdkConstant Token/loader | value PROJECTION / fixed-value boundary | One required result each, repeated identically where reached, in Obs. |
| RuntimeCpi + S2 copy | successful-call PROJECTION | One explicit unsigned copy success in Obs. |
| AccountWriteBoundary | successful-occurrence PROJECTION | Three explicit successes in Obs. |
| RuntimeStackHeight | invocation observation PROJECTION; transaction-height fixed-value boundary | Separate height/constant successes in Obs. |

## Validation and limits

The X21 pin is `25693841f3e`. Pool Funs/Types were rechecked as
`610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` /
`1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`.
The ordered relative [LEAN-PATH.txt](BORROW-FIX-ROUND14-20261118-evidence/LEAN-PATH.txt)
has SHA256 `26f0d6f2022baef1619f0c09da222aacf8c1e73b2b7d0fa125a113e07b22dd1b`:
lane overlay first, then the same read-only state-rekey, rekey, vault, vcons,
sraw and X21 joint roots. POOL-HASH request proof objects and dependencies
are referenced by symlink from its unchanged X21 cache, not copied or rebuilt.
The lane runner is reused.

Every actual compile launch checked HOLD absent and used a fresh attempt
name, one capped scope at a time, MemoryHigh 6 GiB, MemoryMax 8 GiB,
MemorySwapMax 0, single-threaded Lean. All final current-source theorem axiom
outputs are audited in [AXIOMS.md](BORROW-FIX-ROUND14-20261118-evidence/AXIOMS.md).
No final accepted output has a recovery term. Failures were local elaboration,
namespace, syntax and rewrite issues; the symbolic zero scan and clone
specification replaced recursive simplification. No limit was raised.
Three dependent attempts stopped at absent imports; subsequent attempts had
newly available predecessor objects. The request proof's first attempt
stopped at a missing cached Chunks contract; its reference link was added
before the next launch. These were changed dependency environments, not
unchanged proof replays. No memory kill or reboot interruption occurred.

All 13 new Lean modules have exact-source exit-0 receipts. The final
whole-execution and checked-witness modules were recompiled only after
source changes, including removal of the refuted universal request target.
Unchanged prior proofs and unaffected stage/check modules were reused.
No package-wide manifest, unchanged regression or arithmetic release gate ran.
The final source/target table below names the focused evidence actually used.

| Final target | Attempt | Exit | Wall | Peak RSS KiB |
|---|---|---:|---:|---:|
| AspisDepositConsistency14.lean | BFIX14-consistency-01 | 0 | 0:01.58 | 4612864 |
| AspisDepositExecution14.lean | BFIX14-execution-05 | 0 | 0:01.75 | 4633168 |
| AspisDepositLoad14.lean | BFIX14-load-02 | 0 | 0:02.36 | 4628420 |
| AspisDepositObsConsistent14.lean | BFIX14-obs-consistent-01 | 0 | 0:01.52 | 4610500 |
| AspisDepositPdaConsistency14.lean | BFIX14-pda-02 | 0 | 0:03.12 | 4643304 |
| AspisDepositPlan14.lean | BFIX14-plan-11 | 0 | 0:03.09 | 4644724 |
| AspisDepositRelativeWitness14.lean | BFIX14-relative-witness-03 | 0 | 0:01.64 | 4616732 |
| AspisDepositRequestOne14.lean | BFIX14-request-one-02 | 0 | 0:01.42 | 4598760 |
| AspisDepositRows14.lean | BFIX14-rows-01 | 0 | 0:01.48 | 4595680 |
| AspisDepositSelect14.lean | BFIX14-select-01 | 0 | 0:01.49 | 4603676 |
| AspisDepositSettle14.lean | BFIX14-settle-07 | 0 | 0:01.76 | 4613828 |
| AspisDepositTokenImages14.lean | BFIX14-token-images-11 | 0 | 0:03.03 | 4641980 |
| AspisDepositUnique14.lean | BFIX14-unique-02 | 0 | 0:04.86 | 4633492 |

All swaps are zero. The same caps and the path-list hash/order are recorded for every attempt. Raw logs remain under the lane's `receipts/<attempt>/` on the build host; lane footprint is approximately 30 MiB.

Read the full repository AGENTS.md, rounds 12/13 lead reviews, round-10 through round-13 records and source files, and the round-12 external-site table. The initial lead merge was already current; merge `6c004b815ee` later incorporated POOL-HASH round 2 and unrelated RR work. The request finding was handled as above. No existing lane source was edited; the requested Round 14 append is the earlier-record change. Mac free space was checked before every commit and merge and remained above 160 GiB. No wallet, account key, token balance or authority was created, removed or changed.

Out of scope: proving the remaining Closed targets (POOL-HASH lane); proving any clause of the Layer 1 statement; other execution kinds; re-establishments. The remaining delivery to Layer 2 is a proof of the unchanged Layer 1 proposition after its computation targets and required totality rows are settled. No suspension is lifted.

Status: target not yet established.

landing check exits 0.
[LANDING.json](BORROW-FIX-ROUND14-20261118-evidence/LANDING.json).
