Consumer: Layer 2, through `deposit_layer2_plug11`.
Answer (3): handler success holds relative to the retained rows and Obs, and Obs is consistent. Every Closed computation hypothesis is discharged.

# Round 15 — POOL-HASH discharge of the relative deposit witness

19 November 2026. Status: target not yet established.

`AspisRefine.BorrowFix15.relative_whole_and_consistent15`,
[AspisDepositRelativeWitness15.lean:58](../lean/refine/AspisDepositRelativeWitness15.lean#L58),
restates `relative_whole_and_consistent14` with its sole `closed : Closed14`
binder removed. The proof supplies `closed_targets15`, whose nine members
are POOL-HASH theorems. **No Closed hypothesis remains unmet.** The result
remains a RELATIVE witness with candidate rows A/B, the stated domain,
and the unchanged conditional primitive-observation boundary.

The [full before/after statements](BORROW-FIX-ROUND15-20261118-evidence/STATEMENTS.md)
include every binder and conclusion. The same supplied eight accounts,
amount-one wire, computed commitment/lane/append, selected filled-two page,
Token plan, own-cell interpretation and physical root are used. There is no
change to quantifiers, carriers, successful-handler equation or the
`HypothesesExceptHandler10` conclusion. `ObsConsistent13` is proved before
`Obs14` is assumed, as in round 14. This is a local emitted-source and finite
assignment result. The Layer 1 proposition remains unproved and no
suspension is lifted.

## Closed discharge

`closed_targets15 : Closed14` is at source line 26. Its type has no premise;
the row-relative targets themselves retain their explicit row implications.
`NoteCommitmentGoal12`, for example, still begins with the adopted M31
iterator row. That row is supplied by `chunks` when the witness uses it.
The codec rows are supplied from unchanged `Fixed10`.

| Removed member of `Closed14` | POOL-HASH theorem supplied | Reused successful attempt |
|---|---|---|
| `MasterCodecGoal12` | `PoolHash3.master_codec3` | `PHASH3-master-decode-03` |
| `NoteCommitmentGoal12` | `PoolHash2.note_commitment_success` | `PHASH2-note-03` |
| `DepositLaneGoal12` | `PoolHash2.deposit_lane_success` | `PHASH2-deposit-lane-02` |
| `SingleOutputGoal12` | `PoolHash2.single_output_success` | `PHASH2-single-output-11` |
| `EntryLaneCodecGoal12` | `PoolHash3.entry_lane_codec3` | `PHASH3-entry-02` |
| `PrepareAppendGoal12` | `PoolHash3.prepare_append3` | `PHASH3-prepare-append-01` |
| `DigestEncodingGoal12` | `PoolHash2.digest_encoding_success` | `PHASH2-digest-encoding-01` |
| `PageImageDecodesGoal13` | `PoolHash3.page_image_decodes3` | `PHASH3-page-decode-03` |
| `RootLocationGoal12` | `PoolHash2.root_location_success` | `PHASH2-root-location-04` |

The accepted [POOL-HASH round-2 receipts](POOL-HASH-ROUND2-20261118-evidence/COMPILES.json)
and [round-3 receipts](POOL-HASH-ROUND3-20261118-evidence/COMPILES.json)
are reused. Each directly imported proof source's current hash was matched
to its successful receipt and the build-host source. The nine targets are
applied as proved facts; this round does not reprove their arithmetic.
The accepted [round-14 witness receipt](BORROW-FIX-ROUND14-20261118-evidence/COMPILES.json),
`BFIX14-relative-witness-03`, is reused at source hash
`4aeda7cce629e64bdb554a91245adbb00f423efa7c23b6f32b26084578e22b85`.

## Corrected domains and their actual use

The unrestricted `TreeAppendGoal12` and `LaneEncodingGoal12` are false for
arbitrary canonical empty tables. POOL-HASH's compiled index-524287
counterexamples and corrected `TreeAppendCoherentGoal3` /
`LaneEncodingCoherentGoal3` are retained in its
[round-3 record](POOL-HASH-ROUND3-20261118.md) and receipts. Those false
universal targets are not members of `Closed14` and are not supplied here.

The witness uses `EntryLaneCodecGoal12` for its first append and the
unchanged `PrepareAppendGoal12` for its second append. Both return an
`empty` with `empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty`.
`load_relative14` identifies the two tables by that equation before passing
the first frontier's shape to prepare. `prepare_append3` is exactly
`prepare_append_of_coherent_table3 fixed_pair_empty_chain3`: the coherent
append and lane encoder are applied to the emitted table, whose chain is
proved by `fixed_table_constructed3`. No arbitrary-table recurrence is
assumed and no `EmptyChain3` premise is added to the final witness.

`fixed_empty_chain15`, source line 34, additionally compiles the precise
instance rule:

```lean
(empty : EmptyRoots12)
(returned : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) :
CanonicalNodes12 empty ∧ EmptyChain3 empty
```

It identifies any such returned table with `fixed_pair_empty_chain3`'s
certified table by result determinism. The `returned` premise is a local
instance input discharged by the entry/prepare target equations, not an
extra final-witness hypothesis. Its axioms are only `propext`,
`Classical.choice`, `Quot.sound`.

The old `RequestCodecGoal12` is also false, at amount `1073741824`.
The accepted POOL-HASH counterexample and round-14 removal of that universal
premise are reused. The corrected `RequestCodecGoal14` has the exact
success domain `0 < amount.val ∧ amount.val < 2^30`.
`request_wire_decodes15`, source line 44, applies `request_codec14` to zero
owner/salt and amount one, then identifies its returned bytes with unchanged
`OneData10` using `request_wire13`. Its conclusion is an actual decoder
success with owner/salt zero and amount one. The only row premise is
`poolSliceArrayNe`, available from `Fixed10`.

This independently checks the corrected statement at the witness wire.
The reused handler proof already uses `request_one14`, an application of
the same corrected POOL-HASH success theorem. The final wrapper therefore
preserves that source proof unchanged. There is no new request-target
assumption. Work continues through the complete relative witness despite
the three refuted universal propositions; their existing compiled
counterexamples are not rerun.

## Every remaining hypothesis by class

The ten top-level proof binders of `relative_whole_and_consistent15` are
listed here, including the two candidate handle predicates. Supplied keys,
infos, byte bindings, bumps, guards, release/backwards functions, lamport
interpretation, base copy, background bank, Rent and runtime are value
parameters. No inhabitant of an opaque key/handle carrier is manufactured.

| Binder | Class and exact remaining content |
|---|---|
| `fixed : Fixed10` | Adopted argument-determined rows, expanded below. |
| `chunks : poolChunksM31_12` | Adopted Rust core row, owner decision 18 November item 11: positive-size M31 Chunks construction and iteration return, with their stated logical view. |
| `keyReturnTotality14 : PubkeyBytesTotality14` | Candidate row A, with the owner: for every supplied Pubkey there exist 32 bytes returned by `to_bytes`. Separate from the adopted successful-observation inverse; no adoption is credited. |
| `dataHandlesDistinct14` | Candidate row B, with the owner: `Function.Injective (fun i => (raw i).data)`. |
| `refGuardsDistinct14` | Candidate row B, with the owner: `Function.Injective g`. These handle conditions are stated, not inferred from distinct keys. |
| `programsDifferent` | Domain: `pool ≠ token`. |
| `unique` | Domain: the eight supplied account keys are injective. |
| `tokenKey` | Domain: `(raw 7).key = token`. |
| `nonzeroKeys` | Domain: `NonzeroKeyDomain14 token raw`, requiring master, mint and Token keys to differ from the zero-byte constructor key whenever that constructor returns it. |
| `nonzeroBindings` | Domain: deployment, registry, authority and binding byte arrays each differ from 32 zero bytes. |

The eleven unchanged members of `Fixed10` are:

| Members | Adopted class and scope |
|---|---|
| `poolPubkeyEq`, `poolPubkeyBytes`, `poolAsRef10` | SdkTypeModels: exact key equality, successful bytes/constructor inverse plus constructor existence for byte arrays, and as_ref conditional on successful to_bytes. Arbitrary-key bytes totality remains row A. |
| `poolAccountMeta` | SdkInstructionBuilders: the two actual AccountMeta constructor equations. |
| `poolSliceArrayEq`, `poolSliceArrayNe` | CoreArraySliceOps: exact length-sensitive byte comparison equations. |
| `poolIsOkAnd`, `poolResultOk`, `poolDeposit10` | CoreOptionResultCombinators: the stated equations, delegating to the supplied closure/Default method where required. |
| `poolFind10` | SdkAddressDerivation: successful FIND implies the bump-extended CREATE equation; no global PDA success. |
| `poolChunks10` | CoreSliceIteratorModel: the retained successful U8 iterator projection. M31 return content is separately `chunks`. |

The theorem's conclusion still contains the original conditional boundary:
`PoolBorrowCarried cells → poolAccountInfoClone → Obs14 ... →
HandlerSuccess10 ... ∧ HypothesesExceptHandler10 ...`.
These are remaining conditional hypotheses too; removal of Closed does
not assert an unconditional deployed SDK execution. The two S2 predicates
are adopted own-cell and clone projections. `Obs14` lists individual
primitive successes for this execution, classified as follows:

| Observation family | Class / complete site family |
|---|---|
| Master/lane/page/mint/source/vault borrows and matching Ref reads | S2TrustedSdkBorrow, environment-dependent; accounts 0,1,2,3,4,6. Repeated lane/page reads reuse the identical full result, release function included. |
| Key bytes and inverse constructors | SdkTypeModels, argument-determined; master, lane, Token, mint, source authority, vault authority and zero roles. |
| Two CREATE and three FIND observations | SdkAddressDerivation, argument-determined; master/lane load and page/vault/vault-authority derivations, with the same exact seed terms. |
| Loader and legacy Token ids | SdkConstant, argument-determined, one specified result per external. |
| Five clones | S2TrustedSdkBorrow, environment-dependent, in order 4,3,6,5,7. |
| One unsigned copy, indices 0 and 2 | RuntimeCpi + S2TrustedSdkBorrow, environment-dependent, at that same plan and settlement slice. |
| Three writes | AccountWriteBoundary, environment-dependent: lane [0,768), page root [128,160), page filled [56,58). |
| Length, emptiness and lamports | S2TrustedSdkBorrow, environment-dependent, each of the eight supplied infos. |
| Stack height and transaction-level height | RuntimeStackHeight / SdkConstant: the two separate observations each return one. |

The full primitive equations and exact call arguments are unchanged
`Obs14` and its five stage predicates, reproduced in the
[round-14 statement source](BORROW-FIX-ROUND14-20261118-evidence/STATEMENTS.md)
and described in the [round-12 site table](BORROW-FIX-ROUND12-20261118-evidence/EXTERNAL-SITES.md).
The finite check covers their equal-argument compatibility, own-cell and
clone projections, inverse bytes and FIND/CREATE alignment. It is not a
SHA-256/PDA evaluation or an assertion that these observations occurred.
No successful Aspis helper or physical Layer 1 clause has been added as a
hypothesis. The constructed root and unchanged conclusion contain all
round-10 antecedents, including handler success, under that conditional
boundary.

## Axioms, validation and reuse

[COMPILES.json](BORROW-FIX-ROUND15-20261118-evidence/COMPILES.json) publishes
the new module's exact source hash, source revision, attempt, exit, wall
time, peak RSS, swap, cap, literal outputs for all four `#print axioms`
commands, and ordered relative path list with its digest.
[AXIOMS.md](BORROW-FIX-ROUND15-20261118-evidence/AXIOMS.md) reproduces the
final theorem's entire output and maps every one of its 52 emitted external
declarations to its trust row. The other axioms are exactly `propext`,
`Classical.choice`, `Quot.sound`. Conservative closure includes dormant
runtime methods; it is not the selected-path call list.

The sole new compile is `BFIX15-relative-witness-01`, exit 0, wall 0:01.60,
peak RSS 4,734,212 KiB, swap 0. It compiled the smallest and only new module
from committed source revision `697c2480fa40c76d1b26979af870bcb98b478709`,
source_sha256 `b531fd7ca0449353d2ef127744f33c86a747457e770af8cedd9712af97871951`.
HOLD was absent at launch. The existing lane runner and reference links
were reused with the read-only POOL-HASH overlay inserted immediately
after the lane overlay. One capped slot ran: MemoryHigh 6 GiB, MemoryMax
8 GiB, MemorySwapMax 0. No unchanged compile was rerun.

Environment: X21, pin `25693841f3e`. The installed joint path-list digest is
`f622813c50e1b0cbf0055854cd0ef93a2f3619084e0254638e54e0672a905a5d`,
matching `env/x21/lean_path_joint.txt`. Pool Funs/Types were rechecked as
`610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` /
`1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`.
The ordered lane-relative [LEAN-PATH.txt](BORROW-FIX-ROUND15-20261118-evidence/LEAN-PATH.txt)
has digest `3b1232a43217f861bf52ed1f6cc12444f706e18351ef93b189cc2212480f083a`.
Raw logs remain in `receipts/BFIX15-relative-witness-01/` on the build host.
The lane footprint is 30,396 KiB.

Read the full repository AGENTS.md; round-10 through round-14 records and
Lean files; the three BORROW-FIX lead reviews of rounds 12–14; all three
POOL-HASH lead reviews, its round-3 record and the round-12 external-site
table. Merged `origin/future-version` first (fast-forward to `89d9f1c0372`),
then `origin/aspis/pool-hash-20261118` at `038087a1441`, without conflict.
A later lead merge incorporates `84f1d132a2e`; it changes unrelated RR
sources, leaving the compiled dependency closure unchanged. Accepted
BORROW-FIX and POOL-HASH proofs and their matching receipts were reused.
No package replay, frozen certificate replay or arithmetic gate ran.
Mac free space was checked before every commit and merge and remained
above 160 GiB. The proof and round evidence are new files; the requested
Round 15 append is the sole earlier-record change. No key or authority
operation occurred.

Out of scope: proving the Closed targets (POOL-HASH lane); proving any clause
of the Layer 1 statement; other execution kinds; re-establishments.
Remaining blocker: owner disposition of candidate rows A/B and the
separate Layer 1 proof. Next deliverable: settle those row/domain items,
then prove the unchanged Layer 1 statement clause by clause. The present
relative witness does not lift any suspension.

Status: target not yet established.

landing check exits 0.
[LANDING.json](BORROW-FIX-ROUND15-20261118-evidence/LANDING.json).
