# Round 42 -- transaction-level inhabitants of Tx41, one per kind

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND42-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND42-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND42-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND42-20261118-evidence/AXIOMS.md).

## Result

For each of the six kinds of `Tx41` there is now a theorem that builds, on the tuple of the kind's earlier joint witness, an
`ObservedTransaction13` and receipts, proves every field of `TxFacts41` for them, supplies the kind's own antecedent and
frame from the witness, and returns an inhabitant `x : Tx41 pool token t rss` of the right constructor together with
`PhysicalTransaction` and `SolvencyConclusion4` for its vault (by `layer2_all_kinds41 x`). Deliverable (1) (ExistingSamePage,
`tx_witness42_existing`) and deliverable (2) (the other five) are complete. Deliverable (3): no conflict was found between
`TxFacts41` and any kind's antecedent, so no finding is compiled. All eleven new modules compiled on the first compile of
their final text (earlier failed attempts, which stopped on identifier and elaboration errors, are not committed receipts).

## The transaction

AspisTxPreimage42.lean:
* `TxOf42 root before` (line 32): the committed transaction whose instruction list is `[root]`, with `entry = root.pre`,
  `tentative = root.post`, `committed = true`, and the single observed root `(root, [])` (no step list).
* `Preimage42 s fp prior nonce` (line 23): the state before validator preprocessing. Owners are those of `s`. The fee payer `fp`
  holds `prior` lamports. When `nonce = some (nk, d)` the durable-nonce account `nk` holds the data `d`. Everything else is `s`.
* `Rss42 token root` = `[scopedReceipts16 token [] root]`.
* `preprocess42`: `AspisContracts.RUNTIME_CUSTODY21.preprocess13 system (TxOf42 root (Preimage42 root.pre fp prior nonce)).1`
  from `system_program.id = .ok system` and, for a nonce account, that it is System-owned in `root.pre`.
* `txFacts42`: `TxFacts41` for `TxOf42 root before` from `system ≠ token`, the preprocess, and `PoolCalls11 pool root = 1`; the
  other five fields hold by construction.

The fee payer and the nonce account are free variables: the fee and nonce handling is not fixed to particular keys. The
witnessed transaction is therefore a family indexed by `(fp, prior, nonce)`.

## The six theorems (statement = the cited witness statement with one more conjunct)

Each theorem has the hypotheses of its cited witness and the same conclusion, with a last conjunct under the same
carried/clone/observation hypotheses:

`forall fp prior nonce, (nonceSystem) -> exists x : Tx41 pool token (TxOf42 root (Preimage42 root.pre fp prior nonce)) (Rss42 token root), x.kind42 = k /\ x.vault = (a v).key /\ PhysicalTransaction ... /\ SolvencyConclusion4 ...`

| Kind | Theorem (file) | Built from | k, v |
|---|---|---|---|
| ExistingSamePage | `tx_witness42_existing` (AspisTxExisting42.lean) | `relative_whole_and_consistent23` | 0, 6 |
| FreshGenesis, program-owned | `tx_witness42_genesisOwned` (AspisTxGenesisOwned42.lean) | `genesis_witness29` | 1, 6 |
| FreshRollover, program-owned | `tx_witness42_rolloverOwned` (AspisTxRolloverOwned42.lean) | `rollover_owned_witness34` | 2, 7 |
| FreshGenesis, System-created, create_account branch | `tx_witness42_genesisSystem` (AspisTxGenesisSystem42.lean) | `genesis_system_witness40c` | 3, 6 |
| FreshRollover, System-created, create_account branch | `tx_witness42_rolloverSystem` (AspisTxRolloverSystem42.lean) | `rollover_system_witness40rc` | 4, 7 |
| Withdrawal, V1 registry | `tx_witness42_withdrawalV1` (AspisTxWithdrawV1_42.lean) | `relative_whole_and_consistent25` | 5, 12 |
| Withdrawal, V2 registry | `tx_witness42_withdrawalV2` (AspisTxWithdrawV2_42.lean) | `withdraw_v2_witness35` | 5, 12 |

`x.kind42` (AspisTxKind42.lean) is the constructor index, so each statement says which constructor it inhabits.
For the withdrawal, the shared builder `withdraw_inhabitant42` (AspisTxWithdraw42.lean) takes the antecedent on the witness root
`WitnessRoot22` and is used by both registry branches. For the two System-created kinds one helper branch is built here; the
transfer+allocate+assign and allocate+assign branches are the round 40 witnesses `40t`, `40a`, `40rt`, `40ra`, which are not repeated.

The Pool-call count (`onlyPool`) is computed on each witness tree by `poolCalls_witnessRoot42`, `poolCalls_genesisRoot42`,
`poolCalls_ownedRoot42`, `poolCalls_genesisSysRoot42`, `poolCalls_rolloverSysRoot42` and `poolCalls_withdrawRoot42`: the entry
call is addressed to the Pool, and the Token call (program id `token`, `pool ≠ token`), the System call (program id `system` by the
builder row, `pool ≠ system`) and the verifier call (program id `(a 9).key ≠ pool`) are not. `ids26_42` (AspisTxFresh42.lean) reads
the System and Token identities out of `Antecedent26`.

## Hypotheses, by class

Full table in PREMISES.md. Summary: the witness hypotheses are exactly those of the cited round (adopted rows inside `Fixed10`,
items 12 and 13, the DOMAIN conditions on keys and bindings, the std chunk row, the builder and metas rows of the System-created
kinds, the carried/clone rows and the observation list at the tuple's own arguments). Added by this round: `systemId` (OCCURRENCE,
the SDK constant) and `systemTokenRow` (ADOPTED) where the earlier theorem did not already carry them, and `nonceSystem`
(DOMAIN: a durable-nonce account is System-owned in the entry state). Row E (`thenRow`, CANDIDATE) remains a hypothesis of both
withdrawal theorems. Row S is, for the System-created kinds, the witness's own conclusion and not a hypothesis. No premise was
removed or weakened; no earlier statement was changed.

## What this establishes and what it does not

Established: `TxFacts41` is satisfiable jointly with each kind's antecedent, on the earlier witness tuples, for a one-root
committed transaction with a fee-payer and optional durable-nonce preimage. The composed theorem `layer2_all_kinds41` therefore
applies to a constructed transaction of every kind (one helper branch for the System-created kinds).

Not established, kept as stated scope:
* The transaction is built from the witness's own root and entry state. It is a satisfiability result for the premises, not a
  statement that any particular deployed transaction has these facts.
* `preprocess13` does not mention lamports. `prior` is an arbitrary `U64`; the relation between `prior` and the entry balance of the
  fee payer (the fee) is not stated or proved. The nonce account's data change is constrained only by `preprocess13`; nonce
  advancement semantics are not modelled.
* The observed root carries the empty step list; `rolledBack` is set to `before` and is not used because the transaction is
  committed. Failed transactions are not covered.
* The carried, clone and observation conjuncts remain hypotheses, as in the earlier witnesses. Row E and, for the System-created
  kinds, row S remain undischarged candidate rows. The two non-create_account branches of the System-created kinds have no
  transaction-level inhabitant here.
* Multi-instruction transactions, other Pool instructions, the verifier's soundness, release artifacts.

## Validation

`origin/future-version` fetched; already contained in the branch. Environment X21, pin 25693841f3e, lane overlay first, then the
read-only overlays (ordered list in LEAN-PATH.txt, as in round 41). Eleven new Lean modules, each compiled once in its final form
on the build host in a capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0); receipts in COMPILES.json; the largest compile
(the V1 withdrawal theorem) took 7.5 s wall and 6.3 GB peak RSS. No old module was recompiled; no old file was edited.
`#print axioms`: AXIOMS.md; every theorem depends only on the three logical axioms and declarations of the pinned emission.
No raised limits.

## Handoff

Established: `tx_witness42_existing`, `_genesisOwned`, `_rolloverOwned`, `_genesisSystem`, `_rolloverSystem`, `_withdrawalV1`,
`_withdrawalV2`, with the shared `preprocess42`, `txFacts42` and `withdraw_inhabitant42`. Assumptions: those of the cited
witnesses plus `systemId`, `systemTokenRow`, `nonceSystem`; row E for the withdrawal. Validation run: the eleven new modules;
everything earlier reused. Remaining blocker: rows S and E, the fee relation and nonce advancement semantics, transaction-level
inhabitants of the other two System-created branches. Next deliverable: the owner's decision on rows S and E, or the fee/nonce
relation of `preprocess13`.

landing check exits 0.

Status: target not yet established.
