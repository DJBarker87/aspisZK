# Round 41 -- one composed theorem over the six one-instruction Pool transaction kinds

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND41-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND41-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND41-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND41-20261118-evidence/AXIOMS.md).

## Result

Deliverable (1) is built and compiled: a sum type `Tx41` of the six kinds and `layer2_all_kinds41`, which proves by cases from the existing plugs that for every one-instruction transaction of any kind the transaction is physical and the solvency inequality holds for the kind's vault. Deliverable (2) is built: `kind_witnesses41` collects the cited witnesses, one existence statement per kind. Deliverable (3) is in this record. No plug antecedent failed to match its case; the only bridge is the equality of two Pool-call counters. All three modules compiled on the first compile of their final text.

## Item 1: the composed statement

AspisAllKindsCalls41.lean:13 `poolCalls_eq41`: `BorrowFix16Plug.PoolCalls11 pool e = BorrowFix11.PoolCalls11 pool e` for every `Execution21` tree, by induction. The round 11 plug (used by ExistingSamePage and the withdrawal) and the round 16 plug (used by the fresh-page kinds) each define a counter of the same recursion under the same name; this lemma makes them interchangeable.

AspisAllKinds41.lean:
* `AdoptedRows41` (line 40): `poolSystemTokenDistinct` and `systemMetas33`, the two rows the System-created plugs take as separate premises.
* `TxFacts41` (line 46): the eight transaction facts common to the plugs.
* `Tx41 pool token t rss` (line 58): `existingSamePage`, `genesisProgramOwned`, `rolloverProgramOwned`, `genesisSystemCreated`, `rolloverSystemCreated`, `withdrawal`. A constructor carries the execution data of its kind and exactly the hypotheses of its plug.
* `Tx41.vault`: `(a 6).key` for ExistingSamePage, both genesis kinds; `(a 7).key` for both rollover kinds; `(a 12).key` for the withdrawal.
* `layer2_all_kinds41` (line 134): for `x : Tx41 pool token t rss`, `PhysicalTransaction pool token x.vault t rss ∧ SolvencyConclusion4 pool token x.vault [rss] t.1.before t.1.after`. Proof: cases; each case applies the plug named in the table of PREMISES.md to the constructor's fields. `SolvencyConclusion4` is the conclusion of `layer2_proved7` (AspisVaultPhysicalProof7.lean:187) for the one-transaction sequence `[t]`; the plugs derive it from the physical transaction and the initial vault width (165) by `layer2_proved7`.

Premises per kind (full detail in PREMISES.md):

| Kind | Rows and conjuncts |
|---|---|
| ExistingSamePage | `Antecedent16`, `TokenFrame17m`; the adopted rows are conjuncts of `Antecedent16`; the layer 1 statement is the proved `deposit_layer1_17m` |
| FreshGenesis, program-owned | `Antecedent29`, `CpiFrames26`; no row S, no row E |
| FreshRollover, program-owned | `Antecedent34`, `CpiFrames26`; no row S, no row E |
| FreshGenesis, System-created | `AdoptedRows41`, `Antecedent40` (genesis), `CpiFrames26`, row S (`SystemBodies26 system root`) |
| FreshRollover, System-created | `AdoptedRows41`, `Antecedent40` (rollover), `CpiFrames26`, row S |
| Withdrawal | row E (`poolThenSomeUsize24`), `WithdrawAntecedent18`; no row S |

Every kind also takes `TxFacts41`. Before/after: the same hypotheses per kind, regrouped; the counter in `TxFacts41` is the round 11 one and the fresh-page plugs receive it through `poolCalls_eq41`; the withdrawal plug's third conjunct (a positive debit of the vault) is not part of the composed conclusion.

Plug mismatches: none. Each plug's hypotheses were supplied from constructor fields without an adapter, apart from the counter equality.

What this establishes: a reader can check one statement, `layer2_all_kinds41`, against the security contract for the single-instruction transactions of six kinds; the case split is the one in the table above. It is a composition of existing results and contains no new mathematics beyond `poolCalls_eq41`.

## Item 2: existence statements per kind

AspisAllKindsWitness41.lean: `KindWitnesses41` (line 36) is the conjunction of the unchanged statements (by `type_of%`) of the cited witness theorems, and `kind_witnesses41` proves it by those theorems:

| Kind | Witness theorem(s) |
|---|---|
| ExistingSamePage | `relative_whole_and_consistent23` (round 23) |
| FreshGenesis, program-owned | `genesis_witness29` (round 29) |
| FreshRollover, program-owned | `rollover_owned_witness34` (round 34) |
| FreshGenesis, System-created | `genesis_system_witness40c`, `40t`, `40a` (round 40; the three helper branches) |
| FreshRollover, System-created | `rollover_system_witness40rc`, `40rt`, `40ra` (round 40) |
| Withdrawal | `relative_whole_and_consistent25` (round 25, V1 registry branch) and `withdraw_v2_witness35` (rounds 35 and 37, V2 registry branch) |

Each witness theorem gives, from its own hypotheses (adopted rows, domain conditions, observations at the tuple's own arguments), a tuple, a consistent observation set and, under the borrow-carried, clone and observation hypotheses, the antecedent and frame clauses of its kind (and row S for the System-created kinds). They are witnesses of the Layer 1 antecedents. They do not build the transaction-level data `t`, `rss` and the eight fields of `TxFacts41`, so `Tx41` has no constructed inhabitant here; the transaction-level premises are not shown satisfiable by this round.

## Item 3: what the theorem does not cover

* Multi-instruction transactions: `soleRoot` fixes one root instruction; sequences of transactions are the Layer 2 sequence theorem, not this statement.
* Other Pool instructions: only the six kinds above (deposit modes and withdrawal); initialization, state-changing administrative instructions and any other entry are outside.
* Other roots: a transaction whose other instructions touch the vault is not covered.
* The soundness of the proof verifier and the soundness, privacy and extraction statements of the protocol: this is an account-balance statement about the Pool program's execution, not a statement about acceptance of proofs.
* Row S and row E are premises, not discharged; row S is a candidate row, not adopted. `HelperLink40` is a premise of both System-created kinds.
* The adopted rows inside the antecedents are assumed as stated; the antecedent occurrence clauses (successful sites, handler success, borrow-carried, clone) are hypotheses of the statement, and their joint satisfiability is exhibited only by the witnesses of Item 2, relative to their own hypotheses.
* Satisfiability of `TxFacts41` together with each antecedent is not exhibited.
* Failed transactions: all six constructors take a committed transaction.
* Release artifacts: no connection to the frozen deployed binaries is made here.

## Validation

`origin/future-version` fetched; already contained in the branch. Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (ordered list in LEAN-PATH.txt, as in round 39). Three new Lean modules, each compiled once in its final form on the build host in a capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0); receipts in COMPILES.json. No old module was recompiled; no old file was edited. Earlier attempts on the first module (one failed on an identifier name before the final text) are not committed receipts. `#print axioms`: AXIOMS.md. No raised limits.

## Handoff

Established: `poolCalls_eq41`, `Tx41`, `layer2_all_kinds41`, `kind_witnesses41`. Assumptions: those of the six plugs, regrouped; row S for the System-created kinds, row E for the withdrawal. Remaining blocker: the transaction-level data of a joint witness (an `ObservedTransaction13` satisfying `TxFacts41` for each kind) and the discharge of rows S and E. Next deliverable: a transaction-level inhabitant of `Tx41` for one kind, or the owner's decision on rows S and E.

landing check exits 0.

Status: target not yet established.
