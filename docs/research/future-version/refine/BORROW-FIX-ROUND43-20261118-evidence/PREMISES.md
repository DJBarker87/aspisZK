# Round 43 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit. Classes as in rounds
40 to 42: ADOPTED row, PROJECTION of an adopted row, CANDIDATE (not adopted), OCCURRENCE (observation at the transaction's
own data), DOMAIN, STRUCTURE (wiring of the observed execution tree), DERIVED.

## `sequence_solvency43` (AspisSequence43.lean)

| Hypothesis | Class |
|---|---|
| `width : initial.copied_data.deref.val.length = 165` | DOMAIN (physical post-initialisation width of the vault, as in `Layer2Statement`) |
| `start : before key = initial` | DOMAIN (the sequence starts from the vault image) |
| `thread : Transactions13 ts before after` | the sequence relation itself |
| `classes : List.Forall₂ (TxClass43 pool token key) ts observations` | the per-transaction classification below |

## `TxClass43`, constructor `kind`

`x : Tx41 pool token t rss` and `x.vault = key` (DOMAIN: the sequence is about this vault). The premises are those of round 41
and its constructors: the adopted rows bundle, row S inside the two System-created constructors, row E inside the
withdrawal constructor; nothing else.

## `TxClass43`, constructor `failed`

| Hypothesis | Class |
|---|---|
| `committed : t.1.committed = false` | the class |
| `receipts : rss = []` | the class (a failed transaction has no effective receipts, as in `PhysicalTransaction4`) |
| `row : FailedTransactionRow43 system t.1` | ADOPTED (owner item 10, 18 November 2026; the corrected failed-transaction row; `RuntimeAtomic6` is not used) |
| `preprocess : preprocess13 system t.1` | ADOPTED contract hypothesis, the same one `TxFacts41` carries; NOT stated by the failed-transaction row, which relates `before` and `rolledBack` only. It supplies `(entry key).copied_data = (before key).copied_data` |
| `systemDifferent : system ≠ token` | DOMAIN (adopted row `poolSystemTokenDistinct` supplies it for Pool transactions) |
| `vaultOwner : (t.1.before key).copied_owner = token` | DOMAIN: the vault is Token-owned, hence neither the fee payer nor a nonce account (both System-owned in the row). Not derived here from the sequence's initial image, because nothing in `PhysicalTransaction` constrains the owner of the vault after a committed transaction |

## `TxClass43`, constructor `foreign`

| Hypothesis | Class |
|---|---|
| `committed`, `rootEnumeration`, `threading`, `receiptAssembly`, `preprocess`, `systemDifferent` | as in `TxFacts41` (the Pool-call count is replaced by `foreignOnly`) |
| `vaultOwner` | DOMAIN, as above |
| `aborts : ∀ e ∈ t.1.instructions, AllCallsSucceeded e` | ADOPTED (owner item 9, RuntimeErrorAborts, committed branch) |
| `roots : every observed root is a call` | STRUCTURE (a transaction instruction is a root call) |
| `foreignOnly : no call in any root tree is addressed to the Pool or to the Token program` | the class |
| `wiring : Endpoints4 pool token [] r.1` | STRUCTURE (tree wiring of the observed execution; no adopted row states it for a foreign program; the Pool kinds obtain it from the emitted Pool semantics) |
| `writes : ForeignWrites43 ...` | PROJECTION of the adopted data frame `rawForeignWrite16` taken at each atom of the observed tree, with `current` the program of the enclosing call, together with the vault being Token-owned at every atom's before state (DOMAIN; the row that would give it, `RuntimeOwnerChange8`, is labelled pending in its source file, so it is kept as a premise) |

The unpassed-account row (`RuntimeCpi.unpassedAccountsAt18`, R:131) is not used: as formalised it equates a reached call's whole
`pre` and `post` states, `Frames4` is atom-level, and its adopted wording concerns CPIs.
