# VAULT-CONS Round 8 — adopted owner-reassignment text not located

Status: target not yet established.

The ONE deliverable is not established: neither the per-WRITE Token ownership
invariant nor the per-committed-transaction receipt-only amount fold is proved.
This is the brief's explicit STOP if no adopted row states ingredient (i).
It is a trust-text/interface finding, not a counterexample to real validator
execution and not a claim that the requested property is false.

Fetched origin and merged origin/future-version first (both exit 0), fast-forward
59c2df3dabd to f689af8c5f8fe6bd41caaef522c4f3faede8b2d8. Branch:
aspis/vault-cons-20261117. Read /Users/dominic/ZK/AGENTS.md completely,
the round-7 lead review, VAULT-CONFIG and ROUND13, and the actual sequence,
root, complete-trace and round-7 reduction statements. Exact immutable input
revisions and SHA256 values are in [ROUND8-INPUTS](VAULT-CONS-ROUND8-INPUTS.json).

## Closest adopted text, quoted exactly

[P1-ACC-ROUND21-CUSTODY](P1-ACC-ROUND21-CUSTODY.md), RUNTIME-CUSTODY21:

> For every instruction and nested invocation in the transaction, account data
> writes are permitted only to the account's owning program and through runtime
> writable privileges. CPI privileges cannot be escalated.

Its complete-trace paragraph begins:

> The ordered instruction/CPI/write trace is complete and faithful to validator
> execution, including every writable-account effect and success/failure result.
> Nested failed calls roll back to their entry states.

These adopted statements concern data writes, trace completeness and rollback.
They do not state that program-owner reassignment is permitted only to the
current owning program and only with zeroed data. The owner field is separate
from account data in the existing physical carrier. Completeness does not
supply a missing transition restriction. No stronger owner-only rule is inferred
from the word “write”.

The adoption is recorded in OWNER-DECISIONS-20261117 item 6; item 7 adopts
RuntimeFaithful31's ordered calls/writes fold. Neither item supplies the missing
owner-reassignment rule. The SPL row says successful Token instructions have
SPL state-transition semantics, but that cannot restrict arbitrary foreign
program owner assignments without the missing runtime ingredient.

## The 4 and 10 November decisions and runtime inventory

Audited at research f30a26b3e751d428cba81a4d567e679a51aef0cf:

* docs/research/100bit-spend-path-20261013/design/C3-BIN-20261021.md:6311–6321
  records the 4 November acceptance of RuntimeReturnData and RuntimeMemcmp.
  Its standing delegation says future runtime assumptions of the same class
  “must still be recorded as trust rows and reported.” A class permission is
  not a recorded owner-reassignment row; this lane does not add one.
* The same file:7079–7087, 10 November RuntimeCpiAccountView, frames unpassed
  keys and refreshes passed keys from the callee's final value. Clause 2 ends
  “nothing else is said about that value.” It does not restrict reassignment.
* design/TRUST-INVENTORY-APPENDIX-DRAFT-20261027.md:369–420 records these
  accepted/added rows and their scope. No current-owner/zero-data assignment
  row was located there.
* docs/research/100bit-spend-path-20261013/evidence/pin2-replay-20261111/
  ASPIS-TRUST-ROWS-20261112.md:67,103 and its subsequent RuntimeCpi clauses
  specify callee semantics, account refresh, writable frames and source-order
  threading. They do not state the requested general assignment restriction.

Two closer historical observations were found; neither is adopted text:

* AUTHENTICATED-PARSER-AUDIT.md:123–130 says “The account-owner runtime
  disallows a foreign program modifying these data, and transferring ownership
  requires zeroed data.” It cites solana-transaction-context 4.2.1
  instruction_accounts.rs, set_owner/can_data_be_changed, source SHA256
  d55be03bca6708e41b5d92a3fc24da0791c0d0bfb89cd4cc2e4969d6f91bdc79.
  That is a source audit observation, not an adopted trust row. This round
  neither rechecks that dependency nor attributes it to the deployed runtime.
* design/POOL-LIFECYCLE-SCOPE-20261026.md:75 says “Only current owner
  modifies/debits/changes length; readonly prevents writes; owner reassignment
  needs zero data.” Its opening explicitly says “Decision support only” and
  “No ledger row is removed, no trust item is adopted”. It cannot be promoted
  to an adopted row by citation.

The quotations above are repository evidence, not new runtime contracts.
The missing adopted rule is not supplied as a structure field, callback,
per-prefix owner hypothesis, axiom, or strengthened traceComplete6 definition.
Ingredient (ii)'s new SPL owner projection and processor-line proof are not
claimed: work stops at ingredient (i), as explicitly required by the brief.

## Consequence for the requested induction and receipt fold

committed_sequence13 (AspisVaultTransactionSequence13.lean:122), Transactions13,
CommittedTrace13 and Root13 remain unchanged. They provide their accepted
boundary custody facts under the full retained operational packages, including
pending EntryOwner and RuntimeAtomic6 status. They do not establish the owner
at every raw WRITE predecessor. traceComplete6 remains observed = validator
plus Raw6 on the same writes/exec, without owner-assignment semantics.

Round 7's combined_token_writes7 and foreign_write_amount7 remain the exact
reduction: the first joins inclusive Token-body effects with G1 endpoints;
the second needs Token ownership at that immediate raw-write predecessor.
Round 7's already compiled diagnostic separates that premise from boundary
ownership and amountEffect3. No diagnostic is substituted for the requested
positive induction. Consequently the transaction endpoint amount has not been
proved equal to the fold of receipts' amountEffect3 effects.

## Validation and handoff

No Lean file, theorem, hypothesis, contract, model, Rust, emission, or compiled
object is added or changed. No compile, axioms audit, manifest, heavy gate,
SBF rebuild, deployment query, transaction, wallet/key operation or cleanup ran.
New compile target/command/source hash/exit/wall/RSS/swap/axioms: N/A.
The adopted-text STOP precedes a compile. No X21 proof credit is claimed.

Reuse by reference: [ROUND7-COMPILES](VAULT-CONS-ROUND7-COMPILES.json), final
VAULT-CONS-r7-write-05 (exit 0, 1.94 s, peak 4,721,656 KiB, zero swaps),
[ROUND7-AXIOMS](VAULT-CONS-ROUND7-AXIOMS.json) and
[ROUND7-REUSE](VAULT-CONS-ROUND7-REUSE.json), and the accepted ROUND13 receipts.
These are historical evidence for unchanged results, not a new replay or new
source/object fingerprint audit. Their X21 path has state-rekey, rekey, vault,
vcons overlays before x21env/joint/out; Pool emission 4d5140e0925, pin
25693841f3e. No overlay was written or host compile launched this round.
Landing review is recorded in ROUND8-LANDING.json; evidence checking is not
acceptance of the missing theorem.

Established this round: the cited adopted text does not state ingredient (i);
no new formal claim. Assumptions: none added or discharged; earlier operational
contracts and physical-instantiation obligations remain unchanged. Remaining
blocker: locate an adopted current-owner/zero-data reassignment row, or have
the lead explicitly record/adopt the exact runtime row before its projection.
Next deliverable after that boundary is resolved: source-cited SPL program-owner
preservation, complete-trace per-WRITE ownership induction, and the requested
receipt-only transaction fold. No automatic adoption is inferred here.

Out of scope: custody exclusion of unmatched debits (round 6); Frozen-input
coverage; composition; the composed conservation proof; the deployment
observation; NULLIFIER and double-spend.

Status: target not yet established.
