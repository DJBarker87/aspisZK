# VAULT-CONS round 9 — source counterexample to Token program-owner preservation

Status: target not yet established.

The ONE deliverable is not established. The requested ingredient “Token never
reassigns owner”, including the assertion that CloseAccount does not reassign
within the transaction, is false in the exact reference processor already pinned
by this lane. This is a source-level counterexample, not a failed Lean proof.
The brief's binding rule applies: “If a stated obligation is false, STOP and
report the counterexample; do not weaken the statement silently.” No such
projection is introduced as an SPL-LEGACY-EXEC21 contract hypothesis.

Merged origin/future-version first, fast-forward a700d1501f5 to
546fefa383a65b973dcbd4fb25637808e285e483. Read /Users/dominic/ZK/AGENTS.md
completely, the round-8 ruling, VAULT-CONFIG and ROUND13, and the full statements
of committed_sequence13, Transactions13, CommittedTrace13 and Root13. The
source and input fingerprints, immutable URLs and numbered excerpts are in
[ROUND9-INPUTS](VAULT-CONS-ROUND9-INPUTS.json).

## Counterexample on the existing Initialized/non-native domain

The reference is solana-program/token
`3d53b934b90d5b5d5716553fbcbf63aa20a07c70`, program/src/processor.rs,
SHA256 `400cdf9d6d5d18cb3cade83abda7ad4ffb3894ede5e29c189cf8fa2dfa5160a1`.
This exactly matches [ROUND3-SOURCES](VAULT-CONS-ROUND3-SOURCES.json).
The [CloseAccount dispatch](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L922-L924)
reaches process_close_account. Its satisfiable input is a writable, initialized,
non-native account with amount zero, no delegate, no close authority, a signing
ordinary token authority, a distinct writable refund destination and no lamport
addition overflow. Unpacking and the zero-balance check succeed (:681–684);
close authority defaults to token authority (:686–688), which validate_owner
accepts (:987–1022). Lamports are refunded and cleared (:700–705), and
[the deletion helper is called](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L700-L708).
The on-chain implementation is:

```rust
#[cfg(target_os = "solana")]
fn delete_account(account_info: &AccountInfo) -> Result<(), ProgramError> {
    account_info.assign(&system_program::id());
    account_info.resize(0)
}
```

These are [lines 1041–1045](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L1041-L1045).
The account's PROGRAM owner changes from Token to System, and data becomes
empty. The non-Solana helper also assigns System (:1029–1037). This is not a
SetAuthority change to the authority encoded inside token data.

This refutes the universal processor ingredient, even on initialized,
non-native inputs; it is not a malformed-input/domain-boundary objection.
It does **not** construct a close of the selected canonical PDA vault under the
complete Root13 source/custody premises. No counterexample to that narrower
vault theorem, the real protocol, or the receipt-fold conclusion is claimed.
Excluding reachable closes of that particular vault needs a source/provenance
argument; it cannot be replaced by the false universal ingredient. No close,
refund, account creation or wallet/key operation was executed for this audit.

## RuntimeOwnerChange8: source check and pending status

The runtime source of the prior audit is solana-transaction-context **4.2.1**,
transaction-context/src/instruction_accounts.rs, SHA256
`d55be03bca6708e41b5d92a3fc24da0791c0d0bfb89cd4cc2e4969d6f91bdc79`.
Downloaded crate .cargo_vcs_info.json pins Agave
`c4b48df969a9e4f121e14a389bd7bec34c752507`; the immutable upstream file and
crate file match that hash and the prior AUTHENTICATED-PARSER-AUDIT:123–130.
WORST-CASE-COMPUTE:71 separately identifies the harness as LiteSVM 0.16.0 /
Agave 4.2.1. This identifies the recorded reference runtime, not an observed
validator deployment or its feature set; the latter remains open in
P1-ACC-ROUND21-CUSTODY:66.

The actual [set_owner check, lines 91–110](https://github.com/anza-xyz/agave/blob/c4b48df969a9e4f121e14a389bd7bec34c752507/transaction-context/src/instruction_accounts.rs#L91-L110), includes:

```rust
if !self.is_owned_by_current_program() {
    return Err(InstructionError::ModifiedProgramId);
}
if !self.is_writable() {
    return Err(InstructionError::ModifiedProgramId);
}
if !is_zeroed(self.get_data()) {
    return Err(InstructionError::ModifiedProgramId);
}
```

Only after these checks does it copy the new owner (:108–109); is_zeroed
(:373–383) accepts empty data as well as all-zero bytes. There is **no executable
check in this set_owner implementation**. The brief's fourth condition,
non-executable, cannot be quoted from this function at this reference pin.
A different runtime/feature interpretation or an independent reachability
argument would be needed to justify it; neither is silently supplied here.

The supported three checks have a logical satisfier: current program equals
old owner, writable account, empty data, different requested owner. A violator
is the same owner-changing transition with a foreign current program; set_owner
rejects it with ModifiedProgramId. Nonzero data or lack of writable privilege
also cause rejection. These are source-check examples, not compiled Lean
satisfier/violator theorems or physical executions. They do not validate the
extra executable condition.

The requested full RuntimeOwnerChange8 remains a **named pending proposal**,
NOT adopted and NOT instantiated. No contracts/RuntimeOwnerChange8.lean is
installed: the exact requested source-backed statement has the additional
unsupported executable clause, and the downstream universal SPL ingredient is
already refuted. Installing a weaker row under that name would change the
requested statement. Installing a false SPL row as a hypothesis would conceal
the counterexample. Neither is done. This reports the proposal and both source
issues for the lead's owner batch; no message was sent to another person.

## Consequence and next concrete deliverable

The accepted configuration result remains unchanged:
committed_sequence13 (AspisVaultTransactionSequence13.lean:122) establishes
custody at root/transaction boundaries under its complete operational package.
Root13 contains pending EntryOwner; failed cases retain pending RuntimeAtomic6.
Neither implies ownership at all raw WRITE predecessors.

The adopted traceComplete6 still identifies complete raw trees and threads
actual endpoints with the same writes/exec. Round 7's combined_token_writes7
joins a successful Token body's combined effect to amountEffect3. Its
foreign_write_amount7 still needs ownership immediately before the write.
No new trace induction or receipt-only endpoint fold has been proved this round.
Those conclusions are not declared false merely because the proposed universal
processor ingredient is false.

Next: correct the processor projection to explicitly cover CloseAccount's
System-owner/empty-data outcome; resolve the runtime version/feature wording;
then prove from the existing source/custody evidence which owner-changing
branches are unreachable for the selected vault at raw occurrence positions.
That revised argument must be reviewed explicitly, without adding a no-close
premise or prefix-ownership field carrying the desired result. Only then finish
the receipt fold. This record does not silently substitute that revised target
for the ONE requested deliverable.

## Validation and handoff

Ran: source retrieval, exact hashes, immutable revision/line audit and landing
review ([ROUND9-LANDING](VAULT-CONS-ROUND9-LANDING.json)). No new Lean source,
contract, theorem, hypothesis, axiom or object was introduced. No compile target
exists after this source-level STOP: command/source hash/exit/wall/RSS/swap/axioms
for new Lean compiles are N/A. No host scope, manifest replay, runtime harness,
SBF rebuild or unchanged gate ran. The host inventory was read only; no overlay
was written or copied. No new Pool-dependent proof credit is claimed.

Reused by reference, without replay or a new object-fingerprint audit:
[ROUND7-COMPILES](VAULT-CONS-ROUND7-COMPILES.json), final
VAULT-CONS-r7-write-05 (exit 0, 1.94 s, peak RSS 4,721,656 KiB, swaps 0),
[ROUND7-AXIOMS](VAULT-CONS-ROUND7-AXIOMS.json), and
[ROUND13-COMPILES](VAULT-CONFIG-ROUND13-COMPILES.json). Their X21 environment
has state-rekey, rekey, vault and vcons overlays before x21env/joint/out, Pool
emission 4d5140e0925, pin 25693841f3e. These are historical receipts only.

Established: a pinned-source counterexample to the requested universal Token
program-owner preservation, and the precise recorded runtime owner-change
checks. Assumptions: none added, removed or discharged; EntryOwner,
RuntimeAtomic6 and RuntimeOwnerChange8 remain pending. Remaining blocker:
correct the false ingredient and resolve exact runtime wording before the
per-WRITE induction and receipt fold. This is a source audit, not a formal
source-to-model refinement or a deployment observation.

Out of scope: custody exclusion of unmatched debits (round 6); Frozen-input
coverage; composition; the composed conservation proof; the deployment
observation; NULLIFIER and double-spend.

Status: target not yet established.
