# Round 21 custody contracts and attribution obstruction

The following are explicit remaining trust/refinement rows, not established
Lean theorems. None is inserted into a structure or used to assert a probability
bound. Actual validator instantiation of `atom`, `invoke`, `rollback`, and
`SourceCall21` remains open. These parameters are relations on executions, not
implementations selected in place of the deployed programs.

## SPL-LEGACY-EXEC21 (external program trust row)

For the measured, deployed legacy Tokenkeg program, its successful instructions
have the SPL Token state-transition semantics. In particular, for an existing,
initialized, non-native token account whose token authority is the canonical
Pool PDA (not a multisig or the system/incinerator special owner), a strict
decrease in its amount at a token instruction is a Transfer/TransferChecked or
Burn/BurnChecked from that account. Authority validation succeeds for its
owner or its recorded delegate; for the delegate, the delegated allowance must
cover the amount. For this non-multisig authority, validation requires the
runtime signer privilege. Transfer to a distinct destination of the same mint
subtracts the encoded amount from source and adds it to destination, with
checked arithmetic; self-transfer does not create a strict debit. An error
rolls back that instruction's changes. Token data cannot be changed directly
by a different program (RUNTIME-CUSTODY21). The decoder and deployed Tokenkeg
image must be linked to these semantics at release.

This row deliberately includes burns. A universal SPL "transfer only" contract
would be false. Transfer-only provenance additionally needs the Pool source
site restriction below. Non-native CloseAccount requires amount zero; absent
close authority falls back to the token owner, so **no close authority does
not mean unclosable**. Native-account closure needs separate treatment and
is excluded by POOL-VAULT-CONFIG21.

Primary source: [legacy token processor](https://github.com/solana-program/token/blob/main/program/src/processor.rs),
`process_transfer`, `process_burn`, `process_close_account`, `validate_owner`.
This is documentation for the required contract, not a measurement of the
release Tokenkeg image and not an assertion that GitHub main is the deployment
pin. No Tokenkeg deployment image was queried in this round.

## RUNTIME-CUSTODY21 (validator/runtime trust row)

For every instruction and nested invocation in the transaction, account data
writes are permitted only to the account's owning program and through runtime
writable privileges. CPI privileges cannot be escalated. For any canonical
Pool PDA carrying signer privilege in a callee, that privilege originates at
an ancestor Pool invocation's invoke_signed: the runtime derives that address
from the supplied seeds and the **calling program id**. A caller cannot
originate another program's PDA signature. Signer privilege can be inherited
and forwarded by descendant CPIs; it need not be originated by the immediate
caller of the Token instruction. Off-curve PDAs cannot acquire ordinary
transaction-signature privilege. Seed-family separation and authenticated
canonical address/history facts remain separately necessary.

The ordered instruction/CPI/write trace is complete and faithful to validator
execution, including every writable-account effect and success/failure result.
Nested failed calls roll back to their entry states. Top-level instruction
failure aborts instruction effects. Full transaction endpoints also contain
fee effects and, for validated durable-nonce transactions, the retained nonce
advance. These runtime preprocessing and rollback effects must instantiate
`atom before entry` and `rollback before entry tentative rolledBack` in the
new relation; no claim that failed physical post-state equals original pre-state
is made.

Primary references: [invoke_signed](https://docs.rs/solana-cpi/latest/solana_cpi/fn.invoke_signed.html),
[transaction semantics](https://solana.com/docs/core/transactions),
[nonce failure semantics](https://solana.com/docs/core/transactions/durable-nonces).
The deployed runtime version and feature set remain a release evidence item.

## POOL-VAULT-CONFIG21 (named invariant row; not yet proved inductively)

At each reachable initialized canonical-vault prefix, the account is owned by
the legacy token program, its token authority is the canonical Pool vault
authority PDA, delegate=None, delegated_amount=0, close_authority=None,
is_native=None. Creation and every preserved-state transition, including
other transaction instructions and all prior deployed Pool versions, must
establish/preserve these fields. This is a custody configuration invariant,
not a cryptographic assumption and not a blanket assumption that payouts are
settlements. `SourceCall21` alone does not establish it.

Pinned source evidence (3df10bfced17): processor.rs:919-945 rejects initialized
vault copies with a delegate, native reserve, nonzero delegated amount, close
authority, wrong token owner, mint or authority. processor.rs:990-1021 creates
with the canonical vault bump, builds InitializeAccount3 with the canonical
vault authority, and checks the returned copy. vault.rs:320-329 and 525-533
reject the same unsupported configurations at deposit/withdrawal planning.
These are checks at particular calls, not a proof of the all-prefix invariant.
SPL InitializeAccount3 initialization semantics and history preservation remain
required. No inductive invariant is claimed from rejection checks alone.

## POOL-CUSTODY-SITES21 (source refinement target)

Every reachable invocation that originates a signer for the canonical vault
AUTHORITY seed family must be one of the enumerated withdrawal sites and must
call legacy Token TransferChecked with source=that vault, destination and amount
from that invocation's checked plan. It must never originate or forward that
privilege for Burn, Approve, SetAuthority or CloseAccount. Different seed-family
signatures cannot satisfy this authority. The restriction must hold over every
deployed Pool version at this program id; PoolUpgradeAuthority stays a row.
This restriction plus SPL-LEGACY-EXEC21 and POOL-VAULT-CONFIG21 gives
transfer-only provenance, but does not identify which top-level Pool call
caused a transaction's net debit.

Pinned source path inventory:

| Path | Evidence at pin | Treatment |
|---|---|---|
| ASQ8 terminal withdrawal | pair_forest.rs:2683-2708; vault.rs:630-655 | Signed TransferChecked; exact local settlement already proved in terminal_process_physical_settlement. Multiple such roots per transaction remain possible at the interface. |
| ASQ8 private transfer | optional withdrawal plan None in settle_terminal_withdrawal_v1 | No token settlement CPI in this branch. |
| AS8D deposit | pair_forest.rs:1260-1306; vault.rs:257-369 | Unsigned source-to-vault TransferChecked, not a vault refund. Taking a canonical vault as deposit source would require its PDA authority already to be a signer; the top-level entry rejects CPI (processor.rs:1095-1099), and an ordinary transaction cannot sign that PDA. This exclusion needs the runtime row. |
| AS8I initialize; AS8C checkpoint | processor.rs:1126-1155; initialization above | Creation/rent System CPIs, plus InitializeAccount3; no positive token debit. Distinct signer seed families are covered by the round-15 inventory. |
| ASF8 full terminal | processor.rs:1185-1201; pair_forest.rs:2775 onward | Feature-gated alternative transport into the same terminal settlement; must be routed to its own source run if enabled. Not silently classified as the compact ASQ8 call. |
| Legacy pair withdrawal | processor.rs:1219-1239; pair_processor.rs:552-564 | A second vault debit path if pair-afterstate-evidence is enabled. Has the same authority seed prefix and checked transfer plan; requires its own acceptance/experiment bridge. Not covered by PaymentRun19. Feature is documented as undeployed in Cargo.toml. |
| Legacy pair private transfer | processor.rs:1202-1218 | Feature-gated; no token withdrawal settlement. |
| Deposit refund / vault admin / close | frozen dispatch processor.rs:1126-1243; token builders vault.rs | No such handler in the enumerated dispatch. Absence here is source inspection, not a newly proved whole-program reachability theorem. |

The already accepted round-15 signing-site/seed-prefix inventory and round-19
history obligations remain in force. No new history discharge is claimed.

## The requested payoutFields inference fails for the aggregate event

Even granting all custody rows, two exact authorised settlements of 5 from
one vault to one destination give balances `(20,0) -> (15,5) -> (10,10)`.
The old physicalPayout19 observes amount=10. Each decoded instruction has
amount=5. Custody identifies a set of authorising calls, not one call whose
amount equals the transaction delta. The compiled ExactDelta21 countermodel
isolates this failure using precisely the exact local delta equations. It is
an arithmetic/interface countermodel, not an executable adversarial fixture
or a claim that two concrete cryptographic proofs were constructed.

There is a separate destination-attribution issue: another instruction can
credit the observed destination while a Pool transfer debits the vault to a
different destination. Equal aggregate deltas do not identify a transfer edge.
The new relation intentionally does not impose account exclusivity. A selected
successful Pool call could also be a private transfer while another root
performs a withdrawal. Thus payoutFields (even the Withdrawal constructor)
cannot follow from transaction commit plus the existence of selected run H.

STOP on the requested unconditional field derivation, under AGENTS.md security
sections 2-4. No silent single-Pool-instruction assumption is introduced. Next
work must use an **attributed individual settlement event** (root/CPI identity,
source, destination, amount, decoded statement), or prove a separate aggregation
security theorem. This is a change to the event that must be explicit. The
round-21 inequality retains payoutFields and labels the narrower realized event.
