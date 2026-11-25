# Bounded payment session

Status: target not yet established.

`PaymentSession::approve` owns a fresh immutable `PreparedSpend`. The single
approval receives its exact encoded request, retained payer, total lamport
allowance and finite publication-call budget. A request or amount change needs a
new prepared spend and approval. The local adapter records two explicit harness
approvals (transfer, withdrawal), rather than treating each ephemeral funding
signature as a new approval. This is a local test adapter, not a shipped UI.

Each `prove` charges the session before public-state preflight and then calls
the existing fresh OS entry path. The PreparedSpend counter independently caps
entry invocations. Failures never restore either counter. Success registers the
artifact's selected address. `submit_session` consumes that session-issued
artifact, checks request and payer, and never accepts the same artifact twice.

Before any delegated funding signature, it charges proof-account rent plus the
base's reserve, exact lookup-table rent and the payer funding-transaction fee.
This is a conservative gross outlay bound: costs later paid by the base are
already bounded by the funded reserve, and refunds never replenish the session.
Overflow/insufficient allowance fails before funding/upload. Uncertain outcomes
retain authority and the already charged allowance for reconciliation. Fresh
re-proofs use the same request and remaining allowance without another approval.

The concrete RPC signer is a trusted effect boundary. `approve_payment` must
present/approve the bound request and budgets once; `fund_authorized` must use
that delegation without another prompt. The trait's defaults fail closed.
Sessions are memory-only; no automatic crash resume can reset a budget. Reconcile
retained plans/outcomes and seek a new approval to start a replacement session.

Tests plant bypassed request/payer checks, allowance checks, call decrement and
an extra funding approval. Synthetic finalized failure/success exercises two
submissions; the real local run separately exercises the OS re-proof path.
These are finite tests, not a payment-session refinement proof.
