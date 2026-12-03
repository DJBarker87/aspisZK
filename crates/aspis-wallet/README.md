# Aspis wallet submission core

Status: target not yet established.

The native relayer flow is `relayer::{HttpRelay, prove_and_submit}` (the
`relayer_local` example exercises both payment variants). Fetch the whole `/fees`
table, compile the exact fee and shared payout into statement v2, prove locally,
then send one publication-only `/submit` request. The `relayer` binary funds a
fresh retained base and reuses the submission lifecycle with that base signing
OPEN, uploads, terminal and closes. The user's account has no payment signing or
SOL role. Refusal/lane movement requires a fresh proof; unknown outcomes require
reconciliation. This flow never calls the old self-funded submission APIs.
Deposits retain their existing user-signed flow.

Build with `cargo build --release --locked --manifest-path
crates/aspis-wallet/Cargo.toml --features aspis-r1-cost-probe/release-quick
--bin relayer --example relayer_local`. Run `relayer CONFIG.json`; the config
shape is [relayer-config.example.json](relayer-config.example.json). Use an
existing raw 32-byte funding seed file with mode 0600 and a retained recovery
directory with mode 0700. The RPC transport uses preinstalled `curl`; the service
supports configured local/devnet RPCs. Only loopback was exercised here.
See [RELAYER-DESIGN.md](../../RELAYER-DESIGN.md) and
[stage 3 evidence](../../evidence/relayer-20261127/STAGE3.md).

The remaining sections describe the older compiled wallet/session APIs.

Standalone workspace and lock file; the pinned root workspace, programs, prover
and statement source remain unchanged. Production samplers use the OS CSPRNG;
test RNGs are private. `PreparedSpend` holds an immutable public request and
compilation, charges an explicit finite call budget (including failures), and
calls `RealR1_client::prove_for_publication_os` once per `prove` invocation.
Use max_calls=1 for no automatic re-proof. A new destination/amount requires a
new compilation and proof; artifacts expose no mutation or rebinding API.

HW-SPEC section 10 governs the path. AS8D deliberately carries the public deposit
opening under K5', plus its K6 HPKE payload. Transfer/change openings are bound to
their commitments and pair slots in the immediately preceding ASC8 carrier.
ASQ8 has its canonical bump hints and the Pool's exact ordered accounts.

E1'' draws one fresh OS Ed25519 base and eight independent 32-character URL-safe
seeds per call. Nonce keys are create_with_seed addresses. `RetainBase` must
retain the base durably before proving/funding. An optional ON-DEVICE candidate
record supports conformance scans; never export unused seeds, keys or order.
Only the selected seed/address enters `ProofArtifact` and upload instructions.
No account is created before a successful publication result.

`submission::submit` consumes the artifact and uses the narrow `Rpc` trait.
It validates delivery/resources and serialized packet size before funding;
requests one approval for that publication call's funding and lookup table;
creates only the selected proof account; sends fixed-offset writes in a batch;
requires finalized writes and exact proof readback; and sends [resources, ASC8,
ASQ8] in one versioned terminal transaction. Only compute-unit/heap resource
instructions are accepted. It closes the proof after a known finalized outcome,
closes the lookup table after its deactivation cooldown, and returns the base's
remaining lamports to the retained payer. Unknown outcomes or failed checks
retain all authority and funded accounts for reconciliation. Transport adapters
must persist public recovery instructions and signed bytes before sending.

`broadcast_supported()` remains fail-closed while the lane's complete release
and conformance gates are outstanding. There is no production UI/keychain/RPC
adapter. The provided Python adapter rejects non-loopback endpoints and is only
for the local validator example. `PaymentSession::approve` binds an immutable
PreparedSpend, retained payer, gross fee/rent allowance and finite call budget
with one approval. `PaymentSession::prove` preflights public state before a fresh
call; `submit_session` accepts only that session's unconsumed artifacts and uses
`Rpc::fund_authorized` without a new approval. It debits all gross funding,
lookup-table rent and payer fees before signing; refunds do not replenish it.
Errors consume call/funding budgets conservatively. A session is memory-only;
after a crash, reconcile retained public plans and obtain a new approval.

`keeper::provision_step` plans a public AS8D deposit for an operator wallet's
missing or near-full output lane. It authenticates master/lane/page state,
selects an operator-only one-unit note targeting that public lane and requires
`RetainKeeper` to durably retain authority before returning its instruction.
Finalize and re-read after each step, repeating until healthy. User secrets are
never rerandomized to choose a lane. `check_output_lane` checks exact live index,
page header/canonical roots and the retained current root before proving and
again before funding/upload. If the keeper advances the live index, recompile
against that snapshot with unchanged payment fields and user secrets.

At rollover the full old page is RO and the new page RW, as the pinned handler
requires. The fresh local example uses no genesis history pages. A remaining
recovery conflict blocks release: one-unit keeper notes cannot satisfy the
pinned compiler's positive withdrawal AND positive change rule. Retain them;
do not silently increase deposit amounts or change the compiler.

Applications authenticate deployment/state and provision the read-only verifier
buffer before submission. The example supplies genuine immutable loader-v3
metadata around the hash-checked pinned ELFs because Agave 2.3.0's `none` CLI
option does not encode a None upgrade authority.

Retain each generated note's nullifier key and opening before funding it. Keep
all wallet/account keys while funds, rent or live authority remain. No key
cleanup API exists. The local example retains private data with directories
0700/files 0600, separately from public transaction evidence. Storage at rest,
device compromise, side channels and recipient-side disclosure are K8 exclusions.

Provision exactly one private absolute ledger directory per device, without
symlink components. Never share it concurrently, redirect it, truncate/remove
records, or restore an older backup. `DeviceLedger` holds an exclusive lock and
checks path/inode identity; the pinned backend supplies sync-durable reservations.
An append-only filename/length/content-hash inventory detects removed, truncated
or changed records. Use `provision_anchor` once, then `open_anchored` with an
independently retained anchor outside the ledger backup; missing anchors fail
closed. `open` has an internal convenience inventory and cannot detect rollback
of that whole directory. Both paths sync the inventory before returning an
artifact, including reservations from failed calls. Keep the anchor too.

Locks are advisory. Code cannot enforce one directory per physical device,
prevent privileged/path races during the pinned path-based backend call, ensure
storage hardware honors fsync, detect coordinated rollback of ledger AND anchor,
or prevent concurrent clones on different devices. These remain E2 operating
requirements. The kill harness tests process crashes, not power failure.

Use the build host, release profile, a separate CARGO_TARGET_DIR and fv_slot.sh.
The local example and host drivers are under examples/ and
[evidence/wallet-3](../../evidence/aspis-extraction-20261112/wallet-3/).
No devnet/mainnet transport is used by these examples. RPC endpoints are supplied
only through process environment, never persisted in configuration or evidence.
