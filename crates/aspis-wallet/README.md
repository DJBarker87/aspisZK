# Aspis wallet submission core

Status: target not yet established.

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
for the local validator example. Re-proof currently invokes a new funding
approval; delegation across multiple calls of one payment remains a UX item.

Pinned limitation: an empty output lane's ASQ8 history page must already be
allocated and Pool-owned. AS8I creates no pages, and AS8D can allocate only its
own deposit lane. The local example declares eight genesis-preallocated pages;
this is not a demonstrated production page-allocation path. Applications must
authenticate deployment/state and provision history pages and the read-only
verifier buffer before submitting. The example also supplies genuine immutable
loader-v3 genesis metadata around the hash-checked pinned ELF bytes because
Agave 2.3.0's `none` CLI option does not encode a None upgrade authority.

Retain each generated note's nullifier key and opening before funding it. Keep
all wallet/account keys while funds, rent or live authority remain. No key
cleanup API exists. The local example retains private data with directories
0700/files 0600, separately from public transaction evidence. Storage at rest,
device compromise, side channels and recipient-side disclosure are K8 exclusions.

Provision exactly one private absolute ledger directory per device, without
symlink components. Never share it concurrently, redirect it, truncate/remove
records, or restore an older backup. `DeviceLedger` holds an exclusive lock and
checks path/inode identity; the pinned backend supplies sync-durable reservations.
Path stability during each call and anti-rollback remain OS/operator obligations.

Use the build host, release profile, a separate CARGO_TARGET_DIR and fv_slot.sh.
The local example and host drivers are under examples/ and
[evidence/wallet-2](../../evidence/aspis-extraction-20261112/wallet-2/).
No devnet/mainnet transport is used by these examples. RPC endpoints are supplied
only through process environment, never persisted in configuration or evidence.
