# Aspis wallet core

Status: target not yet established.

This standalone crate does not alter the pinned workspace, lock file, programs,
statement crate or prover. Its production APIs use OS randomness; fixture RNGs
are private to unit tests. `PreparedSpend` compiles a transfer or withdrawal,
keeps its public request immutable, counts explicit prover calls against a finite
caller-specified budget, and returns only the successful proof and account key.
`terminal_instruction` constructs the ASQ8 request, canonical bumps and ordered
Pool account metas, including history-page rollover and withdrawal custody.

There is no submission/RPC interface. `broadcast_supported()` fails closed.
The pinned deposit and upload interfaces conflict with literal
HW-SPEC; see [the design](../../evidence/aspis-extraction-20261112/wallet-1/WALLET-DESIGN.md).
This is not a production-ready wallet or a completed WALLET-1 gate result.

Before funding any generated note, durably retain its nullifier key and opening
in secure storage. There is no key cleanup API. Storage at rest, device compromise,
local side channels and recipient-side opening disclosure are K8 exclusions.
Generating an output for a recipient uses their shared protocol owner key and
X25519 viewing public key; it never invents a recipient nullifier key.

Provision one private (0700) ledger directory per device, at an absolute path
with no symlink components, before `DeviceLedger::open`. Keep it outside backup
rollback and concurrent device sharing. The API holds an exclusive lock, checks
path/inode identity and relies on the existing sync-durable nonce reservations.
The caller/OS must prevent directory redirection throughout a prover call:
the pinned StdFs backend resolves paths on each operation. Lock/path checks do
not establish anti-rollback or eliminate hostile filesystem races.

HPKE reuses a byte-identical copy of the existing wallet's envelope module. The pinned HPKE X25519
implementation consumes 32 direct OS bytes once; the adapter fails closed if
this dependency contract changes. It uses no PRNG expansion or deterministic
fallback. Envelope context is authenticated; applications must source pool,
domain and append position from verified state. The unchanged ASC8 one-transaction carrier is reused directly; `terminal_with_delivery`
returns [carrier, terminal] with ciphertexts bound to the output commitments and
append positions. No existing two-transaction transaction/relayer path is called.

Run optimized tests on the build host with the lane's `host-test.sh` through
`fv_slot.sh`. No prover or elimination should run in an unoptimized profile.
