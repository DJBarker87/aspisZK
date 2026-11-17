# WALLET-2 local runbook

Status: target not yet established.

Keep W/wallet-1 read-only. The retained run is W/wallet-2/local-15 on the build
host. Do not rerun `local resume` against it: its deposit and transfer inputs
are already spent. Use its public records for auditing; `local finalize` only
reconciles final balances/buffer cleanup and generates no new proof.

For a separate future reproduction, use a new numbered directory under
W/wallet-2, retain all old keys and ledgers, and repeat the example's prepare
phase before starting the validator. Read `host-local.sh`, `host-resume.sh` and
`host-finalize.sh`; they are historical commands with fixed run-directory names,
not safe scripts to blindly rerun against a spent ledger. Preserve the explicit
eight-page genesis qualification and the immutable loader metadata check.

The four program files must match the README pin hashes before launch. The
runner also verifies loaded owners, linked ProgramData, None upgrade authority
and exact ELF tails. Stop on mismatch. Never replace the pinned programs with
new builds to make a test pass. The ancillary noop source/build is separate.

Use the retained standalone lock, Rust1.94.1 and release profile. All build-host
jobs go through fv_slot.sh with explicit FV_CAP_G=4 (8 only where originally
recorded), their own target cache and timeout. Reserve no swap. Pin the scope's
mapped four CPUs and set both Rayon thread variables to2 before validator
launch; do not raise TasksMax to mask a runaway thread default. Expected heavy
work is actual proof generation, not compilation, in local/paired commands.

The endpoint must be supplied through ASPIS_LOCAL_RPC in process environment,
constructed at runtime by the host drivers. The Python adapter rejects any
host other than localhost/loopback and bypasses proxies. No endpoint or secret
belongs in a configuration, receipt or git file. Never clone a remote account or
use devnet/mainnet. Do not export private/, candidate records or device ledgers.

The signer adapter persists signed public bytes before simulation/send and
finalized metadata afterward. Proof writes use a batch of independent offset
transactions. If transport/finality is unknown, keep the selected proof, table,
base and keys; reconcile through saved public recovery plans. `recover_pending.py`
validates on-device secret/public binding, exact seeded address/owner/size and
lookup authority before closing/refunding. Its finish phase waits for the
deactivation cooldown. Do not delete keys even after a zero-balance check.

Offline checks: audit_public.py uses private candidates only ON DEVICE and
exports only counts/results; verify_payloads.py uses the private viewing key and
openings only ON DEVICE and exports roles/results; audit_exports.py scans the
intended exported public records and own receipt/plant logs for private patterns.
Their reports do not substitute for proofs of entropy, privacy or noninterference.

The benchmark's five-pair-per-kind protocol is fixed in G-SIZE-PROTOCOL.md.
Do not rerun it unchanged to seek a passing sample. Any further run needs a
named source/environment change or an identified nondeterminism diagnostic.
