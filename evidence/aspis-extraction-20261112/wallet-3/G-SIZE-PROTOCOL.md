# Authorized G-SIZE rerun

Status: target not yet established.

WALLET-2's complete table and its three individual failures remain unchanged in
`../wallet-2/SIZE.md`. This run is authorized solely by the lead's identified
MemoryHigh pressure and timing variability. The threshold is unchanged: all ten
individual wallet/direct ratios must be at most 1.10. No replacement pairs.

Use the identical WALLET-2 semantic requests, historical witnesses and compiled
public statements, five alternating pairs per kind (direct/wallet first).
`paired.rs` compares every request and compiled-public hash to WALLET-2's public
`size-result.json` before a call. A lane-owned copy of the completed old local
validator/device snapshot supplies inputs; the predecessor is read-only and is
never concurrently resumed. Its complete reservation history is copied, and a
new independent anchor is explicitly enrolled. No timed proof is broadcast or
represented as an unspent note.

Wallet time includes the real wrapper, eight seed/address generation, retained
base/candidate records and ledger checks. Direct time surrounds the unchanged
OS publication entry. Both use the same copied device ledger; each call uses
fresh OS randomness. Compilation, input acquisition and admission are untimed.

Run the release binary through `fv_slot-wallet3.sh`, `FV_CAP_G=8`, MemoryHigh =
MemoryMax = 8 GiB, MemorySwapMax = 0. The lane-local slot script preserves the
shared slot locks, admission rules and CPU mapping; only the authorized high
watermark and receipt destination change. Before each pair `admit_pair` holds
the other three slot locks, snapshots `uptime`, load, system/user scope admission
and memory reservations, and requires load < 4 with no other heavy scope. The
locks stay held across the pair. Refused snapshots are retained; they are not
measured pairs. A separately launched scope outside fv_slot cannot be prevented
by those locks; the scope snapshot records the admission condition actually
observed. The same four-core affinity and two Rayon threads apply to both paths.

If any pair fails, run the ignored release diagnostic
`upload::overhead_measurement::wallet_only_overhead_without_prover`. It times
actual CallKeys generation, secure Rust file/fsync base retention, and one/eight
pinned ledger reservations plus wallet inventory sync, with no prover or RPC.
Report this diagnostic separately. Its Rust retention adapter differs from the
E2E Python bridge; its result cannot substitute for the +10% pair rule.

WALLET3-size-16 ran zero calls: validator startup rejected the copied fast
snapshot's absolute accounts path. The source and account files were preserved
under `size-14/preserved-*`; WALLET3-size-27 starts from the portable snapshot
archive with a lane-owned accounts directory. It does not reset genesis or
restore an older nonce ledger. The benchmark still asserts the exact original
WALLET-2 request/compiled-public hashes before either kind's calls. This is a
startup correction, not a replacement of measured pairs. All rejected host
admission snapshots are retained in conditions-*.jsonl.

WALLET3-size-27 was stopped while still before pair 1 (zero calls/pairs; every
admission snapshot refused). Existing lane jobs repeatedly handed off their
slots, so the waiter could miss each short fully idle window. The reservation
correction retains each free shared slot lock while already admitted jobs
finish, then requires all three other locks and the unchanged host condition.
It never signals or changes another lane's job. Only our exact paired child,
identified inside our receipt's cgroup, received SIGTERM; the validator shut
through its own trap. The stop record is premeasurement-stop-27.json.
WALLET3-build-reserved-31 compiles this driver; WALLET3-size-32 is the first
measured run. No measured pair was excluded, replaced or repeated.

WALLET3-size-32 also generated zero calls/pairs: twenty-second try-lock polling
could still miss the short release between continuously queued jobs. It was
stopped before measurement, with the same zero-call and own-cgroup checks.
WALLET3-build-queued-33 replaces polling for an occupied slot with a blocking
advisory-lock waiter; the kernel queues it at release while preserving already
reserved idle slots. It still reads fresh uptime/scope/load after all locks are
held, before each pair. WALLET3-size-34 is the first measured run. Neither stop
removed or repeated a measured pair, and the ten-pair threshold is unchanged.
