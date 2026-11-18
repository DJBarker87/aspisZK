# F2-R3A: pinned Pool emission versus ELF

Status: target not yet established

18 November 2026; lead zk-73; branch `aspis/f2-r3a-20261118`.
This is a concrete tool measurement, not a proof. Host writes are confined to
`W/f2-r3a`, where `W=~/project-offloads/future-version-20261111`.

## Inputs and reused harness

Pin: `25693841f3e5e57814811a6a05ccb14d4147b957`.
The raw emission is `W/pool-r3a/x7/runs/4d5140e0925/pool/aeneas/raw/AspisX2`.
Its attribution to the pin is cited from
[the lead's R3A emission audit](../../x21-env/LEAD-AUDIT-R3A.md), not re-established here.

| Input | SHA-256 |
|---|---|
| Raw Funs.lean | 610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc |
| Raw Types.lean | 1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8 |
| Pool ELF | 9bfa408ab9f819cd75ce765921fda4adc25015d7850588665235207c8728c873 |

The ELF is `W/out/LEAD-pin-25693841f3e-pool-1/artifacts/aspis_pool.so`.
Both raw modules were compiled as unedited byte copies using
[round 2i's compile/link scripts](../r2i/bin/), Lean 4.36.0-rc2,
`W/x3/aeneas-src/backends/lean` library objects and `W/f2/obj-closure` C objects.
This imports only the Pool emission; it is not a joint-program compilation.
The complete runtime package `W/f2/r2i/pkg` is reused byte-for-byte, confirmed
by an empty `results/package-diff.txt`. All 74 external signatures match;
the existing signature checks fire on planted signature/name changes first.
No new external realisation or emitted definition was written.

[Round 2i](../r2i/README.md) defines the runtime/oracle scope and limitations.
The retained optimized `W/f2/r2i/bin-tools/f2_pool_replay` and
`f2_boundary_unit` supply the LiteSVM reference outputs. The verifier remains
an oracle on the emitted Pool side: its outcome and return bytes come from
the same new-ELF transaction. Token, system and account-write realisations
remain the predecessor's test realisations. Full comparisons use the unchanged
[F2 comparator](../bin/f2_compare.py): exact result/error, every instruction
account's complete data, lamports, owner and executable flag, final return data,
and Pool CPI program/data/account order. Boundary units use F2's line comparator.

The 315 Pool specs and 12 boundary specs are reused by reference from
`W/f2/r2i/full/specs/{gen,fix,extra,worst,seq,unit}`; hashes are in
`results/specs-reused.sha256`. No fresh source tree, Rust tool build, old-ELF
execution, or re-generation of unchanged historical sequences was needed.
Each of the existing specs was replayed independently against the new ELF,
as F2R did. The 258 sequence specs retain the recorded pre-state of each step;
this is not a newly chained sequence generated from successive new-ELF states.
All sequence specs have null `compute_budget_limit`; the replay requests
1,400,000 CU, with no raised compute-budget branch selected.

## New input bytes

`bin/extend.py` creates 27 additional specs, retained in `results/extension/specs`:

- Nine checkpoints with exactly 0 through 8 occupied lanes. Starting from
  F2R's `seq-257-forest-checkpoint` spec, preserve each lane's first 80 bytes
  (identity, master binding and PDA bump), key, owner and account privileges.
  Replace only its tree image with the recorded empty lane-0 or occupied
  lane-2 tree image. The first n lanes are occupied. These are constructed
  account snapshots, not newly obtained transaction histories.
- Eighteen withdrawals: the six worst-case genesis/rollover and marker-state
  specs, each with the canonical, xor-1 wrong, and zero authority hint.
  The authority hint is byte -2, the third byte of the four-byte wire suffix.
  All other instruction/account bytes stay fixed. Slot is increased by one
  for every variant, so the canonical controls also have new input bytes.

These extensions are new inputs, not unchanged reruns. No keypair is created
or removed. There is no RPC/devnet access or deployment.

## Results

All **354/354** comparisons agree. Every unplanted emission/ELF disagreement:
**none**.

| Set | Compared | Agree |
|---|---:|---:|
| Existing CPI boundary units | 12 | 12 |
| Existing S1 recorded initialize | 1 | 1 |
| Existing S2 other fixtures | 314 | 314 |
| Of S2: 258 real-limit sequence snapshots (included above) | 258 | 258 |
| New checkpoints, 0–8 occupied lanes | 9 | 9 |
| New canonical-hint withdrawals | 6 | 6 |
| New xor-1 wrong-hint withdrawals | 6 | 6 |
| New zero-hint withdrawals | 6 | 6 |
| Total (without double-counting sequence) | **354** | **354** |

All nine new checkpoints and six new canonical-hint withdrawals succeed.
All twelve wrong/zero-hint cases reject identically, with no Pool CPI.
The 258 sequence snapshots succeed; maximum ELF transaction compute is
1,351,164 CU, below the requested 1,400,000 limit. The largest new withdrawal
uses 1,266,974 CU. These are fixture measurements, not a compute proof.
The result, full account post-state, return data and ordered calls agree on
all 342 Pool instruction comparisons; the twelve boundary comparisons use
the predecessor's unit-output contract.

## Caller-hint expectation differs from the pinned program

The requested statement that a wrong caller hint "must now be ignored" is
not the behavior of this pin. `programs/aspis-pool/src/vault.rs:563` derives
`pool_v1_vault_authority_address` canonically, then explicitly rejects
`Some(hints)` when `hints.vault_authority != authority_bump`.
The added source test is named `canonical_signing_bump_rejects_caller_alternative`.
The wire hint does not choose the signing bump, but is still validated.

All six xor-1 and all six zero-hint ELF runs return
`InvalidVaultAuthority`, `Custom(1095966742)` (`0x41532016`), while their
canonical controls succeed. Thus the requested wrong-hint acceptance is
not established. This is an expectation-versus-pin discrepancy; the fidelity
comparison records whether the emission reproduces that rejection.
No source change was attempted. A requirement to accept wrong hints needs
lead resolution and a source/pin change, followed by new-byte measurements.

## Controls, receipts and retained evidence

F2R's oracle-byte and oracle-error plants are applied to the new executable
before positive comparisons; both cause the unchanged comparator to report
DIFFERENT, with raw inputs/outputs retained in `results/plants/`.
The signature controls likewise fire before the real package passes.
The predecessor's independently compiled stale-return plant is cited from
[round 2i](../r2i/README.md), not rerun on its old emission.

| Attempt | Exit | Wall | Peak RSS (KiB) |
|---|---:|---|---:|
| F2R3A-collect-1 | 0 | 0:00.67 | 35728 |
| F2R3A-compile-1 | 0 | 1:02.35 | 2733716 |
| F2R3A-extension-1 | 0 | 1:13.37 | 93300 |
| F2R3A-full-1 | 0 | 6:13.53 | 109360 |
| F2R3A-interfaces-1 | 0 | 0:00.11 | 11968 |
| F2R3A-link-1 | 0 | 0:34.51 | 1151696 |
| F2R3A-plants-1 | 0 | 0:05.63 | 92924 |
| F2R3A-replay-1 | 0 | 0:06.74 | 27120 |
| F2R3A-units-1 | 0 | 0:03.53 | 83004 |

All nine attempts exit 0. Lean cap: 8 GiB; C compile/link cap: 4 GiB;
executions, interfaces and collection: 2 GiB. No OOM, swap or memory event
was recorded.

Every capped job's command, exit, wall time, RSS, cgroup peak, memory events,
limits and swaps are in `results/receipts/<attempt>/`; `results/attempts.tsv`
is the compact table. Budget: fewer than 40 attempts. No cap was raised.
One initial read-only signature inspection used the wrong historical host
path and reported missing files; the recorded check uses the committed
round-2i interface bytes copied into the lane directory. This was a setup
path error, not a Pool/emission disagreement.

All full-set comparison lines and input hashes are committed. New specs,
selected new fixture/Rust/Lean triples, plants, build receipts and replay
summaries are committed. Every full and extended fixture and output remains
under `W/f2-r3a`, identified by `results/host-outputs.sha256`.
The collection job's own completed receipt is copied after collection.

## Cited rather than rerun; limits and next step

Historical `327/327` old-ELF agreement is cited from [F2R round 2i](../r2i/README.md).
Its Funs hash `af38ecb8…` is also the d634ff96a62 emission hash recorded in
[the lead's d634 merge record](../../lead-merge-d634ff96a62/README.md);
the old Pool ELF is `ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e`.
The twelve adverse stand-in comparisons, five form-6 self-tests, synthetic
wrong-return-program control and stale-return executable controls remain
historical evidence cited from F2R. They are outside this lane's requested
head80-plus-extension count and were not rerun.

No proof, all-input equivalence, refinement contract, runtime trust-row
closure, emitted verifier execution, cost proof, source emission gate replay,
trust-map edit, deployment or lead-branch merge is claimed. The existing
RuntimePoolOutcome3 / RuntimePoolNestedOutcome15 compiler/translation trust
class can cite this measurement at the changed bytes; these finite runs do
not discharge it. The hint behavior discrepancy blocks claiming the supplied
wrong-hint acceptance requirement. The lead lands this record and resolves
that expectation against the pinned source.

Raw driver output and receipts preserve empty return-data fields, trailing
spaces and blank lines verbatim. `git diff --check` flags those raw records;
they are deliberately not reformatted. The README and authored scripts pass
the whitespace check.
