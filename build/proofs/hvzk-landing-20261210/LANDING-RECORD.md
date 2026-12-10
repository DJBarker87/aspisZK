# HVZK landing replay, 10 December 2026

Tool and build record. It states what ran; it proves nothing new.

## Target
- Source revision replayed: `1fe32599635` on `codex/landing-hvzk-20261210` (tree archive, empty object directory).
  Parents: `codex/hvzk-pin-20261209` at `fe4c4b02421` (HVZK step 3 and hvzk3b), plus the e2e merges in MERGE-DECISIONS.md.
  Later commits on the branch add records only (this directory).
- Selection: `build/proofs/selection/SELECTION-HVZK-20261210.tsv`, 10,334 modules (10,264 HVZK pin rows + 70 end-to-end and
  sequence-invariant modules). Staged with `release-20261208/stage_unified.py --env single --effective`.
- Walker `replay_walk_pin3.py`, 6 workers, each compile in its own systemd user scope (MemoryHigh 6G, MemoryMax 8G,
  MemorySwapMax 0, TasksMax 256), `lean -j1 -M7000`, disk floor 55 GiB. Expected time was in the Lean compiles only.
  6 workers rather than the 9 Dec run's 5 (sum of MemoryMax 48 GiB of 62 GiB); no page gates ran beside it.

## Result
- Replay: total 10,334, done 10,334, failed 0, blocked 0 (`replay/SUMMARY.txt`, `replay/RECEIPTS.tsv`).
- Wall: 2:37:45 (started 08:49:14 UTC, finished 11:27:01 UTC). The start slipped from 08:30 by 19 minutes (launch
  waiter ran late). The 11:30 stop was lifted by the owner's word relayed by the lead; the run finished before it.
- Peak RSS of one compile 7,084,196 KiB (`AspisRefusalGuard3CloseG36`); largest cgroup memory.peak 3.73 GB.
  Per-scope swap peak 0; no scope hit memory.high or max (memory_events all 0, oom 0). Host swap, sampled every 30 s
  in `replay/sample.log`, was 2.3 to 3.1 GB throughout and predates the run (not charged to any scope).
  Free disk never below 61 GiB. Object directory 6.5 GB. No "declaration uses sorry" line in any module output.
- Object hashes: `replay/OBJECTS.sha256`.

## Axiom audit (`replay/AUDITS.tsv`, `replay/AXIOM-DIFF.tsv`)
- Audit sources: the pin-next set (32 files) plus eight HVZK audit files (`Hvzk3AuditA..G`, `Hvzk3bAudit`), run against the
  finished objects; plus the `#print axioms` lines the 70 added modules print themselves (70 outputs).
- Against `pin-next-20261209/audits/out`: the 200 theorems audited there are all present with identical axiom sets
  (0 changed, 0 missing). 501 theorems are new (HVZK step 3 and hvzk3b statements, end-to-end and double-spend modules).
- No `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler` in any output.
- Five audit files exit non-zero (CompanionAudit, ManyPaymentsAudit, RedirectAudit, SatAudit, SatStoreAudit): the same five
  as in the pin-next audit; their imports name retired modules, so they print unknown-identifier errors.
- Axioms in the new outputs that are not in the pin-next outputs: 71 names, listed in `replay/AXIOMS-NOT-IN-PINNEXT.txt`.
  All are opaque external functions or types of the AspisX1 / AspisX2 translations (solana_*, account_write.*,
  core.cell.*, set_return_data_v1, ...) used by the end-to-end and double-spend theorems, plus `Slice.Insts.CoreCmpPartialEqArray.eq`
  and `core.str.*` externals. They are the translation's declared externals, not new proof axioms; each new theorem
  that uses them is relative to them, as the end-to-end results already state.

## Focused compile before the replay (not part of the replay)
`prep-compile-receipts.tsv`, `prep-compile-fixes.tsv`, decisions in MERGE-DECISIONS.md. The ds-inv double-spend line
(six modules) did not compile on the pin line as merged and needed mechanical repair; those edits are source changes
made by this job and still need statement-level review (premise `rowE` removed from helper lemmas; headlines unchanged).

## Left out of the selection
`PoolMultiMasterFrame9` (imports a contract row retired by the 9 Dec pin), `E2EPoolCostT2` (unimported scratch file,
does not compile). Not replayed, not claimed.

## Same-named modules (lead's instruction)
See LEAD-NOTE-SAME-NAMED-MODULES.md: the f13 (repaired) copies are the canonical ones; no module needed an old copy under
another name; nothing is "not yet rechecked".

## Not established here
Not run: page gates, Rust tests, reproducible-build suites (no Rust changed by this landing). This is a replay of
compilation and an axiom audit; the end-to-end and double-spend theorems keep the assumptions their own records list.
