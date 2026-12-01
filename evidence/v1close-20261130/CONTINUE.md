# v1close handoff after round 6

A–D are compiled and committed. There is NO unfinished proof target. Read the
first line/current section of V1CLOSE-RESULT.md and LEDGER.tsv before doing work.
All 142 authored Lean files have current successful source-hash receipts. The
39 carried modules are pinned byte-for-byte and have predecessor receipts.
Final Lean-source revision: ca6a6c9edfd14de66156e8c6760e0ba9676ca396.
Final audit: j287, exit 0, 9.89 s, 4,875,948 KiB RSS, swap zero.
Do not repeat a focused target or the final axioms audit unchanged.

## Sole next step: E, clean source replay

A real lead ruling is pending. The job has used 286 of its 300 Lean invocations;
the frozen import-closed manifest has 4609 project modules. A fresh full replay
needs 4609 additional invocations. The async question asks whether the 300 cap
covers focused attempts only and the final replay is separate, or remains a
hard total. No reply was received this round. Do not infer authorization from
silence, and do not call a cached import check an empty-object replay.

Once explicitly authorized, the exact source tree is already staged under:

    project-offloads/codex-pv-v1close/75130f0de9a/tree/

SOURCE-PREFLIGHT.json proves all 4609 manifest source hashes match there.
No replay object directory was created. No Lean was invoked by preflight.
The source tree contains the committed manifest and clean_replay.py driver.

On BUILD_USER@BUILD_HOST, from any directory, the controller command is:

    python3 "$HOME/project-offloads/codex-pv-v1close/75130f0de9a/tree/evidence/v1close-20261130/tools/clean_replay.py" 75130f0de9a v1-final-r1 --compile-budget 4609

Launch this controller in the background with a lane-relative log path and
monitor its receipts; the driver itself launches each Lean command through
turn.sh into its own systemd scope (5G high/6G max/Swap0). At most one replay
compile runs at once. The clean-v1-final-r1 directory must not already exist;
the script refuses to reuse a previous directory. It creates an empty objects
directory and only admits pinned external package/Aeneas caches that do NOT
contain any manifest project module. It uses no lane/audit/unified project
objects. The source manifest is closed under project imports, sorted in
REPLAY-ORDER.tsv; every source hash is checked before any compile.

Resource preflight is essential: the final observed host reserved 93.4 GB of
MemoryMax against 66.7 GB physical RAM. Shared turn.sh permits overcommit, so
it is not sufficient on its own. The replay driver additionally waits until
aggregate reservation including its 6 GiB cap leaves 12 GiB for OS/control,
and free disk is at least 64 GiB. host_probe.py now rejects unsafe reservation
before a focused compile as well. No other lane's processes were acted on.
All this lane's Lean jobs have ended. Read current lead notes before E.

Stop on a failed module. Isolate its pure core/reduction shape before editing
or retrying; never raise the cap or recompile unchanged pathological terms.
Every module produces target, exit, time, RSS, swap, revision and hash in the
clean replay ledger. Collect that ledger plus final axioms output into evidence
and update/mirror the report. Only then is CHAIN: DONE valid.

## Landing roots and scope

- V1Round6Axioms imports the old audit and all new final chains.
- V1PrivacyHeadlines contains the three requested original-record privacy
  theorems, all standard axioms only. Each record has its own original premise
  bundle; protocol, wallet law and publication function are shared. Equal view
  includes wallet-local availability/store/history, not just on-chain bytes.
- V1OriginalBinding proves exact reconstruction of the original call record;
  V1DataPrivacy preserves original attempt data on the real side.
- V1PinnedPrivacy fixes all Payment/Native data and full publication, retaining
  only the three inherited explicit platform/library propositions.
- V1DataFullPublication proves original native full-publication decoding;
  V1FullPublicSupport covers every simulator publisher output as well.
- V1HeadlineControls rejects both exact old leak controls at the new boundary.
- HYPOTHESES.md and FIXED-PROTOCOL.md expand assumptions/discharges and bindings.

The official closure checker at ca6a6c9edfd reports missing=0 and four OLD
archival collisions. The selected compiler manifest has 4609 modules, missing=0,
ambiguity=0 and stale hashes=0. Keep the established selected bindings for
BinMerkle32Path/BinMerkleNodeCodec/EmptyRoots/Occupancy, marked LEAD TO CONFIRM.
No selected sources may be edited. No wallet/key changes are involved.
Next focused label is j288 only if a real source change needs it; 14 compiles
remain under the current literal cap. No unchanged full regression was run.
