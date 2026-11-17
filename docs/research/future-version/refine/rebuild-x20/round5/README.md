# Round 5 evidence

Frozen committed source: `76a8dc55cac1cf2ff32f9ce2b85995c0428d4ed7`.
Replay complete; environment gate NOT APPROVED. Scratch candidate stopped for review.
No formal source changes were made in this round.

- `source-plan.json` / `delta/source-plan.json`: Git source inventory, classes, hashes, imports and transitive keys. The final delta has no changed existing keys.
- `focused-results.json`: R0P four, shim, 19 importers, pre-binding finding modules and the five round-4 missing-receipt modules.
- `replay-receipts.json.gz` / `delta-receipts.json.gz`: complete source-context results, including argv, source hash/revision, LEAN_PATH, exit, wall/RSS/swap and cgroup/admission receipt files for every launch.
- `scratch-receipts.json.gz`, `axiom-receipts.json.gz`, `flat-type-receipts.json.gz`, `axiom-inspector-failures.json.gz`: all other compilation evidence.
- `compiler-errors.md`: every non-zero compiler exit and exact diagnostic. `operational-nonzero.json` records non-compiler discovery/tooling failures separately.
- `landing-axioms-final.json.gz`: landing-record corpus with file/pointer/source provenance. Original display syntax is preserved; no standard axiom is renamed. Rejected malformed/failed displays are separately retained.
- `external-map-verified.json`: bijections and identical source declarations/Source lines, equal printed types modulo namespace, and X19 shared-name rows. `observed-externals-trust-rows.json` lists every observed external and trust row.
- `axiom-comparisons.json.gz`: all exact set comparisons, landing-record pointers and module verdicts. `axiom-findings.json` contains the 12 failed observations; `module-gates.json` also exposes missing baselines and blocked modules.
- `validation.json`: 1,885 attempts, exact metrics, source/resource/path/overlap checks. `host-final-state.json`: 1,095,796 KiB total lane footprint, no remaining round-5 controller.
- `host-evidence.tar.gz`: collected scripts, original logs/checkpoints/plans, exact LEAN_PATH files, batch JSONs and inspector source; contains no object tree. Its embedded `collected-manifest.json` hashes every member. Retained earlier collector versions are historical attempts, not instructions to rerun a regression.

For metadata comparison reproduction, decompress the receipt files to the filenames expected at `/tmp/rebuild-x20-round5` (`results.json`, `delta-results.json`, `scratch-results.json`, `axioms-results.json`, `flat-types-results.json`), then run `compare-axioms.py` and `validate.py` from the repository root. They perform no Lean builds. `prepare.py`/`replay.py` document the executed frozen build process; do not relaunch a completed replay unchanged.

The [candidate](../rename-candidates/REPRODUCE.md) was the last Lean action and remains outside the formal source tree. `reproduce.py` verifies its exact one-reference substitution from the frozen Git blob. Candidate acceptance does not repair the committed-source replay or waive its blocked dependencies and axiom findings.

No new hypothesis or theorem. Existing emitted externals/contracts and recorded target assumptions remain. Status: target not yet established.

The staged whitespace check excludes only `sliceArrayEq.diff`: its blank context line contains the required unified-diff space marker. All other staged files pass. The initial exact diagnostic is recorded in the operational journal.
