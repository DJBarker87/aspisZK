# REBUILD-X20 Round 7 evidence

GATE: APPROVED (pending the other lead's cutover merge)

Frozen source: `ac47293cd0f8a503795a45c21b711a23f72e7fc2`; upstream `99a048feb3326915557d050b089cfcedb5534fdb`.

- `source-plan.json`: committed paths, hashes, imports and recursive keys; extracted directly from the frozen Git tree.
- `proof-preflight.json`: both generator checks and changed-chunk reduction-shape scan.
- `replay-receipts.json.gz`: all source contexts, with round-6 evidence retained for unchanged keys and 69 new receipts.
- `audit-receipts.json.gz`: all new inspectors and complete stdout, including full names, types, axiom sets and explicit print commands.
- `landing-axioms.json.gz`: independent committed landing records; failed/forbidden displays rejected separately.
- `delta-axiom-comparisons.json.gz`, `module-gates.json`, `gate-summary.json`: delta comparisons and final dispositions; unchanged round-6 gate evidence reused by recursive key.
- `public-law-disposition.json`: round-17 compile receipt, retained old source/object provenance and separately labelled baseline print versus current print.
- `tooling-dispositions.json`: no importer/no theorem checks and exact elaboration-time host I/O lines for excluded tooling.
- `release-replay-manifest.json`: all included modules, explicit per-context paths, and the four tooling exclusions. Historical pre-binding contexts remain separately identified.
- `lean_path_*.txt`, `environment-paths.json`: exact new host path-file bytes and SHA-256 values.
- `final-state.json`, `reuse-validation.json`: source/object/dependency hashes, path symlink checks, pinned emission checks and footprint.
- `validation.json`, `resource-metrics.json`: every new target/exit/wall/RSS/swap/revision and cap/scope checks.
- `host-evidence.tar.gz`: complete round-7 host evidence, controllers and inspector sources; no object tree.

Round-6 evidence remains under `../round6/`; its supporting-context gaps are retained, not credited. No new theorem or hypothesis is introduced or discharged. Gate approval awaits the other lead's cutover merge; it does not establish source-to-model or release security closure. HOLD and future-version were not written.

Status: target not yet established.
