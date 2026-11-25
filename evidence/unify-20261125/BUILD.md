Tool record, nothing proved. Unified privacy source rebuild, ordered roots in ROOTS.tsv.

Selection: artefact/selection/SELECTION.tsv at base 22aa5236f4d. MANIFEST.tsv records the union import closure selected from git objects, with checked SHA-256 values; project source is materialised at its original selected source_path in this commit. The staging script reads all selected sources from the requested git snapshot, checks their selection (or accepted repair) hashes, and creates exactly one module-relative file in an empty src directory. The original source commits are provenance, not a runtime requirement. Initial source recovery alone can opt into --initial-origin-fallback --materialise; a final committed rebuild does not use that option. No previous project object is used. The normalized PIN3 union ProverAspis emission is the code manifest's committed source. No emitted Lean is edited.

Staging, from the repository root:

```
python3 evidence/unify-20261125/tools/stage.py --revision COMMIT --stage EMPTY_DIRECTORY
```

The stager also copies the committed tools and audit sources and writes SOURCE_REVISION. Copy the staged directory contents to BUILD_USER@BUILD_HOST in the fresh lane codex-pv-unify-20261125, relative to OFFLOADS. Record the committed source revision in SOURCE_REVISION. Launch tools/launch.sh detached with nohup; retain all raw output and timing on the host. Collect with tools/collect.py BUILD_USER@BUILD_HOST, which commits each receipt before acknowledging it. All tools used in the pass are committed here. Runner patterns: composition repair_target.sh at 47a33a7680e, code sequential receipt/ack runner at 84d7fb237ab.

W = OFFLOADS/codex-pv-unify-20261125. LIB_ROOT = OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean, used only for lake, Mathlib and package objects. Aeneas source = OFFLOADS/future-version-20261111/x20/aeneas-lib; AENEAS_OBJECTS = OFFLOADS/future-version-20261111/x20/aeneas-objs. Mathlib revision 9d581dfff2e41de989072ea63abf3daf69311520; toolchain leanprover/lean4:v4.36.0-rc2. The ordered LEAN_PATH follows composition with the Aeneas entry replaced:

```
$W/objects
$LIB_ROOT/.lake/packages/Cli/.lake/build/lib/lean
$LIB_ROOT/.lake/packages/batteries/.lake/build/lib/lean
$LIB_ROOT/.lake/packages/Qq/.lake/build/lib/lean
$LIB_ROOT/.lake/packages/aesop/.lake/build/lib/lean
$LIB_ROOT/.lake/packages/proofwidgets/.lake/build/lib/lean
$LIB_ROOT/.lake/packages/importGraph/.lake/build/lib/lean
$LIB_ROOT/.lake/packages/LeanSearchClient/.lake/build/lib/lean
$LIB_ROOT/.lake/packages/plausible/.lake/build/lib/lean
$LIB_ROOT/.lake/packages/mathlib/.lake/build/lib/lean
$AENEAS_OBJECTS
```

First Lean call: UnifyProbe (two imports, Aeneas and Mathlib). All Lean calls use lake env lean on the host through turn.sh, one module at a time, systemd scopes MemoryHigh 5G / MemoryMax 6G / MemorySwapMax 0, -j1 -M5000 -DElab.async=false. The one recorded BinHonestStartFrames exception from the prior code build is scheduled once at 7G/8G, -M7000, swap 0. No failed identical source is retried. CircleFibreRoots and CircleSampler retain the prior recorded recursion/heartbeat options. Each call has a 600-second review timeout. The controller uses a separate 1G/2G, swap-0 scope through turn.sh. Before each module, require 38 GiB free (30 GiB floor plus an 8 GiB reserve). Host preflight: 74,141,664 KiB free; x20 source toolchain and Aeneas.olean present. This read-only metadata check used a 1G/2G, swap-0 scope; wall/RSS not captured.

Closure build calls of unchanged sources do not consume the exploratory budget of 400. No new premise, standard-library row, axiom or draft row is introduced by staging. Failed modules block only their dependants; independent modules continue. Keep all objects, sources and host receipts for continuation. Final audits and closure-check results are pending until build completion.

The committed-snapshot staging preflight resolved the same 3,286 modules with zero missing source files, zero path conflicts and zero selection fallbacks (STAGING-CHECK.tsv); no Lean call was made. LIBRARY.tsv records the actual x20 source/object hashes and the Mathlib manifest hash. The inspected Discriminant hunk gives the generated instance the explicit `declName.instDiscriminant` name. Library inspection used the committed tools/library_snapshot.py in a 1G/2G, swap-0 scope; LEDGER.tsv records its process resource metrics.

After a successful UnifyHeadlineAudit receipt, copy its raw output to a temporary local file (never commit it), then run `tools/after.py AUDIT_OUTPUT`. The collector requires actual successful module/audit receipts, checks each headline file against its compile receipt SHA-256, extracts the full #check output and printed axiom list, and requires a NO_REJECTED_ROW result for each headline. HEADLINES-AFTER.tsv and HEADLINE-DIFF.tsv are consolidated tables. Axiom-list token/order differences and rendering-only differences are recorded separately; neither is silently discarded. `tools/snapshot_result.py --revision COMMIT --mirror REPORT_PATH` writes an explicitly incomplete snapshot, not a final release result.

For a context handoff, stop the foreground collector gracefully with the local stop sentinel, wait for it to exit, commit tool/report changes, clear the sentinel, then run `bash tools/collect_detached.sh BUILD_USER@BUILD_HOST` (using this directory's tools path from the repository root). The launcher refuses a duplicate collector/service and submits the collector to the local launchd domain as local.codex.pv-unify-20261125.collector; its local output/error files stay under temporary paths. The initial local nohup attempt did not survive its command session and acknowledged no target. No Lean compile was repeated for that launcher failure. The host controller remains the original detached source walk; do not launch it again. A fresh continuation must inspect the existing collector/controller before resuming. All accepted objects are retained.

The codec-overlap follow-up reads each selected `.olean` with
`Lean.readModuleData`, using committed `lean/UnifyObjectImports.lean` and
`tools/object_imports.sh`. It emits actual direct-import names and the two
codec theorems' declaration metadata without importing the combined project
environment. `tools/object_imports.py collect RAW_OUTPUT` builds per-headline
actual import chains in CODEC-IMPORTS.tsv and object declaration summaries in
CODEC-DECLARATIONS.tsv. Missing root objects remain explicitly incomplete.
The pinned Lean importer permits duplicate theorems under its `subsumesInfo`
check (equal name, type, level parameters and theorem-group `all` metadata);
this is a candidate explanation to test from the objects, not an assumption
that the codec overlap is absent. Per the lead instruction, joint reachability
is recorded as a fork even when Lean accepts it. No declaration is renamed.
The historical code rebuild reports its fresh objects were removed after its
completion record; those removed objects are not rebuilt for inspection.

Receipt collection now reuses an SSH control socket (temporary path only) and
polls every 0.2 seconds. Each SSH command retains the mandated timeout and
keepalive options; every metadata operation still passes turn.sh and its own
1G/2G, swap-0 scope. The per-target commit-before-ACK rule is unchanged.

The selected emission failed at `closure-00175` with an interpreter memory
exception (Lean -M5000; systemd 5G/6G, swap 0). Historical code receipt
`repair000004` accepted the same source SHA-256 at -M5500 with the same systemd
caps. A ruling was requested for one matched-runner attempt; none is authorized
or run yet. The reserved `emission-runner-match-1` target label additionally
requires `LEAN_MATCH_CODE_RUNNER=approved`, and both controllers never schedule
that label. It fixes only the interpreter threshold; systemd limits stay 5G/6G.
Do not invoke it without the ruling. No generated source is edited.

For independent headline evidence, `tools/make_audit.py --per-root` emits one
committed audit source per declaring root module. These use the same #check,
#print axioms and rejected-row traversal as the union audit. A successful
individual audit is not repeated. With the controller at an unacknowledged
receipt and the automatic collector stopped, compile an audit with target.sh;
collect it using `collect.py BUILD_USER@BUILD_HOST --once --target AUDIT_MODULE`.
That filter does not ACK the pending project receipt, preventing a parallel
Lean invocation. `fetch_audits.py BUILD_USER@BUILD_HOST TEMPORARY_DIRECTORY`
fetches raw outputs outside the repository. `after.py TEMPORARY_DIRECTORY
--partial` records explicit unmeasured rows for unavailable audits; omit
--partial to require every headline's output.

After the original controller's DONE marker, `launch_resume.sh` (detached,
RESUME_LABEL set to a fresh identifier) reconstructs accepted states from this
lane's immutable receipts and resumes only missing targets. It never retries a
failed unchanged source or recompiles a successful unchanged source. It tries
the union audit if all project modules compiled; otherwise it audits every
independently available root. A collector for that controller uses
`collect_detached.sh BUILD_USER@BUILD_HOST DONE-RESUME_LABEL`, so the original
DONE marker cannot prematurely terminate collection. No continuation controller
has been launched yet. All its sources must be staged from their recording
commit before use, and the existing controller must finish first.

The additional lead question can also use the pinned compiler's dependency
mode: `lean --deps --deps-json --stdin` emits its actual parsed imports for a
batch of source filenames without elaboration or object creation. The selected
query checks every manifest source SHA-256. `stage_codec_inputs.py EMPTY_DIR`
reads the code manifest and sources from git object 84d7fb237ab, skips the 271
upstream Aeneas manifest rows, and stages only 37 differing/missing historical
sources under codec-inputs/src-delta. The other 3,077 historical sources refer
to byte-identical current staged sources, checked at query time. These
historical input files are never on LEAN_PATH and no historical object is
rebuilt or reused for compilation. The driver is `deps_query.sh before` or
`selected`, with fresh QUERY_RUN labels and the same 5G/6G, swap-0 scope through
turn.sh. `deps_query.py collect` turns their portable results into consolidated
CODEC-DEPENDENCIES.tsv and per-root CODEC-IMPORTS.tsv. These are dependency
queries, not module compiles, and do not consume the host-compile budget.

The codec follow-up now has complete compiler dependency data for the historical
six roots and all unified roots. CODEC-IMPORTS.tsv records the two code roots
and seven composition roots that jointly reach both selected codec modules.
No intermediate edge on those paths is private/unexported. The .olean reader
also inspected both selected codec modules: all three duplicate public theorem
names have matching type, levels and theorem-group metadata. Its 314 available
project direct-import lists match the CLI results exactly, recorded in
CODEC-OBJECT-CHECK.tsv. Neither codec module drops out; their overlap is retained
as the requested fork and no declaration is renamed. Raw output stays on the
host or in temporary local files. These inspections do not elaborate a blocked
root and do not imply that a blocked headline has an AFTER axiom result.

Use `tools/stop_collector.py` for a graceful collection barrier. It waits for
both Python process and launchd PID disappearance, then unregisters only the
idle service. Leave its stop sentinel until deliberately resuming via
`tools/stop_collector.py --clear`. A fixed short delay and a narrow pgrep pattern
are insufficient: an in-flight SSH request may outlast the delay. This corrects
the earlier stop-check procedure; the source-walk controller itself is unchanged.

Unattempted targets now use the old code runner's `-M5500`, inside the unchanged
MemoryHigh 5G / MemoryMax 6G / MemorySwapMax 0 scope. This corrects a pass-local
runner mismatch rather than changing any selected source. Accepted compiles
are not repeated. The two already-failed identical sources remain blocked
pending an explicit matched-runner ruling: ProverAspis.Funs and shared
R1Line18Geometry. The latter failed at storedLine18_child_slot, line 85 (kernel
memory limit); its old code receipt repair001236 accepted identical bytes at
-M5500. The reserved geometry-runner-match-1 and emission-runner-match-1 labels
require the explicit approval environment flag and exact source hashes; neither
controller schedules them. Both ordinary labels are refused after the recorded
initial failures. No shared or emitted source is edited. No systemd cap changes.

The six specification declaring modules have completed individual headline
audits: eight headlines measured, with zero source-hash, literal header,
axiom-list or axiom-rendering changes. All eight rejected-row checks pass.
No earlier audit is repeated. The two memory-failing modules still block the
six code and seven composition headline audits. RESTRICTIONS.tsv records zero
occurrences of each of the four DecoderQueryAccounting-only names across all
3,286 selected source files, with their manifest hashes checked. Thus no
query-accounting extra-declaration wrapper is added.

For the final source snapshot, run `tools/closure_record.py CHECKER_PATH
--revision COMMIT` locally. Supply the lead's mandated closure-check.py path
at invocation; it is never written as a home path in evidence. This invokes
the exact checker on all nineteen distinct root files in one command and
records its exit, three summary lines, source revision, checker hash and local
resource measurements in the one consolidated CLOSURE.tsv. Do not repeat an
unchanged source closure check. The checker has not run yet in this pass.

Once the original controller's DONE marker exists, stage the committed
`tools/final_status.py` and run it through turn.sh in a 1G/2G, swap-0 metadata
scope, with METADATA_REVISION set to the commit containing that script. It
reads the original controller's SUMMARY and time receipt, counts retained
objects, and emits portable controller/metadata rows for LEDGER.tsv plus the
completion summary. It does not compile or clean up anything. Controller
resources include its child targets and therefore overlap target metrics;
report controller wall separately from the sum of target wall times. The
controller's initial source revision comes from its first immutable receipt;
per-target source and runner revisions remain individually pinned in LEDGER.

The original source walk has completed: 1,084 compiled, 3 failed, 2,199 blocked,
zero pending. Its full union audit is blocked. All currently available headline
audits (the eight specification declarations in six modules) are complete.
No continuation controller or unchanged retry was launched. The three failure
findings are in FORKS.tsv and FAILURES.tsv; the third is the ordinary
TraceReadDecomposeP.semanticPublic constructor missing the three added shared
R0P.Public data fields. Its importer uses its definitions, so an import drop
cannot eliminate the failure. No definition body or shared source is edited.

After recording final metadata and the single final source closure check,
`tools/snapshot_result.py --revision COMMIT --metadata PORTABLE_FINAL_JSON
--final --mirror REPORT_PATH` writes the final available-work report. It
requires zero pending targets and MISSING 0, checks that Lean source has not
changed since the closure audit, and leaves unavailable headline results
explicitly unmeasured. The final report is a failed/blocked rebuild record,
not a completed comparison of the code and composition headlines.

The final source checker ran once on ec3b50780c5f90fc22c318329b11aa514b6a8c3f,
covering all nineteen root files: MISSING 0, AMBIGUOUS 1441, exit 3. The
repository-wide alternatives are retained and reported; they are not put on
this runner's search path. The source/manifest/hash/compiler-edge checks for
the actual single-source overlay have no missing or ambiguous selection.
CLOSURE.tsv contains the exact three summaries and local resource record.
No Lean source changed afterward; no unchanged closure check is repeated.

Final controller wall is 7950 s, peak child/process RSS 6559040 KiB, swap 0.
Final host metadata reports 1090 retained object files and 68912594944 free
bytes. The eight specification headline audits are unchanged; thirteen
code/composition headline audits remain blocked. A lead ruling is needed for
the reserved same-systemd-cap matched-runner attempts and for extending the
ordinary TraceReadDecomposeP semanticPublic constructor. No source repair or
landing selection update is authored. The build and all objects are retained;
there is no automatic continuation controller or cleanup to launch.


U1–U6 supersede the earlier pending-ruling paragraphs. The only first-time
setting for selected project targets is -M5500 inside 5G/6G, swap 0. U1 grants
one matched-runner attempt for each of ProverAspis.Funs and R1Line18Geometry,
using the reserved labels already recorded. Their earlier failed receipts are
retained. The selected x6 BinHonestStartFrames bytes first use this same setting;
only a recorded memory failure permits bin-start-frames-oneoff-1 at 7G/8G,
-M7000 once. target_guard.py refuses all accepted identical bytes and every
other unchanged failure. target.sh checks at least 62 GiB free before every
module, including emission, exceeding U5's batch cadence. No host files are
deleted. rulings.sh compiles the changed U2 fixture first, then each U1 target,
with a receipt/commit/ACK barrier after each. After DONE-rulings, launch the
retained-object resume controller and its collector under a fresh label.
The U2 fixture adds pool := List.replicate 32 0, deploymentDomain :=
List.replicate 32 0, and destination := none; its exact before/after text is in
UNIFY-REPAIRS.tsv. It adds no premise and changes no theorem statement.
