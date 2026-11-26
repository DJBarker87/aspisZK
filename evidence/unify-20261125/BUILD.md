Project modules are rebuilt from committed sources; library objects (toolchain, Mathlib, Aeneas) are taken from the build host by reference and are not rebuilt by this recipe. A separate base recipe (artefact/build/base/) rebuilds the library objects from public pins; with it, 9,371 of 9,371 library objects are byte-identical to the ones used here.

Tool record, nothing proved. Unified privacy rebuild from committed sources.

The complete reconstruction recipe is in CERTIFICATE LAYER below (stage_all.py
and full_controller.py). The earlier recipe records the completed first walk.

The base is 22aa5236f4d on codex/pv-unify-20261125. The initial agreed selection
is artefact/selection/SELECTION.tsv; accepted privacy-only replacements are in
UNIFY-REPAIRS.tsv and landing actions are in SELECTION-UPDATES.tsv. MANIFEST.tsv
is the actual unified closure, one source per module, with source path, commit,
SHA-256 and imports. Every project source is present in this recording branch.
Original commits are provenance; the final recipe reads source only from the
requested git snapshot. No project object from an earlier environment is used.
The emission is the code recipe's PIN3 normalised union, unchanged.

From-origin staging (local Python, no local Lean):

```
python3 evidence/unify-20261125/tools/stage.py --revision COMMIT --stage EMPTY_DIRECTORY
```

This checks every selected or accepted-repair SHA-256 and stages the complete
union closure, committed tools, audit sources, and SOURCE_REVISION. It must
report no missing source, path conflict or selection fallback. Copy its contents
to BUILD_USER@BUILD_HOST in an empty lane relative to OFFLOADS; the retained lane
of this pass is codex-pv-unify-20261125. Do not copy-seed objects. All upstream
library/package objects below are used by reference.

W = OFFLOADS/codex-pv-unify-20261125.
LIB_ROOT = OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean (lake and
Mathlib packages only). Aeneas source = OFFLOADS/future-version-20261111/x20/aeneas-lib;
AENEAS_OBJECTS = OFFLOADS/future-version-20261111/x20/aeneas-objs.
Toolchain = leanprover/lean4:v4.36.0-rc2.
Mathlib = 9d581dfff2e41de989072ea63abf3daf69311520, packages unchanged.
LIBRARY.tsv records actual library hashes. The x20 Discriminant hunk explicitly
names the generated declName.instDiscriminant instance; no upstream library is
built in this pass.

Ordered LEAN_PATH (composition order, x20 Aeneas objects substituted):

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

Run tools/launch.sh detached with nohup and poll its DONE marker. It admits the
controller through turn.sh in a 1G/2G, swap-0 scope. tools/target.sh admits each
Lean call separately through turn.sh in a MemoryHigh=5G MemoryMax=6G
MemorySwapMax=0 scope, one module at a time. Each call uses lake env lean,
-j1 -M5500 -DElab.async=false, --root=$W/src, a module-relative source path and
an output in $W/objects. AspisFormal.CircleFibreRoots additionally uses
-DmaxRecDepth=20000; R0P.CircleSampler uses -DmaxHeartbeats=1000000. Every call
has a 600-second review timeout. The first call is the two-line UnifyProbe
(import Aeneas, import Mathlib), retained at its original -M5000. Its failed
receipt is never retried; independent modules continue. An error blocks only
its dependants. All raw logs, times, source and objects stay on the host.

Before every module, including emission, target.sh requires at least 62 GiB
free, exceeding U5's check-before-each-200-module-batch requirement. Below this
line, pause and report; delete nothing. All admission uses turn.sh's aggregate
reservation policy; no scope bypass or cap increase is used.

The initial pass used -M5000 for two targets whose historical recipe used
-M5500: ProverAspis.Funs and R1Line18Geometry. U1 explicitly authorized exactly
one replacement attempt each at -M5500 under unchanged 5G/6G caps; both passed.
The failed/replacement receipts are side by side in UNIFY-RESULT.md and remain
in LEDGER.tsv. A from-origin build first uses -M5500 and does not reproduce the
superseded -M5000 mistakes. BinHonestStartFrames selected x6 source first uses
5G/6G -M5500. Only if that first call records a memory failure, U1 authorizes
bin-start-frames-oneoff-1 at 7G/8G -M7000, swap 0, once. target_guard.py enforces
no third attempt and no repetition of accepted identical bytes.

U2 authorizes the named class 'fixture extension forced by a shared structure'.
TraceReadDecomposeP.semanticPublic adds pool := List.replicate 32 0,
deploymentDomain := List.replicate 32 0, destination := none. Before/after text
and individual fields are in UNIFY-REPAIRS.tsv. Exact theorem statements are
compared in REPAIR-INVARIANTS.tsv. No shared/emission source or theorem statement
is changed. Every added premise is named in the repair table (none so far).

Each target writes an immutable portable receipt. Collect locally with:

```
python3 evidence/unify-20261125/tools/collect.py BUILD_USER@BUILD_HOST
```

The collector commits LEDGER.tsv before ACK; only then can the controller run
the next Lean call. collect_detached.sh persists it under local launchd. Before
editing/committing other evidence, stop it with tools/stop_collector.py; that
waits for the process and launchd PID to disappear, without signal interruption.
Clear the stop sentinel deliberately with --clear before resuming collection.
Never start duplicate controllers/collectors. The original walk is complete;
U1 rulings.sh compiled the smallest changed fixture first, then the two reserved
matched-runner targets. The retained-object continuation is u1-resume, launched
with RESUME_LABEL=u1-resume tools/launch_resume.sh, collected with
--done-marker DONE-u1-resume. It reuses only accepted objects from this lane,
never retries identical failed bytes, and compiles only previously missing
sources. Do not relaunch it while active. Later repair continuations require
fresh labels and committed source/tools staged from git objects.

HEADLINES-BEFORE.tsv contains every original full source header and historical
axiom list. tools/after.py parses real successful audit output into
HEADLINES-AFTER.tsv and HEADLINE-DIFF.tsv, preserving every difference including
rendering-only changes. It requires the matching source receipt SHA-256 and
NO_REJECTED_ROW traversal output for each measured headline. Per-root audits
already accepted are reused; a final union audit, if possible, is a changed
combined environment and is measured once. fetch_audits.py fetches raw outputs
only to temporary local files. No raw log is committed.

Codec overlap was settled with compiler --deps --deps-json data and actual
.olean import/declaration metadata; see CODEC-DEPENDENCIES.tsv, CODEC-IMPORTS.tsv,
CODEC-OBJECT-CHECK.tsv and CODEC-DECLARATIONS.tsv. Both selected codec modules
remain; the pinned matching-theorem importer guard accepts their metadata.
U4 keeps the three duplicate public names as explicit forks; none is renamed.
DecoderQueryAccounting and AeneasFromResidualCompat drop from the selected
closure. None of the four extra query-accounting names is used, so no new
wrapper is introduced. RESTRICTIONS.tsv records the hash-checked scan.

After all permitted repairs and independent work finish, run once on the final
source snapshot (all nineteen distinct root files are supplied by the tool):

```
python3 evidence/unify-20261125/tools/closure_record.py INFRA/closure-check.py --revision COMMIT
```

CLOSURE.tsv preserves the exact three checker summaries, exit, wall, RSS, swap
and checker hash. The earlier check on ec3b50780c5 is superseded by the U2 source
extension; repeat only after final source changes, never on unchanged sources.
The repository-wide checker reports alternative copies; the staged runner uses
one hash-checked source per module. MISSING must be zero. Tools
continuation_tables.py, repair_invariants.py and ruled_result.py consolidate U3
candidate outcomes, all U6 landing actions, headline differences and the final
portable report. resume_metadata.py records continuation controller wall/RSS,
without adding overlapping controller wall to the sum of target times.

Ordered headline roots (ROOTS.tsv is the machine-readable binding):

| Environment | Module | Headline |
|---|---|---|
| code | ValidJoin49ay | I3.validCov_join49_literal |
| code | ComposeDegree42 | I3.composeFinalV_degree42 |
| code | Never38m | I3.checks_never_fire38 |
| code | Reach38k | I3.entry_sumcheck_corollary38 |
| code | CompilerRowBindEntry32b | I3.bind_entry32 |
| code | ModelJoin39a | I3.hpre_join39 |
| compose | ComposeFinalWr | PTOP.ComposeReplayX.compose_finalW |
| compose | ComposeReplayXvr | PTOP.ComposeReplayX.compose_finalX |
| compose | ComposeStop46P | PTOP.ComposeStop46P.total_numeric46 |
| compose | ComposeInterface21P | PVSim.Causal.class_count21 |
| compose | ComposeWidths35P | PTOP.ComposeWidths35P.different_kinds35 |
| compose | ComposeReplayXuo | PTOP.ComposeReplayX.replayLogX_member |
| compose | FieldInstanceW | FieldInstanceW.instW |
| spec | PivotInstanceTop | PTOP.SpecAttemptPivot.top_code_pivot |
| spec | SearchRankIsLinearRank | PTOP.SearchRank.searchColumns_rank_eq |
| spec | GuardChartPivot | PTOP.GuardChartPivot.chart_rank |
| spec | GuardChartPivot | PTOP.GuardChartPivot.support_transpose |
| spec | GuardChartSubblock | PTOP.GuardChartPivot.subblock_surjective |
| spec | GuardChartSubblock | PTOP.GuardChartPivot.G4aAt_full_carrier_surjective |
| spec | EarlyTraceGuard | PTOP.GuardChartPivot.early_guard_of_full_guard |
| spec | LaneAcceptEquality | PTOP.GuardChartPivot.lane_accept_iff_rank_eq |


After DONE-u1-resume and every receipt ACK, the all-project-sources-compiled
path can be finalized with the committed guarded helper:

```
python3 evidence/unify-20261125/tools/finish.py BUILD_USER@BUILD_HOST INFRA/closure-check.py REPORT_PATH --label u1-resume
```

It refuses an unfinished walk or uncommitted source, stages only committed
metadata tools, refreshes --deps records only for changed/missing source hashes,
records continuation resources, fetches real audits, records every unavailable
audit as a fork, compares source statements, commits evidence, runs the final
source checker once after source changes, then commits and mirrors the final
report. It never compiles a project module or deletes a host file. If a project
source fails, inspect/repair or record it first, then use the individual tools
for all independently available later steps. The helper is not a replacement
for resolving an authorized repair.

Historical metadata limitation: the initial read-only host path/disk preflight
used a 1G/2G swap-0 scope and reported 74,141,664 KiB free, but did not capture
wall time or peak RSS. Library inspection and every Lean target have captured
resource receipts. Target commands in LEDGER.tsv are normalized; target.sh
records the complete systemd, timing and timeout wrapper.


Actual Bin one-off: u1-resume-01700 failed at reject_row_zero, kernel memory
limit under 5G/6G -M5500 (8.63 s, RSS 5633740 KiB, swap 0). At a finished-target
receipt barrier, with automatic collection stopped, invoke once on the host:

```
BIN_START_ONEOFF=approved bash "$W/tools/target.sh" BinHonestStartFrames bin-start-frames-oneoff-1
```

Its 7G/8G -M7000 receipt passed (9.59 s, RSS 5957128 KiB, swap 0), then was
committed before ACK. No source edit or third attempt. The current u1-resume
controller retains its prior failed in-memory state. Finish that independent
walk and its audits, record its resources with resume_metadata.py, then launch
one fresh retained-object continuation (bin-resume). This consumes the accepted
Bin object and compiles only still-missing dependants; collect with
DONE-bin-resume. Use finish.py --label bin-resume only after that walk is done.
Do not launch while another controller is active. pulse.py reads the current
local ledger/manifest counts without modifying evidence or compiling anything.


Header extraction accounts for nested named arguments and bare let/have
assignments in theorem types, rather than stopping at the first := token.
HEADER-CORRECTIONS.tsv retains the four historical metadata corrections; both
BEFORE and AFTER now contain complete source headers. correct_headers.py reads
only pinned git objects. Reprocessing existing successful #check/#print output
requires no Lean rerun. No Lean source changed for this parser correction.


The first retained-object continuation u1-resume is finished. Its internal
summary predates the accepted manual Bin replacement: 2463 compiled / 1 failed /
822 blocked. The effective ledger is 2464 compiled with no current failure.
u1-resume controller resources are recorded (6054 s, RSS 5633740 KiB, swap 0).
The actual second continuation is bin-resume, launched from the same committed
staged sources/objects, with collector marker DONE-bin-resume. It never repeats
an accepted compile. Finalize with finish.py --label bin-resume after its DONE
marker and all ACKs. Twelve headline audits are currently measured; four code
axiom lists have whitespace-only rendering diffs, kept explicitly in the report.

## CERTIFICATE LAYER

The continuation selects the 236 additions in selection commit 3812eb406d8
from git objects, with 236/236 blob hashes matched. The selection has 12182
distinct module names and 12184 rows (two existing emission alternatives).
MANIFEST-cert.tsv is an extension; MANIFEST.tsv and ORDER.tsv retain the first
walk byte for byte. ORDER-cert.tsv includes the 236 and 51 extra selected
prerequisites, with a role on every row. MANIFEST-cert-prereqs.tsv lists those
51 exact bindings (37 shared and 14 sound-only). The lead confirmed on
25 November that these additional prerequisites use their selected soundness
sources exactly as pinned. No import is unresolved. The 14 proposed relabels
remain in SELECTION-UPDATES-cert.tsv for the selection owner.

The packaged BEFORE record is HEADLINES-BEFORE-cert.tsv: full source headers
and the packaged AXIOMS.tsv at 931f76314fe. The headline declaration
privacy_native_final65_distinct_conditional lives in AspisPrivacyCertificate63_65r
and is audited through AspisPrivacyCertificate63_67z. The seven additional
shared differences are import-only, with identical nonimport code and theorem
headers (UNIFY-DIFF-cert.tsv). No shared source is patched.

The retained continuation uses the following ordered LEAN_PATH:

```
$W/objects
$BASE_OBJECTS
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

W = OFFLOADS/codex-pv-unify-cert-20261125. BASE_OBJECTS =
OFFLOADS/codex-pv-unify-20261125/objects. Library/toolchain pins are unchanged
from the first walk. No object is copied, and none of the 3286 first-walk
modules is scheduled. cert_submit.py transfers a git archive of committed
sources and tools, maps one source per module in the new lane, and launches
cert_launch.sh detached. Its controller and each target pass turn.sh in their
own scopes: controller 1G/2G, Lean 5G/6G, MemorySwapMax=0. Before every target
require at least 65011712 KiB free. No host deletion is permitted.

```
python3 evidence/unify-20261125/tools/cert_prepare.py --revision COMMIT --stage EMPTY_DIRECTORY
python3 evidence/unify-20261125/tools/cert_submit.py BUILD_USER@BUILD_HOST
python3 evidence/unify-20261125/tools/cert_collect.py BUILD_USER@BUILD_HOST
```

cert_submit.py uses the current committed snapshot; --stage is an optional
local inspectable git-object-only export, not an object-cache export. Do not
submit twice to the same lane or relaunch a live controller. The certificate
recipe of record uses -j1 -M5000 -DElab.async=false; its additional selected
prerequisites use the unification -M5500 setting. Every call has a 600-second
review timeout and an immutable LEDGER-cert.tsv row committed before ACK.
An error blocks only dependants. An unchanged failed source is never retried.
The joint UnifyCertificateAudit checks all eleven headlines and prints axioms;
per-root audit sources allow later independent steps after a fork.

For a complete fresh build, use stage_all.py and full_controller.py described
below; they include the certificate roots and their 51 prerequisites. The
retained continuation above is the actual command sequence of this pass.

Complete from-origin export, including all 3573 selected closure modules:

```
python3 evidence/unify-20261125/tools/stage_all.py --revision COMMIT --stage EMPTY_DIRECTORY
```

Transfer that source-only export to a new host lane through a capped metadata
scope. Set W to that lane, LIB_ROOT and AENEAS_OBJECTS as above, then detach
`bash "$W/tools/full_launch.sh"` with nohup and a unique launcher log. Run
`UNIFY_LANE=project-offloads/NEW_LANE python3 evidence/unify-20261125/tools/full_collect.py BUILD_USER@BUILD_HOST`.
The full controller uses the combined topological order, first-walk -M5500,
certificate -M5000, the original per-module options and U1's single Bin one-off
if its first call is a memory failure. Each call has the same commit-before-ACK
barrier. It runs both UnifyHeadlineAudit and UnifyCertificateAudit, and reports
DONE-full. The superseded initial two-line memory-failing probe is omitted.
This recipe is supplied for reconstruction; it has not been run in this pass,
because the 3286 accepted first-walk compiles must be reused.

After a resource-only pause, inspect the previous controller exit and ensure
no controller is live. Keep sources, objects and receipts; continue by launching
cert_launch.sh with a fresh CERT_ROUND and unique launcher log. The controller
accepts its existing successful receipts and only schedules unattempted sources.
Never overwrite an earlier controller timing/admission file. A disk-preflight
exit with no Lean receipt is not a failed compile or a permitted memory retry.

Certificate source closure is checked once with cert_closure.py on the nine
committed roots. CLOSURE.tsv retains the first-walk row and adds this row;
CLOSURE-cert.tsv contains the extension row alone. Repository-wide ambiguity is
reported by the mandated checker; actual runner resolution remains one selected
source per module through the manifest mapping.

Actual resource-only continuation: the lead restored disk capacity, and the
preflight reported 73467796 KiB free, above the unchanged 65011712 KiB floor.
With the previous controller stopped, deploy the committed cert_launch.sh and
detach it with CERT_ROUND=cert-resume1 and a unique cert-resume1-launcher output.
The controller reuses seven accepted receipts and resumes at cert-0008, which
had never invoked Lean. Collect with cert_collect.py and marker DONE-cert.
Never relaunch either controller after DONE-cert. No accepted target is retried.

After DONE-cert and all receipt ACKs, export the committed cert_metadata.py
tool to the lane and run it in a turn.sh-admitted 1G/2G swap-0 scope with
CERT_ROUND=cert-resume1 and METADATA_REVISION set to the exporting commit.
It reads controller timing, summary, retained object count and disk metadata;
it never compiles a module. Record its controller and metadata receipts in
LEDGER-cert.tsv. Fetch accepted audit output to an uncommitted temporary folder:

```
python3 evidence/unify-20261125/tools/cert_fetch_audits.py BUILD_USER@BUILD_HOST TEMP_DIRECTORY
python3 evidence/unify-20261125/tools/cert_after.py --outputs TEMP_DIRECTORY
python3 evidence/unify-20261125/tools/cert_result.py --mirror REPORT_PATH
```

The certificate source checker already ran at a8818a56a02 with MISSING 0.
No root or prerequisite source changed during the continuation; use that receipt
and do not repeat the unchanged closure check or reconstruction-export check.

Audit wrapper correction: the initial joint and nine per-root audit wrappers
failed on the unsupported pp.width option. Remove that option from all ten
wrappers and the generator, commit before staging, then run the focused
UnifyCertAudit_AspisPrivacyCertificate62j first and UnifyCertificateAudit second
via cert_audit_repair.sh. Use unique cert-audit-option-* receipts, unchanged
5G/6G -M5000 caps, and collect with DONE-cert-audit-repair. These are changed
sources; no project module is rebuilt. Preserve all ten original diagnostics.
The correction is outside the checked certificate root dependency closure.

The actual correction was staged by cert_audit_stage.py from a committed git
archive under the lane's audit-fix-repo. AUDIT-REPAIRS-cert.tsv pins all ten
old/new hashes; staging checked both before replacing the active wrappers.
INITIAL_SOURCE_REVISION retains the controller's original source stamp, while
SOURCE_REVISION records the audit correction for its new receipts. The focused
and joint correction receipts both passed; no per-root source was recompiled
once accepted. RECIPE-CHECK-cert.json retains the original 3573-source export
receipt and adds the ten-wrapper git-object delta check. Imports and declared
statements are unchanged, so the certificate-root closure check is reused.

PLAIN-TREE RECONSTRUCTION (preparation; no Lean execution in this pass)

With a landing tree containing the selected tip paths, selection table, base
recipe and this evidence directory, run the source-only check first:

```
python3 TREE/evidence/unify-20261125/tools/tree_runner.py --tree TREE --preflight-only
```

For a reconstruction use a new output directory and the base inputs explicitly:

```
python3 TREE/evidence/unify-20261125/tools/tree_runner.py --tree TREE \
  --base-root BASE_ROOT --aeneas-direct AENEAS_DIRECT \
  --packages-root PACKAGES_ROOT --output NEW_OUTPUT \
  --admission TURN_SH --revision SOURCE_LABEL
```

BASE_ROOT names the base environment; AENEAS_DIRECT is its complete Aeneas
object directory and PACKAGES_ROOT holds package subdirectories. Their exact
locations are explicit, not inferred from BASE_ROOT. The runner prints its
search path and checks the recorded Aeneas hashes and, when present, the base
recipe's effective object index. It checks all selected source hashes before
compilation, checks the declared order against imports, requires a new output
outside the input tree, and uses the pinned toolchain on PATH. Each target is
admitted through TURN_SH and run in a swap-free systemd scope. It pauses below
64 GiB free and never deletes data. It writes LEDGER-fresh.tsv and, after both
audits, HEADLINE-DIFF-fresh.tsv in NEW_OUTPUT. Audit differences cause failure.
FRESH-READS.tsv lists the 14 non-selected files read from the landing tree;
external runtime inputs are the admission script, systemd-run, time, timeout,
the pinned Lean toolchain and the library objects enumerated by the base index.
The runner also reads its own newly written timing and audit output files.
No other option file or shim is read from the landing tree. The plain-tree
reconstruction itself has not yet run and is the next host task.


LANDING PREPARATION (66-byte manifests)

The tree runner reads MANIFEST-66.tsv, MANIFEST-cert-prereqs-66.tsv and
MANIFEST-cert-66.tsv directly at their source_path fields. The previous
manifest files remain the prior build record. Supply --toolchain-root with a
directory containing bin/lean; the runner executes that binary explicitly.
The tree_launch.sh launcher accepts TREE, BASE_ROOT, AENEAS_DIRECT,
PACKAGES_ROOT, OUTPUT, TURN_SH, TOOLCHAIN_ROOT and REVISION. An existing output
directory may contain only launcher and runner files. A package is skipped
only when the effective-object index exists and has no entries for it.
The source preflight must pass before any build.
