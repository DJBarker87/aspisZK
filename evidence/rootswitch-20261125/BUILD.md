Scratch-overlay compilation on proposed root bytes. Composition record, target not established.

The branch starts at 33bf94e4a8c. The four proposed root files come from
55cb79f7f51 via patches/A-ROOT-DIFF.patch, at their selected ported bindings.
Shared sources in the repository are never changed. prepare.py reconstructs
shared sources in a new directory outside the repository, applying the
soundness lane's nine recorded patches where those modules occur. Three of
the nine occur in these privacy manifests; SCRATCH-INPUTS.tsv pins all nine.
Further shared proposals go in patches/ and PATCHES.tsv. The inherited patch
classifications remain in PATCHES-inherited.tsv.

The selected privacy-only changes from 55cb79f7f51 are in their tip_path files.
RESTATED.tsv contains all changed layout declarations, including definition
bodies. ADDED.tsv names the auxiliary publicWidth_added premise. The three
non-P variants named in the brief have no selection row or manifest entry;
UNSELECTED.tsv records this binding discrepancy, LEAD TO CONFIRM. No adapter
or restore is imported. No extracted source is edited on the host.

MANIFEST.tsv has all 3,573 source bindings, baseline and overlay hashes, imports
and cone membership. ORDER.tsv is the requested ORDER.tsv then ORDER-cert.tsv
filtered to the inclusive 1,139-module cone. The five roots include BinGrammar.
The supplied 908-row first-walk cone omitted BinMerkle32Path itself; all other
rows match. Our inclusive first-walk cone has 909 modules (463 privacy-only,
446 shared); 230 certificate modules and no additional prerequisites lie
above it. The other 2,434 sources remain present for source closure but their
accepted objects are referenced, never copied or recompiled.

Commit all source, tools and metadata before submitting:

```
python3 evidence/rootswitch-20261125/tools/submit.py BUILD_USER@BUILD_HOST
python3 evidence/rootswitch-20261125/tools/collect.py BUILD_USER@BUILD_HOST
```

Submission runs prepare.py --revision COMMIT --stage NEW_EXTERNAL_DIRECTORY,
checks the metadata, transfers source only, validates source hashes and the
accepted non-cone source receipts, then detaches launch.sh with nohup. The host
lane is OFFLOADS/rootswitch. No first-walk cache is copied. The effective path is:

```
$W/objects
OFFLOADS/codex-pv-unify-20261125/objects
OFFLOADS/codex-pv-unify-cert-20261125/objects
$LIB_ROOT/.lake/packages/Cli/.lake/build/lib/lean
$LIB_ROOT/.lake/packages/batteries/.lake/build/lib/lean
$LIB_ROOT/.lake/packages/Qq/.lake/build/lib/lean
$LIB_ROOT/.lake/packages/aesop/.lake/build/lib/lean
$LIB_ROOT/.lake/packages/proofwidgets/.lake/build/lib/lean
$LIB_ROOT/.lake/packages/importGraph/.lake/build/lib/lean
$LIB_ROOT/.lake/packages/LeanSearchClient/.lake/build/lib/lean
$LIB_ROOT/.lake/packages/plausible/.lake/build/lib/lean
$LIB_ROOT/.lake/packages/mathlib/.lake/build/lib/lean
OFFLOADS/future-version-20261111/x20/aeneas-objs
```

LIB_ROOT is OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean.
Toolchain and Mathlib pins are the unified recipe's Lean 4.36.0-rc2 and
9d581dfff2e41de989072ea63abf3daf69311520. Library objects are unchanged.

Every target runs lake env lean -j1 -DElab.async=false in its own turn.sh
admitted scope, MemoryHigh=5G, MemoryMax=6G, MemorySwapMax=0; -M5500 for the
first walk/prerequisites, -M5000 for certificates. The same per-module options
as the unified recipe are retained. Only BinHonestStartFrames may use its
historical one-off 7G/8G -M7000, after a recorded initial memory failure and
with ROOTSWITCH_BIN_ONEOFF=approved. The guard rejects all other unchanged
retries and all repeats of accepted compiles. A 600-second timeout is the
review point. No cap increase follows any other memory failure.

Before every target, require at least 67,108,864 KiB free (64 GiB); below it
pause, retain everything and report. Admission is always turn.sh's decision.
The controller and metadata scopes are 1G/2G, swap 0. Raw stdout, timing,
admission logs, failed objects and accepted objects remain on the host.
LEDGER.tsv is the portable receipt table, committed before each target ACK.
The controller continues all targets independent of a failure. guard.py
checks all reached cone imports against accepted overlay receipts and object
hashes before each call: a cone module can never fall through to old objects.

To stop collection at a target boundary, create the external local sentinel
/tmp/rootswitch-collector-stop and wait for collect.py to exit. The remote
controller waits for ACK if needed. Remove that sentinel only when deliberately
resuming collection. Do not run concurrent git writers. A continuation reuses
receipts, never repeats identical failures and uses a new ROOTSWITCH_ROUND.
Repair attempts are recorded in ATTEMPTS.tsv, with isolated residual goals;
the authorized limit is 200. Six different attempts on the same goal are
required before calling it blocked. LEGACY-DEPENDENT.tsv retains declarations;
no privacy declaration is removed to make the walk proceed.

HEADLINES-BEFORE.tsv copies the 21+11 full statements and axiom lists from
the unified AFTER tables. The per-root RootsAudit sources allow every available
headline audit even after an unrelated failure. Each headline's report must
name its source file, recording commit, roots and this path order. The closure
checker runs once after final source changes; its three summary lines belong
in the result. No cached compilation is a release reconstruction claim.

Actual controller tool upgrades used resume.py at completed, unacknowledged
receipt barriers, with no live Lean child. The initial controller and
receipt-checkpoint1 controller were stopped only at those barriers; the
headline-cadence controller reuses every accepted receipt and audits each
headline as its root becomes available. These tool-only upgrades do not
repeat a project compile. BinHonestStartFrames used its historical one-off:
walk-01700 failed at -M5500 under 5G/6G; walk-01700-oneoff passed at -M7000
under 7G/8G, unchanged source, swap 0 on both. Both rows remain in LEDGER.tsv.

After final source changes, run the committed source-check wrapper once:

```
python3 evidence/rootswitch-20261125/tools/closure.py INFRA/closure-check.py
```

It checks each headline file and the certificate audit root, records the
checker's three exact summary lines, status and resources in CLOSURE.tsv,
and reuses an unchanged source/root/checker receipt. Repository-wide
ambiguities are retained in the checker status; the scratch manifest and
patch reconstruction separately give the runner's one-source bindings.

For a context handoff, stop local collection, then run resume.py --pause-only
at a completed unacknowledged receipt barrier. It stops only this lane's idle
controller, with no active child; nothing is deleted. Collect that last receipt
once, then retain the local stop sentinel. The continuation starts the stopped
controller with resume.py --start-stopped --round UNIQUE_LABEL before resuming
collection. See ROOTSWITCH-PRIVACY-RESULT-CONT1.md for the first such checkpoint.
target.sh rechecks the 64 GiB floor after admission as well as before it.

This is a scratch-overlay result on proposed root bytes. It becomes a source
change only when the soundness lead lands the roots.

Client emission continuation (lead step 7). emission_diff.py compares every
generated declaration in the four pinned files, requiring exact block-byte
coverage and identical module preambles/epilogues. The immutable item-29 bytes
match 49088c61414. EMISSION-DIFF.tsv records 3,708 same, 50 comment-only, four
changed and three added declarations. The payment type and publication helper
are additions beyond the separator constant. EMISSION-PARENT.md contains the
exact parent definition. No emitted source is edited.

emission_plan.py computes the reverse cone from the same three manifests:
1,292 modules, all in the first-walk layer, overlapping 180 layout-cone
modules. It schedules the six code headlines in EMISSION-HEADLINES.tsv. The
other 26 headline roots do not import ProverAspis. EMISSION-MANIFEST.tsv pins
the four new emissions and all unchanged overlay source bindings.

After the layout walk completes and its collector stops, commit the phase
metadata and tools, then install only committed sources with:

```
python3 evidence/rootswitch-20261125/tools/emission_submit.py BUILD_USER@BUILD_HOST
```

emission_submit.py requires the layout DONE marker and no live lane controller
or Lean process. It checks every selected source hash before launch and the
64 GiB disk floor before the emission sources are installed. Its files go to
new source/revision directories in the existing rootswitch lane. It does not
copy objects. The four emitted files compile first, in manifest order:
TypesExternal, Types, FunsExternal, Funs. Other modules follow the unified
ORDER. Each target has a separate turn.sh-admitted 5G/6G scope with swap 0,
-j1 -M5500 -DElab.async=false. Only ProverAspis.Funs may take one explicit
7G/8G -M7000 attempt if its first 6G call reports memory failure, as authorized
in step 7b. That exception is separate from the consumed layout Bin one-off.
All other unchanged context retries are rejected. The 600-second review and
64 GiB disk floor are retained.

The item-29 LEAN_PATH order is the earlier order with $W/objects-emission
prepended. The changed emission modules compile from $W/emission-src;
unchanged selected source modules compile from $W/src. Shared source remains
scratch-only. All six audit roots import their named selected code root and
print the unchanged headline names. emission_core.py fingerprints each
module's transitive selected source context; emission_guard.py rejects a
missing/current-context receipt or object mismatch in either cone. A module
in the emission cone can never fall through to a prior-layout object.

The local synthetic guard check is:

```
python3 evidence/rootswitch-20261125/tools/emission_guard_preflight.py
```

It tests old-cone fallback, stale-context receipts and both object-drift
paths, plus a matched accepted overlay, without invoking Lean. Local Python
syntax and shell syntax checks also run before deploying these tools.

Remove the external local collector sentinel deliberately when ready, then:

```
python3 evidence/rootswitch-20261125/tools/collect.py BUILD_USER@BUILD_HOST --phase emission
python3 evidence/rootswitch-20261125/tools/emission_report.py BUILD_USER@BUILD_HOST
```

Every accepted emission receipt is committed in EMISSION-LEDGER.tsv before
its ACK, including its transitive context hash. Failed diagnostics go to
EMISSION-FAILURES.tsv. Raw output remains on the host. emission_report.py
writes the six full statement/axioms comparisons, per-module results and
first blockers, and appends the emission result to the main report. Run the
layout report helper before the emission helper when refreshing both; their
accepted audits remain separate. No item-29 compile is implied by this build
plan or by the declaration comparison.

The receipt collector now combines a committed ACK with a bounded wait for
the next receipt in one admitted metadata scope. It never acknowledges a
receipt before checking that the exact row is committed. --once acknowledges
immediately. A stop sentinel leaves the controller at a retained receipt
barrier, suitable for the existing pause-only tool. This cadence change does
not replay a Lean target.

The actual graph has maximum import depth 628 (485 inside the emission
cone). emission_core.py therefore fingerprints contexts with an iterative
postorder traversal, preserving the same per-node digest formula. The local
guard preflight also accepts a 700-module chain, and all 3,573 real manifest
contexts were fingerprinted without Lean. Emission reporting filters receipts
and audits by the current transitive context, so an older accepted context
cannot substitute for a new source environment.

For an emission context checkpoint, stop local collection at the external
sentinel and use the phase-specific idle-controller barrier:

```
python3 evidence/rootswitch-20261125/tools/emission_resume.py BUILD_USER@BUILD_HOST --pause-only --round LABEL
```

After pausing, collect any last receipt once and retain the sentinel. A new
continuation restarts only our stopped emission controller, retaining every
accepted source-context receipt and object:

```
python3 evidence/rootswitch-20261125/tools/emission_resume.py BUILD_USER@BUILD_HOST --start-stopped --round UNIQUE_LABEL
```

Then deliberately remove the local sentinel and use collect.py --phase
emission. emission_resume.py deploys committed tools only; it never replaces
a selected Lean source. A proof-source repair requires a separate committed
source/manifest update, not this tool-only restart. A completed emission walk
cannot be restarted through this checkpoint command.

The item-29 walk encountered a duplicate attachment in
`CompilerRowBindEntry32a`. The pre-repair source and layout staging are pinned
by revision `ed9d6324107184985fadd62f21d3639d3b34b7d3`; after the layout phase, the committed
emission repair replaces the attachment with its existing import. To reproduce
the recorded transition on a fresh lane, install the committed repaired source
and corresponding EMISSION-MANIFEST.tsv at the completed receipt barrier using
`emission_repair.py` with the old SHA-256 recorded in the result. It preserves
the prior source and only replaces the selected privacy source from the commit.
The item-29 emission already contains both matching declarations. The original
failure and accepted replacement remain separate receipts. The final checker
found no missing sources and reported repository-wide duplicate names; the
selected staged overlay, rather than the entire repository, determines the
runner's module path. Non-cone objects were reused by reference.
