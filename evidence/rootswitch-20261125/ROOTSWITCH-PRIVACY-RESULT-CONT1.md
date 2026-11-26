Cone 1,139 (909 first-walk + 230 certificate); compiled 430 / failed 0 / blocked 0, pending 709; extra shared patches 0; restated privacy statements 5 (parent width 65 -> 66, right offset 33 -> 34, tag++left++right -> tag++left++[0xFF]++right); legacy-dependent privacy declarations 0; headlines audited 12/32, statements changed 0, bounds/counts UNMEASURED for remaining headlines, axiom lists changed 0 (20 UNMEASURED); added auxiliary premise none -> publicWidth_added : P % 4 = 0, headline premises unchanged.

Recording snapshot: `3d6a0d6452c35bf3ed6b971c38680dcb9779761c`. This is a scratch-overlay result on proposed root bytes: it becomes a source change only when the soundness lead lands the roots. Target not established.

The inclusive cone adds BinMerkle32Path itself to the supplied 908-row first-walk table; all other rows match. The three manifests contribute 909 first-walk, zero extra prerequisite and 230 certificate modules. Non-cone objects are used by reference from accepted unified receipts; the overlay guard forbids cone fallback.

Host preflight: 3573 staged source hashes checked; 2434 non-cone source receipts checked. Current free space: 67.390 GiB. Per-target caps are 5G/6G, swap 0; the inherited Bin-only one-off remains restricted as documented in BUILD.md.

Receipts: 441 calls; summed target wall 1271.55 s; maximum RSS 6188148 KiB; maximum recorded swap 0. Exact source revision, SHA-256, exit and normalized command are in LEDGER.tsv. Raw host output is retained only on the host.

The four selected privacy files retain the first-pass layout edits. RESTATED.tsv gives five old/new layout declarations, and ADDED.tsv names publicWidth_added on the new auxiliary lemma. No headline premise is added. UNSELECTED.tsv records the three non-P variants absent from the selection/manifests, LEAD TO CONFIRM. Three of the soundness lane’s nine patch modules occur here; SCRATCH-INPUTS.tsv records exact matching hashes and the six unused modules.

Repair attempts recorded: 0/200. Failures are observations, not six-attempt impasses. No privacy declaration is deleted. Every observed failed or blocked module is listed in RESULTS.tsv; compiler diagnostics are in FAILURES.tsv.

Current failed modules: none.

Historical failure and accepted replacement: `BinHonestStartFrames` / `walk-01700` exit 1, wall 8.39 s, RSS 5633912 KiB, swap 0; `walk-01700-oneoff` exit 0, wall 11.85 s, RSS 6188148 KiB, swap 0. Old/new source SHA-256: eaa6148e406b978f2ee34ad146b744d16fb11f936f7cdbde5a0f41ae7f9c049d / eaa6148e406b978f2ee34ad146b744d16fb11f936f7cdbde5a0f41ae7f9c049d. Scope and Lean limits are recorded on both ledger rows.

Controller status: paused at completed receipt barrier.

Walk controller DONE: False. Remaining work: finish pending targets/audits and the final-source closure check.

Each headline row in HEADLINES-AFTER.tsv gives its file, recording commit, root list and ordered LEAN_PATH reference. No runtime suite, emission regeneration or package-wide regression is requested or run.

Context continuation instructions. This pass stops for context, with the work
unfinished. All four switched roots and the three inherited scratch modules
used in this privacy closure have accepted receipts. HonestPreludeJoin is the
only one of the four edited privacy files reached so far; the other three
remain ahead. No repair attempt has been spent (0/200).

Of the 236 certificate modules, six do not import the computed cone and are
retained by reference: AspisPrivacyCertificate62aa, AspisPrivacyCertificate62ac,
AspisPrivacyCertificate62h0, AspisPrivacyCertificate62ab,
AspisPrivacyCertificate62ad and AspisPrivacyCertificate55aP. Thus the actual
scheduled certificate cone is 230 modules. No additional prerequisite imports
the cone. This is separate from the first-walk difference of 908 -> 909 caused
by including the switched BinMerkle32Path root itself.

The local collector is stopped and /tmp/rootswitch-collector-stop exists.
The lane controller was stopped at a completed receipt barrier with no active
child. The last completed receipt was then committed and acknowledged, so
there is no outstanding receipt and no live Lean job in this lane. All source,
objects, raw timing and receipts remain on the host. The next unattempted
target is ORDER sequence 2734, AspisRR85PublicationBoundary. Do not submit a
new lane, reset source, repeat an accepted compile, or repeat the consumed Bin
one-off.

Read the binding rules and unified recipe from the brief, check the named
branch/worktree and committed state, then restart the stopped controller with
a fresh round label:

```
python3 evidence/rootswitch-20261125/tools/resume.py BUILD_USER@BUILD_HOST --start-stopped --round cont1
rm /tmp/rootswitch-collector-stop
python3 evidence/rootswitch-20261125/tools/collect.py BUILD_USER@BUILD_HOST
```

resume.py deploys committed tools, checks that this lane has no active
controller or Lean process, stamps the source revision and detaches the
controller. The controller reuses accepted receipts, including the accepted
Bin one-off, and starts the first missing target. The new target runner checks
the 64 GiB disk floor again after admission. The last measured free space is
67.390 GiB; admission and the disk guard still decide whether work can start.
No host deletion is authorized.

Continue all 709 remaining cone targets, auditing each newly available root.
Twelve headlines are measured with unchanged headers, printed statements and
axiom lists; twenty remain unmeasured. The pending private layout files are
ComposeSeparation34P, ComposeWidths35P and AspisPrivacyCertificate56aP. Any
repair follows the original brief: shared changes only as external scratch
proposals with patches and classifications; privacy statement changes only
for layout; retain legacy declarations; name added premises; commit sources
and every accepted receipt. Stop collection at a receipt boundary before
other git writes. Six distinct residual-goal attempts are required for a
single-goal impasse; this pass encountered no such impasse.

After the walk and permitted repairs, run closure.py once on the final source
snapshot and include its exact three summary lines and status in the final
report (MISSING must be zero). It has not run in this pass. Preserve and
summarize controller timing files as needed; never commit raw host logs.
Refresh HEADLINES-AFTER.tsv, HEADLINE-DIFF.tsv, RESULTS.tsv and the main result
with report.py, commit the result, and refresh the requested infrastructure
mirror. The report helper does not itself run or insert the closure check;
append that recorded closure result explicitly before final delivery.

This is a scratch-overlay experiment on proposed root bytes. Landing the
shared roots remains the soundness lead's source change; no security target
is established by this checkpoint.
