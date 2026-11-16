# X21-INSTALL — separate gated joint packaging step

Status: target not yet established. Tool record, nothing proved.

Lane for zk-73, 16 November 2026. Branch `aspis/x21-install-20261116`, based on
future-version `fc414b0e6e0a7abce98bce3c9068b626149c2165`. W is
`/home/dombarker/project-offloads/future-version-20261111` on dombarker@100.108.41.90.

Installed entry point: `W/x7/bin/fv_package_joint.sh`. It runs separately after
the existing X7 driver and takes one run directory. Example, with a fresh prefix:

```bash
bash "$W/x7/bin/fv_package_joint.sh" "$W/x7/runs/<label>" \
  --attempt-prefix X21-<unique-label>
```

The installation adds five files, retained in [scripts](scripts/): the shell
entry point, Python orchestrator, unchanged X19 packaging and smoke generators,
and a sealed X19 input-hash record. Exact installed SHA-256 values are in
[installed.json](host-record/installed.json). The output is `<run>/joint/`:
`src/` has two shared modules, eight program modules, the joint smoke and native
plant; `out/` has the freshly compiled objects. `gates.json` is emitted only
after the complete step succeeds. Existing joint directories are refused.
`--package-only` is diagnostic and cannot produce that completion record.

The step admits only the eight raw Lean files and two externals tables that
match X19's audited inputs byte for byte. It checks every retained audit,
provenance, trust-map and feature-resolve hash before using X19's type records.
A new run label with identical raw files is accepted; any changed raw emission
requires a separately reviewed audit/input-record update. No automatic inference
that stale type records describe new source is made. This conservative limit
is deliberate. The copied diagnostic run contains only those ten files before
packaging; it does not copy raw native objects, Rust, Charon output or proof objects.

X19's `package.py` is unchanged: installed as `fv_package_joint_x19.py`, SHA-256
`f6afebe62ccbc1a2d359f08cdf10c77a2c873a4e53107d201148a4836f237c1f`.
The wrapper calls its original load/decide/generate/plants/gates functions.
`RoutedRoot` redirects only its hard-coded raw-run reads to the supplied run;
its feature-resolve reads continue to use the hash-checked original provenance.
The wrapper writes its own four-column decision table for the unchanged smoke
generator, rather than calling X19's hard-coded command-line reporting routine.
It also records actual routed input paths, builds, receipts and preservation
gates. These are integration/reporting changes; sharing decisions, declaration
splitting, generated module bytes and X19 gates are unchanged. The sources are
compared with all 12 X19 final03 Lean files before any real compile.

Each module runs through a separate `fv_slot.sh` scope, at the default 8 GiB
cap, no swap, with `lean -j1 -M7000 -DElab.async=false -DmaxErrors=100000`.
The wrapper therefore rechecks admission before every compile: 12 GiB available
floor after the cap, aggregate caps at most 96 GiB, load below 20. Its output root
comes first on LEAN_PATH, then `W/x20/aeneas-objs`, then X20's nine explicit
package roots. No lake, x3 library cache root, proof object root or precompiled
X20 program object root is used. X20's patched library is reused read-only;
this lane does not rebuild it or perform a switchover. X20's lead disposition,
which requires this same recipe, supersedes its earlier blocked README.

Plants precede the real reproduction. [plants.txt](host-record/plants.txt)
records an actual Pool `solana_pubkey.Pubkey` external type changed from `Type`
to `Nat`; `X21-type-plant-package` exits 1 at the audited-input check, with no
joint output. Independent changed-file fixtures also fire the same manifest
comparison predicate used for raw preservation, driver preservation and source
reproduction, and their restored fixtures pass. These fixtures do not modify
the actual pre-existing drivers or the successful run's raw inputs. X19's own
plants run again during packaging. The native missing-constant plant must exit
1 with an error before real module compiles begin; its slot harness exits 0
only when that rejection is observed.

The authoritative run is `W/x21/runs/d634-copy`. Its
[G-reproduce completion record](host-record/joint/gates.json) reports PASS,
with joint smoke exit 0 and zero errors. All ten real shared/program modules
compiled with exit 0 and zero errors. The [packaged source list](host-record/packaged-sources.sha256)
equals the [X19 list](host-record/x19-sources.sha256) byte for byte.
[G-raw-unchanged](host-record/raw-after.sha256) preserves all ten input files.
G-driver-unchanged preserves all **209** pre-existing recursive files;
[before](host-record/bin-before.sha256) and [after](host-record/bin-after.sha256)
retain the complete listings. [Local validation](host-record/local-validation.json)
also checks all 3,576 current X20 library-object hashes against X20's prior
recorded object manifest; all match.

There were **16 slot attempts** (budget 40), each with 8 GiB MemoryMax and
MemorySwapMax 0. [Receipt summary](host-record/receipts-summary.tsv) records
commands via the per-attempt argv files, exit, wall time, RSS, cgroup peak and
swap. The largest real compile, `X21-reproduce02-AspisX1-Funs`, exited 0 in
32.65 seconds, maximum RSS 3,493,044 KiB, cgroup peak 2,346,799,104 bytes,
swaps 0. JointSmoke took 1.07 seconds. Scope admission logs are retained for
every compile. The collection receipt was refreshed after it completed;
`record.sha256.json` retains the earlier in-flight snapshot, while
`FINAL-SHA256SUMS` seals the final collected evidence.

The initial `X21-reproduce-package` attempt failed before compilation because
the wrapper omitted the decision table required by the unchanged smoke generator.
Its partial output, logs and original wrapper revision are retained under
[failed-package-01](host-record/failed-package-01), the receipts, and
[scripts/attempt-revisions](scripts/attempt-revisions/). The corrected wrapper
was replaced atomically, and the fresh `X21-reproduce02-*` attempt series is
authoritative. No unchanged full regression was repeated.

The entire pre-existing `W/x7/bin` was copied to `W/x21/bin-before` before
installation. The full recursive before/after SHA-256 lists include fixture
files and existing pyc files, not just executable scripts. The preservation
gate checks every original path while allowing added files. Python bytecode
writes are disabled. Source/objects/library manifests are retained under
[host-record](host-record/); the large compiled objects remain on the host.
X20 source/object hashes were collected after this build, not represented as
a contemporaneous pre-build snapshot or a new coherent library replay.

[PIN-RULES-PROPOSAL.md](PIN-RULES-PROPOSAL.md) proposes when the step must run.
No pin document was edited. No raw emission, Rust, Charon/Aeneas binary, W/x3,
W/x20 library source/object, W/p0, proof, deployment, account or wallet key was
changed. No re-emission or proof-lane switchover was performed. Passing these
tool gates establishes neither source semantics nor any security target; the
lead still controls adoption, rule changes and integration with proof lanes.

Local verification parsed all authored Python, checked Bash syntax and checked
installed-script hashes against the copied sources. Authored scripts, this README
and the rule proposal pass `git diff --check`. The complete evidence diff flags
whitespace in byte-preserved generated Lean and inherited TSV/source records;
those artifacts are retained unchanged to preserve the hash comparisons. The
original collected receipt summary is kept separately from the final summary.
