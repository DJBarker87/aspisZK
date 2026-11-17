# X21-ENV preflight: packaging blocked

Status: target not yet established. Tool record, nothing proved.

Lane X21-ENV for zk-73, 17 November 2026. Branch aspis/x21-env-20261117,
base c9056f4d52f73a61149516ad9b81553f38f586e5. Pin
25693841f3e5e57814811a6a05ccb14d4147b957. W is
/home/dombarker/project-offloads/future-version-20261111 on dombarker@100.108.41.90.

**env/x21 is not established.** The installed packaging step cannot accept this
lane or the new Pool emission. ASPIS-PIN-RULES section 3 explicitly requires a
separately reviewed audit and input-record update for a changed emission.
No accepting replacement was invented, and no existing gate was loosened.
The lead must supply that reviewed update before the dependent work can run.

## Recorded inputs and refusals

[scripts/preflight.sh](scripts/preflight.sh) copies exactly eight raw Lean files
and two externals tables from W/pool-r3a/x7/runs/4d5140e0925 to
W/x21env/runs/4d5140e0925; no Rust, Charon, native objects or keys are copied.
[raw-copy.sha256](host-record/raw-copy.sha256) records all ten inputs. Pool Funs
is 610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc;
Pool Types is 1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8.
[installed-driver.sha256](host-record/installed-driver.sha256) and
[installed-inputs.json](host-record/installed-inputs.json) seal the installed
entry point and audit record inspected during this preflight.

The actual `fv_package_joint.sh` invocation exits 1 immediately, before any
compute or slot, because it permits only nonsymlink runs under W/x7/runs or
W/x21/runs. [entrypoint.log](host-record/entrypoint.log) retains the traceback.
Its unchanged worker is then invoked diagnostically under fv_slot.sh:
X21ENV-audited-input-preflight exits 1 at the audited-input mismatch for Pool
Funs. This independently demonstrates that merely allowing the directory would
not admit R3A. No joint directory is generated. See the full
[receipt](host-record/receipts/X21ENV-audited-input-preflight/stderr.log).
The copied Pool externals.tsv also differs from the sealed input table;
[externals.diff](host-record/externals.diff) retains the full textual difference.
Its audit must be included in the reviewed update. All four verifier raw files,
both Pool templates and the verifier externals table retain the sealed hashes,
as [input-comparison.json](host-record/input-comparison.json) records.
Other installed restrictions include X21-only attempt prefixes, the old X19
loader's principal hashes, and equality to all X19 final03 packaged sources.

## Stale-object exclusion diagnostic

The proposed policy excludes all REBUILD-X20 roots, including the mixed bound
rounds and final/unbound-out. No placeholder or stale fallback is included.
[scripts/guard.sh](scripts/guard.sh) runs a planted contaminated control first:
[Guard.lean](host-record/Guard.lean), importing the actual landed
AspisPoolHandlerStep, exits 0 with the old round/program objects. With the
[candidate path](host-record/candidate-lean-path.txt), it exits 1 because that
module cannot resolve. [guard-results.txt](host-record/guard-results.txt) and
the two full receipts retain both outcomes. This is a candidate-path diagnostic,
not a completed environment gate; X21 program objects do not yet exist.

## Remaining work

No packaged module was compiled or reused in this lane. No joint smoke,
#print axioms or compiled declaration-inventory gate ran. No env/x21 path files
or SHA256SUMS are published, because they would name an unbuilt environment.
After the reviewed packaging update, run the required packaging, reuse-layout
checks, per-module builds, inventory/axioms gates, joint smoke and final stale
resolution test before sealing those files. [PROPOSAL.md](PROPOSAL.md) contains
only the proposed cutover and `X21_ENV_25693841F3E` landing-check changes.
No pin docs, installed driver, X20, p0 or x6 objects were modified.

Three admitted scopes used 8 GiB MemoryMax, 6 GiB MemoryHigh and zero swap;
admission was checked separately before each Lean invocation. Attempt budget
used: 3/60. [receipts-summary.tsv](host-record/receipts-summary.tsv) records
commands via argv.txt, exits, wall time, RSS, cgroup peak and swap. All receipt
inputs are pinned by the raw and driver manifests and the candidate path file.
The lightweight entry-point rejection has no slot receipt because it never
reached a compute job. All Lean ran on the host; none ran on the Mac.

Operational deviation: initial script upload mistakenly wrote
W/x21env-preflight.tmp outside W/x21env. It was immediately moved into
W/x21env/scripts/preflight.sh before execution. No pre-existing lane file was
modified. Subsequent task writes stayed under W/x21env, apart from fv_slot.sh's
standard shared locks/receipts. No wallet/account key action occurred.
