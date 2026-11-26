# Soundness module-resolution inventory

This is a tooling record, not a proof or a replay. The header pins the requested source revision and lists the roots and object search order. `W` is the workspace root used by BUILD-SOUNDNESS-LANES.md; `W/../node-tag-20261123` is its sibling. `$LEAN_SYSROOT/lib/lean` denotes the Lean 4.36.0-rc2 toolchain's implicit object directory, searched after the listed LEAN_PATH; it is not an explicit LEAN_PATH entry. Package names are identifiable from object directories (the Aeneas library is `W/x20/aeneas-objs`). Repository source paths are relative to the repository root. `plan_source_sha256` is the host plan or packaged-source hash when available; `sha256` is the actual git source hash.

Import heads were read from the pinned git sources selected by the first object, with nested comments removed and `public import all` handled; sources with no object were traversed too. Package and toolchain source heads were inventoried from the build host (up to 120 lines); package contents and objects are not pinned by these files. Consequently missing or unusually long package headers could leave closure gaps. Git candidate copies are enumerated by module suffix; rejected paths are alternatives, not claims that each was used for a build. The item-29 source is taken at 07212926237. For X21 joint sources, the packaged-source hashes were compared with the committed host-record copies.

`no-object (compiled without -o)` records the requested no-object classification; object absence alone does not independently establish the compiler command. `source-inferred-from-rebuild-plan` means a rekey overlay object had no matching refine source or direct rekey plan entry, so the round-6 source plan was used as a provisional candidate and `no-plan-entry` marks the missing direct plan; it does not establish that the overlay object was built from that candidate. `source-inferred-from-unique-copy` similarly marks a sole matching source path without direct receipt evidence. `sha-mismatch` marks a candidate that differs from the host source hash. Where a source cannot be established, closure traversal cannot be complete. In particular `ProverAspis.Funs` has neither an object nor a located source. This inventory does not establish object/source identity for overlay objects or provide reproducible-build evidence.

| Environment | Modules | package | no-object | no-plan-entry | not-on-origin | sha-mismatch | inferred rebuild | inferred unique |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| x21-fund | 9230 | 5934 | 135 | 1422 | 0 | 2 | 1422 | 3 |
| x20-rr-lean | 8864 | 5934 | 0 | 0 | 0 | 0 | 0 | 0 |
| x20-rr-ks | 8751 | 5934 | 0 | 0 | 0 | 0 | 0 | 0 |
| x20-item-29 | 8764 | 5934 | 2 | 0 | 0 | 0 | 0 | 0 |
| x20-rr-ksc-final | 9054 | 5934 | 0 | 0 | 0 | 0 | 0 | 0 |

Flags can overlap; counts are per environment, not unique across environments. The JSON files enumerate all flagged modules and rejected copies.

The `x20-rr-ksc-final` root is `AspisRRKSC5Final`; its ordered search path is the coherent replay receipt’s `p0/rr-final/objs-x20`, `p0/rr/objs-x20`, then the X20 environment roots, followed by the implicit toolchain directory, as enumerated in the JSON. Its other flag count, `package-source-unavailable`, is zero. The reconstructed `generate-final.py` inventories the host before resolving imports, using the preceding inventories’ method; it does not compile. All 206 fresh-overlay receipt source hashes match the pinned sources. This traversal has 3,120 project modules and 1,414 with duplicate candidates; the landing closure check reported 3,182 and 1,462 respectively using its own duplicate-copy traversal. The counts are not reconciled, so completeness relative to that independent check remains open.

The 2026-11-25 contract-row update changes the X21 fund row for `contracts.SdkAddressDerivation_poolFindCreate` after a comment-only source change.
The four X20 inventories contain no such module; `update-row.py` updates a uniquely matching row and preserves the remaining manifest.
The single-module compile and axiom output are recorded in [CONTRACT-ROW-UPDATE-20261125.json](../CONTRACT-ROW-UPDATE-20261125.json); this is a tooling record, nothing proved.

The 2026-11-25 `x22-root-switch-resolution.json` uses the same generator with
`--output`, `--environment x22-root-switch`, `--canonical-manifest` pointing at
x20-rr-ksc-final, and `--inventory-path-order`. The first object directory is
`W/p0/root-switch-source-20261125/out`, followed by the accepted S2, S3 and S1
experiment overlays, then the original X20 order. These overlays are retained;
this inventory does not install or modify them. `--check` recomputes the chosen
output without writing it. The canonical-manifest option retains the explicit
X20 source mapping even when the first object is in an experiment overlay.

X22 has 9,054 modules (3,120 project, 5,934 package/toolchain). The 1,824 project
rows resolved through accepted experiment objects or the new overlay carry
`source-fingerprint-only; coherent-rebuild-owed`. Their source bytes and imports
are audited against accepted measurements; this flag does not claim a fresh
coherent rebuild. X22 pins the exact source commit, traverses its import closure,
and includes no deferred deployed-verifier certificates. The existing X20/X21
resolution JSON files are unchanged. The full lane limits, failures, hand-backs
and final five-statement comparison are in `../ROOT-SWITCH-20261125-RECORD.md`.
