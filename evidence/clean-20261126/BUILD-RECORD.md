Tool record for the current format only. All Lean invocations are in LEDGER.tsv; raw host output is excluded. Every invocation ran through tools/host_target.py, one at a time, after turn.sh, with MemoryHigh=5G, MemoryMax=6G, MemorySwapMax=0 and a 62 GiB free-disk guard before and after admission. No compiler invocation occurred for j001. Its missing optional package directory was handled by selecting the available package roots, as in the predecessor runner.

The recorded command template is:

```text
python3 $T/evidence/clean-20261126/tools/host_target.py REV RUN MODULE
systemd-run --user --scope --expand-environment=no -p MemoryHigh=5G -p MemoryMax=6G -p MemorySwapMax=0 /usr/bin/time -f '%e\t%M\t%W' -o $RECEIPT/time timeout -k 5s 600s lake env env LEAN_PATH=$OBJECT_ORDER lean --root=$T/evidence/clean-20261126/lean -j1 -M5000 -DElab.async=false -o $W/objects/MODULE.olean $T/evidence/clean-20261126/lean/MODULE.lean
```

`W` is the dedicated `project-offloads/clean-20261126` lane. `T` is its archived revision's `tree` directory. Lean is pinned to `leanprover/lean4:v4.36.0-rc2`; the lake working directory is the pinned Aeneas library directory recorded by the predecessor lanes. The early archive label `pass02` denotes exactly source revision `70c78dcd459`; collect.py resolves that deployment label to the archive revision in the ledger. All other revision labels are literal source commits. Every successful receipt's source SHA-256 matches the committed source; manifest.py checks this.

The object path order, relative to the lane, is:

```text
objects
../p4carry-20261126-b/objects
../epschk66-20261126/objects
../rootswitch/objects-emission
../rootswitch/objects
../codex-pv-unify-20261125/objects
../codex-pv-unify-cert-20261125/objects
../future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean       (if available)
../future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean
../future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean
../future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean
../future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
../future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean
../future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean
../future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean
../future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean
../future-version-20261111/x20/aeneas-objs
```

Unavailable optional package directories are omitted by the runner. Existing objects were used read-only by reference; none was copied to seed this lane. The preceding carried, self-check, rootswitch and unified source bindings are the manifests named in the brief. CLOSURE-CLEAN-66.tsv gives the exact selected source path, source hash and imports of all 3,054 modules in the new import closure, including the six new modules. It selects one source per module, without creating any project source copy. The initial complete source export is the archive of b562ec3f5e7. Later small exports contain the new evidence directory; the unchanged dependency sources are in that complete export and have the same bytes in every later source commit. For a fresh rebuild, archive the final commit in full and use the closure table's single selected binding per module, in its recorded dependency order. The final commit contains all selected sources; no branch-only source is required.

The headline sources are `evidence/clean-20261126/lean/OneSpendFinal.lean` (`privacy_one_spend_final`) and `evidence/clean-20261126/lean/OneSpendBound.lean` (`privacy_one_spend_100`), each compiled at `70dfb2fa4d9`. Their standalone import audit is `evidence/clean-20261126/lean/OneSpendAudit.lean`, compiled at `8e3448ea38a`. The root and object order above apply to all three. The committed source hashes of these files remain unchanged after those runs.

This is a focused composition record using previously compiled dependencies. No complete dependency replay, runtime suite, artifact rebuild or unchanged regression was run. No source under programs/ or existing Lean source changed. The source closure and focused compiles do not establish all remaining implementation premises or the release security target.
