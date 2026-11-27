Every Lean invocation used the committed host_target.py, admitted by turn.sh and run under systemd with MemoryHigh=5G, MemoryMax=6G and MemorySwapMax=0. The runner checks 62 GiB free space before and after admission. It uses the pinned Lean 4.36.0-rc2 environment and invokes:

```text
systemd-run --user --scope --expand-environment=no -p MemoryHigh=5G -p MemoryMax=6G -p MemorySwapMax=0 /usr/bin/time -f '%e\t%M\t%W' -o $RECEIPT/time timeout -k 5s 600s lake env env LEAN_PATH=$OBJECT_ORDER lean --root=$T/evidence/qpcorollary-20261127/lean -j1 -M5000 -DElab.async=false -o $W/objects/MODULE.olean $T/evidence/qpcorollary-20261127/lean/MODULE.lean
```

The host lane W is project-offloads/qpcorollary-20261127. Source archives are deployed under W/REV/tree (T). Source archive deployment labels pass004 and binding01 resolve to 5fae2588c8c and c0871fa6583 respectively. collect.py resolves these labels, checks every receipt hash against the committed source and checks successful source hashes against the current sources. Raw host logs, admission output, timings and launcher output stay on the host. LEDGER.tsv is the combined short ledger, including the interrupted independent worker's j002 failed compile. j001 denotes interrupted source transfers, with no compiler invocation or accepted receipt. Its label was never reused for a completed job. Source transfers thereafter were small gzip-compressed committed evidence exports; dependencies were referenced as objects, never copied as caches.

The object path order, relative to W, is:

```text
objects
../clean-20261126/objects
../guardcarry-20261126/objects
../p4carry-20261126-b/objects
../epschk66-20261126/objects
../rootswitch/objects-emission
../rootswitch/objects
../codex-pv-unify-20261125/objects
../codex-pv-unify-cert-20261125/objects
../future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean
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

Unavailable optional package directories are omitted. This adds the clean/self-check prerequisites to the guardcarry reference order; the rootswitch, unified, package and pinned Aeneas order is unchanged. The root list is QPCModel, QPCBinding, QPCNative, QPCCorollary, QPCConverseCore and QPCAudit. The six source files are under this evidence directory's lean directory. The five added-module manifest rows give each source commit and SHA-256; QPCAudit is recorded separately in the ledger and audit table. All use the same object order above. The headline privacy theorem compiled at 546a9d7916c, and the standalone audit at f9b2cbdbcd9. No subsequent Lean source changed.

CLOSURE-QPC-66.tsv records the single selected committed source binding for every project module in the import closure. closure.py uses the published selection table to resolve the inherited duplicate codec names and checks missing sources without editing or copying any selected module. Rebuild by archiving the final commit, staging each source exactly once under its module name according to that closure table, and compiling in table order with the pinned external libraries. Focused builds reused the published dependency receipts and objects; no complete dependency rebuild or unchanged regression is claimed. No Rust gate, native_decide, generated arithmetic certificate or frozen artifact rebuild was needed for the symbolic transport.
