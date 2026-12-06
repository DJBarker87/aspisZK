Closure 1,968 (1,726 selected / 242 carried); compiled 242 / failed 0 / blocked 0; repairs i/ii/iii/iv 0/0/0/0; needs-ruling 0; root audits 18/18, all [propext, Classical.choice, Quot.sound]; headers changed 0; manifest 242 rows, closed yes; compiles used 243; peak RSS 4,789,260 KiB; swap 0; tip is this report commit.

The selected-copy import walk starts at the requested instance, issued bridges, public derivations, finding and same-record candidate inputs. CLOSURE.tsv records all source bindings and imports; CARRY.tsv records the 242 carried sources and their source revision and SHA-256; ORDER.tsv records their dependency order. UNRESOLVED.tsv and NEEDS-RULING.tsv are empty. NOT-CARRIED.tsv lists 1,196 source-branch additions outside this source-path closure, including the unfinished rank section files. No selected manifest source was edited. The copied source bytes have no changes to non-import bodies: HEADERS.tsv compares each with 9148bce9487. REPAIRS.tsv is empty.

All 242 modules in CARRY.tsv compiled in order at source revision ec7a9953bc2226a584b41c9a669e278e05b8f34a, without failure or blocked dependent module; STATUS.tsv and LEDGER.tsv record the walk. AUDIT-66.tsv records #check and #print axioms for all 18 roots in ROOTS.tsv, including candidateIssued, the five-public-hypotheses conjunction, NonDegenerate, padding, gamma and both interpolation charts. The audit input was compiled at f35fff44da0, exit 0. The initial audit table parser missed declarations with explicit parameters; collect_audit.py recovered all 18 from the same successful run, without a repeat compile. Lean's displayed #check output retains its usual abbreviated terms.

The individual invocation in the committed runner is `lake env env LEAN_PATH=<ordered objects> lean --root=<run source> -j1 -M5000 -DElab.async=false -o <object> <source>`, under `turn.sh` and a systemd scope with MemoryHigh=5G, MemoryMax=6G and MemorySwapMax=0, after the 62 GiB free-space check. LEDGER.tsv records the exact target, exit status, wall seconds, peak RSS, swap, source revision and source SHA-256 per invocation. The peak is an individual invocation peak. The object search order is fresh lane objects; rootswitch emission objects; rootswitch layout objects; unified base objects; unified certificate objects; package objects in Cli, batteries, Qq, aesop, proofwidgets, importGraph, LeanSearchClient, plausible and mathlib order; pinned Aeneas objects. Lake supplies toolchain roots. Audit uses the same order.

MANIFEST-ADD-GUARD-66.tsv and ORDER-ADD-GUARD-66.tsv contain exactly the 242 compiled carried modules. The committed finalize.py checked source hashes, the carry/manifest set, every selected-plus-carried closure edge and carried dependency order; IMPORT-CHECK.tsv has zero rows. Source bindings in the manifest point to the compile source revision. The audit input is evidence only, not a member of the requested module closure.

The headline roots and source files are mapped in ROOTS.tsv. Their sources and all selected dependencies are present at bea5ed370c8; the root list for the independent checker is GuardModelInstance, GuardModelIssuedBridges, GuardModelIssuedTrace, GuardModelPublicTrace, GuardModelPublicLayoutAudit, GuardModelNonVacuityCandidate, GuardModelNonVacuityPadding, GuardModelNonVacuityPublic and GuardModelNonVacuityCharts. The same object path order above applies to all. The source-closure checker was run on that revision and these nine source files; its generic path traversal does not implement the selected-binding rule:

```text
commit bea5ed370c8: roots 9, closure modules found 2036
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 2
    BinMerkle32Path x 2
    BinMerkleNodeCodec x 2
```

Exit 3 reflects those two inherited duplicate names; the selection manifests fix their bindings in the mechanical walk. The report-only commit following this check changes no source or binding. The carried instance retains NodeEmbedding, Geometry, GeometryBase, Embedding and LastInactive as displayed public hypotheses. The counterexample concerns derivation of NodeEmbedding from the named layout hypotheses; it is not a counterexample to the guard-sufficiency theorem. The same-record candidate's public facts do not establish the outstanding guard rank certificates. No Rust or native correspondence, callback identification, execution transport or output-law result is supplied here. No runtime suite or unchanged full regression was run. The target is not established.

CHAIN: DONE
