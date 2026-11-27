Current-format focused progress record. The requested inhabitant is not yet
compiled. The compiled public-input statement is
PTOP.Satisfier.Payment.public_input_specific in lean/SatPayment.lean, source
commit 2e581c665c1. The compiled five-premise progress statement is
PTOP.Satisfier.real_payment_five in lean/SatPartial.lean, source commit
1a6f0686e4a. The same source commit contains lean/SatAudit.lean. These roots
are relative to this evidence directory; LEDGER.tsv records full revisions
and SHA-256 values. The report commit changes none of these source bytes.

Lean runs through tools/run.sh and tools/host_target.py, with this command
inside turn.sh admission and disk guards:

```text
systemd-run --user --scope --expand-environment=no -p MemoryHigh=5G -p MemoryMax=6G -p MemorySwapMax=0 /usr/bin/time -f '%e\t%M\t%W' -o $RECEIPT/time timeout -k 5s 600s lake env env LEAN_PATH=$OBJECT_ORDER lean --root=$T/evidence/satisfier-20261127/lean -j1 -M5000 -DElab.async=false -o $W/objects/MODULE.olean $T/evidence/satisfier-20261127/lean/MODULE.lean
```

W is project-offloads/satisfier-20261127, and T is the committed source
archive under W/REV/tree. The lake working directory is the pinned Aeneas
Lean library. ELAN_TOOLCHAIN is leanprover/lean4:v4.36.0-rc2. The exact object
search order, relative to W, is:

```text
objects
../clean-20261126/objects
../p4carry-20261126-b/objects
../epschk66-20261126/objects
../rootswitch/objects-emission
../rootswitch/objects
../codex-pv-unify-20261125/objects
../codex-pv-unify-cert-20261125/objects
../future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean (if available)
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

Only this lane's object directory is writable. All predecessor objects are
used by reference, read-only. The selected source bindings and transitive
imports are in CLOSURE-SAT-66.tsv; MANIFEST-ADD-SAT-66.tsv lists the new modules
in dependency order. Sources are all in the recording commit. No source
under crates/, programs/, or any pre-existing Lean path was edited.

The Rust exporter is gen/, a small independent crate with workspace-crate
path dependencies. Source code for missing pinned Rust dependencies lives
under gen/vendor and is mapped to its original build path during deployment;
RUST-VENDOR.tsv records hashes and origin c88da9f6fbd. RUST-SOURCES.tsv records
all consumed workspace crate/refine sources. The selected four crates have
no diff from c88da9f6fbd; the fixture and prover/transport sources also have
no diff from 3f7ef8d44b9. The exporter has its own retained Cargo.lock.

Rust runs through tools/run_rust.sh and tools/host_rust.py. The fixed dependency
source workspace is RUST-DEPS-REV.txt, used without editing any selected
crate. Every later run checks those source hashes, then copies only the
current committed authored generator sources into that workspace. The target
directory W/rust-target is reused. It is not seeded from another lane.
The source paths and generator SHA in each receipt identify the actual
sources despite the fixed dependency-directory label.

```text
systemd-run --user --scope --expand-environment=no -p MemoryHigh=3G -p MemoryMax=4G -p MemorySwapMax=0 /usr/bin/time -f '%e\t%M\t%W' -o $RECEIPT/time timeout -k 5s 1800s cargo run --release --locked --offline -j 1 --manifest-path $GEN/Cargo.toml -- $EXPORT REV [--proof]
```

The first build allowed creation of the new independent lockfile; later
runs use --locked. RUSTUP_TOOLCHAIN is 1.94.1. The manifest-validation form
replaces the exporter arguments with --check $EXPORT. Every Lean/Rust job
checks free disk before and after turn.sh admission and refuses to start
below 62 GiB. Deployment/status/collection scopes are 1G/2G/zero swap.
Raw stdout/stderr, admission files, timing files and launcher logs remain
on the host. Only short sanitized receipts and actual certificate artifacts
are retained here.

No unchanged runtime suite, inherited manifest replay, SBF build or Aeneas
replay ran. This is a partial progress pass, so the final inhabited-theorem
manifest replay remains outstanding. The standalone audit checks the original
conditional target and the new progress lemmas once; it does not claim all
20 hypotheses at the native payment.

Continuation round 1 adds headline source lean/SatFourteen.lean
(PTOP.Satisfier.real_payment_fourteen), lean/SatNativeRecord.lean (Native.g
and seven exact public premises), and lean/SatSemanticData.lean (the concrete
semantic public and emitted terminal). LEDGER.tsv pins each successful source
revision/hash. Their root is the same evidence lean directory, with exactly
the unchanged object order above. The later continuation audit prints the
fourteen-premise theorem, specific input, semantic index/variant, actual
terminal, and conditional degree-core axioms. Every run remains focused;
there was no unchanged inherited replay or native proof regeneration.

Continuation round 2 current headlines (all paths relative to this evidence
directory, using the same single lean root and unchanged object order above):

- lean/SatSeventeen.lean: PTOP.Satisfier.Payment.real_payment_seventeen; source commit b8c5b955249308183ed977ade260554c743a801e; receipt j078.
- lean/SatPaymentDegree.lean: Payment.degree and Payment.material_degree; source commit 6d1c663c116ad124152c92c172b73ff59770c55c; receipt j074.
- lean/SatTupleData.lean: CopyCertificate.Payment.certificate_correct; source commit c09384b09cfbb7120e749bdba40ecedfdf02b944; receipt j060.
- lean/SatTreeData.lean: TreePayment.rows; source commit de2b29382a12cda9f158255a15ef028a0706d2e0; receipt j079.
- lean/SatRoundTwoAudit.lean: statement and axiom audit; source commit de2b29382a12cda9f158255a15ef028a0706d2e0; receipt j080.

Seventeen exact premises are now composed at one native call. The target
inhabitant, three C joins and final manifest replay remain open. The changed
optimized generator exports tuple-checker input, merged reads/quotients and
balanced row data, each after its manifest preflight. r018 and j075 never
invoked a compiler because their source archive was absent. No unchanged
proof or suite was regenerated. All current module hashes match successful
receipts; failed source attempts and their replacements are in ATTEMPTS.tsv.
