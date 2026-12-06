This is the build record of an earlier pass. The finished result, the privacy theorem's conditions verified on a real payment, is recorded in FOR-THE-LANDING-LEAD.md in this directory.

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

Continuation round 3 current headlines (the same single evidence lean root
and EXACT unchanged LEAN_PATH/object order already recorded above; all paths
below are relative to this evidence directory):

- lean/SatEighteen.lean: PTOP.Satisfier.Payment.real_payment_eighteen; source commit fefa76b7f5cde4b6dc8660d0f9407b0c1f2626b0; receipt j113; source SHA-256 f4075613a9c6d90d6ecd8ba314c0434094d08628db907cadb2faf628e051fbd9.
- lean/SatPaymentHelper.lean: PTOP.Satisfier.CopyReadback.helper_balance; source commit fbb6465ebc91b4b2e3107b3af74ec3b763bff62a; receipt j109; source SHA-256 f3d7e705b38b67c6e11f700cf1e5e9e4fc7e92acda18045977481207796498cb.
- lean/SatPaymentReadback.lean: Payment.rowIndex_physical, pre_read and checked_offset; source commit 9a3ec9f2377534d5f909841acf5dbf74cfdcbc8c; receipt j088; source SHA-256 569254fcffaaf0d096276672040dee88a7ee98bc4b2c857b0926fc289501a6f1.
- lean/SatPaymentPole.lean: PTOP.Satisfier.Pole.payment_row_pole; source commit ebeef36dca4c9d412354fa7e570edd9945e07825; receipt j112; source SHA-256 f8ff2bc4ce5b61bada0e39fe0cd1927c63e6eb78e8c23b92acc016c2d613258c.
- lean/SatModelPole.lean: Pole.tagRow44 and actual_row_residual; source commit 84962854447111df6626d22d8344af51137636a0; receipt j110; source SHA-256 7735ba10fbdf58acaa7b549a6e000071343c44242c1106990f10461da087c973.
- lean/SatReadbackCore.lean: Readback.skip_block, read_block and balance_correct; source commit 89cab19ce7062f56f272601ab9c6565d814c22af; receipt j089; source SHA-256 b4084ad431efb6d0b0cce53bf966509c455e3d987312d57a2ea5b94578399cff.

The #print axioms in SatEighteen is the current eighteen-premise audit. It
lists three logical axioms plus the ten inherited library constants enumerated
in SATISFIER-RESULT.md. Helper balance, field injection and the concrete model
pole row list only the three logical axioms. No unchanged standalone audit
was rerun. The requested inhabitant and two remaining exact target joins are
still open. A model-row pole residual is not reported as the complete target's
false-hypothesis witness.

All sixty current modules have byte-matching successful receipts. The selected
source closure resolves every module exactly once. SatPaymentData is now pure
Nat data with a minimal Mathlib import; its exported values are unchanged. The
optimized generator permanently emits bounded-block read certificates, keeping
long suffixes out of the field-read leaf proofs. Rust r026/r027 records that
export and its manifest check. The original native proof and unchanged source
crates, programs, emitted modules, predecessor objects and runtime suites were
reused without mutation or replay. All compiler jobs finished. The remaining
budget is nine actual Lean invocations, with next label j114. The final
changed-module manifest replay remains deferred pending a completed inhabitant
or a compiled counterexample to one complete requested hypothesis.

Continuation round 4 current headlines (same single evidence lean root and
EXACT unchanged LEAN_PATH/object order above; paths relative to this evidence
directory):

- lean/SatNativePowers.lean: NativePole.wrap_add_bounded and pattern_power_table; source commit ac48ffd154e01b46fb2da0d72574c396aaeebad8; receipt j115; source SHA-256 5ea65332564428075306e5cb46e513fdc8445991031c0bd47c13592f46c0f616.
- lean/SatNativePole.lean: NativePole.pattern_eval, copy_fold_match, native_row44 and native_residual44; source commit 3b016302117921747fa275eb1943f51fbb3d07f9; receipt j117; source SHA-256 a17b2ffbed34113a6faa035caf4eb8f2797cd23818a25116a422d84419cd041e.
- lean/SatCubeCore.lean: CubeCore.cube_select, exists_nonzero_at_nodes, theta_degree, theta_leading and theta_eval; source commit 93d70c26534fa7c4332d4a68f5ce7219d0a67833; receipt j119; source SHA-256 10e10ebaf55a87e5b1cc3d71b7d03bd844494aa80f8ee0947812fed24a8233ff.
- lean/SatTerminalPole.lean: NativePole.native_coefficient44, equality44, terminal44_eval and terminal44_nonzero; source commit 8451dab9b13f077462e556e5d6461c3949d990aa; receipt j121; source SHA-256 6efdaf6cb3934489108aec280d419482af97e7bd3120184ba72b80494dedc6be.

The native pattern/fold/residual and generic cube/root/degree lemmas have only
propext, Classical.choice and Quot.sound. The exact terminal theta polynomial
and its conditional nonzero application additionally list only the inherited
core.num.U16.count_ones and core.num.U16.trailing_zeros. No authored axiom or
sorryAx occurs in a successful result. The eighteen-premise headline and its
ten inherited opaque constants are unchanged and were not recompiled.

The exact native active44 remains in the leading coefficient. Its nonzero
law is a premise of terminal44_nonzero, not an instantiated contract. This
conditional theorem is not a false witness for material_cube_added. The
unchanged specific public-input theorem is still Payment.public_input_specific.
No requested hypothesis is newly counted. All 119 actual compiles are recorded;
1 remains, next label j122. All 64 modules have matching successful
receipts. No job is pending, and no unchanged replay or runtime suite ran.

Continuation round 5 current headlines (NEW allocation 80, after the accepted
119-compilation state). Every file below uses the SAME single evidence lean
root and EXACT LEAN_PATH/object order recorded above. These are focused
compiles, not a complete release replay. No selected source was changed.

- lean/SatTerminalCube.lean: NativePole.terminal_cube; j124; source b9f0886eaef15c3497ff9f41cc55e7e27e7d2c45; exit 0; wall 7.76 s; peak RSS 4819836 KiB; swap 0; SHA-256 a75f5c2837d437225dec28a5ce74f506173e6e2e0a3d5ee79d01c7c5fadeaf7f.
- lean/SatCubeEquation.lean: CubeEquation.oracle_cube and row14_iff; j131; source 161280ab0e05c127530adc2a0a8ea6480aac71e8; exit 0; wall 4.13 s; peak RSS 3306888 KiB; swap 0; SHA-256 18d24dddea73b2a231561c0cd57769b1a6101d762b4819932b9a2e220a7cea5a.
- lean/SatSelectorBounded.lean: NativePole.active44_from_trailing; j130; source 4a301414d4bdc8c721f169b18a455960ab7a15f9; exit 0; wall 8.34 s; peak RSS 4749628 KiB; swap 0; SHA-256 75d0fba54d7ada23511c2c9f299d510ac1f5108ae7e649d65d0fab86951eeac1.
- lean/SatPoleMaterial.lean: NativePole.material_cube_false_if_active; j132; source 161280ab0e05c127530adc2a0a8ea6480aac71e8; exit 0; wall 14.54 s; peak RSS 4901284 KiB; swap 0; SHA-256 2a072f6f8176336c71207b94246fe1e6db6e8f6ec375c0005bcfacd0015e64f4.
- lean/SatMaterialDecision.lean: NativePole.material_cube_incompatible_with_trailing; j133; source c759faef539d95728d1031dc2aca656f443ce51f; exit 0; wall 6.21 s; peak RSS 4730944 KiB; swap 0; SHA-256 9d628d47419ac7bdc2631c7b733ddd88a69befac63bc74e80d1150fbbbe7fea2.
- lean/SatMaterialClear.lean: NativePole.pole_material_not_clear; j134; source 28a80d5fd764065c087fb1c7053f98a3fcd118b8; exit 0; wall 6.67 s; peak RSS 4736792 KiB; swap 0; SHA-256 7df558711e9c6e0a387ba59ace244a8194666425aaeb64e43fc7a18237db13eb.

SatSelectorBounded strengthens the symbolic mask and active-selector lemmas
from CompilerRowInactive26b/c by replacing their pointer-width premise with
the core lower bound. It retains the exact native trailing-zero contract.
This adds no second module binding or copy of an existing selected module.
SatMaterialDecision's conclusion is incompatibility of the all-material
condition with that explicit contract. It is not an unconditional false
witness. The proposed clearance correction is stated only.

All successful new-source hashes match the manifest. The headline audits
are in their compiled source modules. Generic cube cancellation and pole
clearance use only logical axioms. The native conflict additionally retains
the original count_ones and trailing_zeros function constants. No new axiom
or sorry is accepted. No unchanged inherited replay was repeated.
