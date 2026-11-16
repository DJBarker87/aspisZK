Status: target not yet established. Nothing here is a proof.

Lane X19-PKG, 16 November 2026, for lead zk-73. Branch `aspis/x19-pkg-20261116`.

The requested external packaging is scripted and its byte, inventory and sharing gates pass, but **installation is blocked**. The packaged verifier and Pool each compile alone. Their joint import still fails because the unchanged principal `Types.lean` modules generate additional duplicate global discriminant instances. No joint environment or joint axioms audit was obtained. Do not install this as a successful packaging step.

The authoritative native attempt is `X19-final-01` (exit 1, wall 2:22.76, maximum RSS 3,391,644 KiB, cgroup peak 2,286,784,512 bytes, swaps 0). Its scripts were sealed in `W/x19/scripts-final01`; the before/after script hashes agree. Its two namespace builds and two packaged builds all compiled with exit 0. The independent missing-name native plant exited 1 as intended. The real joint smoke exited 1:

```text
import AspisX2.Types failed, environment already contains 'instDiscriminantPoolV1PairForestTerminalStatementV1Isize' from AspisX1.Types
```

See [the loader output](native-final01/native/JointSmoke.log), [module exits](native-final01/native/exits.tsv), [native plant](native-final01/native/NativePlant.log), and [receipts](receipts-summary.tsv). The final native source manifest on the host, `W/x19/final01/final.sha256`, hashes to `b68b9244ea3d107d6f6daa3f72011b8bf25407ef986996537c6b5c12d4d0e685`.

An independent inventory of each raw Types environment finds 16 overlapping generated global instance names, with different program types. These are **inventory findings**, not 16 individually tested loader failures. [types-global-overlap.tsv](observations/types-global-overlap.tsv) gives both full-name types. For the loader's first collision they are:

```text
Aeneas.Std.Discriminant
  AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1
  Aeneas.Std.Isize
Aeneas.Std.Discriminant
  AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1
  Aeneas.Std.Isize
```

The unchanged verifier Types source has the inductive and `@[discriminant isize, ...]` at lines 1551–1553; Pool at 515–517. The pinned library's `Aeneas/Data/Discriminant.lean:132` generates an anonymous public instance; its attribute handler elaborates it with `liftCommandElabM` at line 184. [The source excerpt and hash](observations/discriminant-source.txt) are inspection evidence, not a patched library or a new compilation. Moving the external templates cannot rename these declarations. A lead decision permitting a change beyond external packaging is needed before joint import can succeed. No workaround was attempted.

Rule 2 was checked before building the packaging implementation. `X19-rule2-01` passed, and the sealed `X19-final-01` repeats it. The precursor copies the raw Pubkey type and `new_from_array` function into each namespace, checks their unchanged short names there, then imports both precursors and inspects the actual Aeneas attribute extensions. Both Rust names remain registered to both distinct full Lean names. Full unchanged Types and Funs modules also compile under each namespaced external environment, with zero errors. [JointProbe.log](rule2-final01/JointProbe.log), [exits.tsv](rule2-final01/exits.tsv), and the [probe sources](observations/rule2/src/JointProbe.lean) record this. This limited joint precursor does not establish that the complete programs can coexist.

The final packaging record is `W/x19/final03`, produced by `X19-package-03` (exit 0). This exit means that the **blocked report** and packaging gates were generated successfully; it does not mean native joint import passed. Its 12 Lean source files, including the smoke and native plant, equal the corresponding `final01` files byte for byte; [native-source-reuse.sha256](packaged/native-source-reuse.sha256) records them. No unchanged native build was repeated for later provenance/table corrections. The final03 manifest, `final.sha256`, hashes to `c3ffae497fa7664227e453f4095c7570e6b7e65693940b971e25d95bee31686e`.

The six declarations placed in shared modules are:

| Name | Crate/version | Trust row in **both** maps |
|---|---|---|
| `solana_hash.Hash` | solana-hash 2.3.0 | SdkTypeModels (HM-A) |
| `solana_pubkey.Pubkey` | solana-pubkey 2.4.0 | SdkTypeModels (HM-A) |
| `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq` | solana-pubkey 2.4.0 | SdkTypeModels (HM-A) |
| `solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref` | solana-pubkey 2.4.0 | SdkTypeModels (HM-A) |
| `solana_sdk_ids.bpf_loader_upgradeable.id` | solana-sdk-ids 2.2.1 | SdkConstant |
| `solana_sha256_hasher.hashv` | solana-sha256-hasher 2.3.0 | RuntimeSha256Value |

Each has equal full-name printed types **and** equal serialized elaborated expressions in the two separate raw environments; no program constants in its type; matching versioned Source provenance and all four host/SBF resolves; equal trust rows; and only shared/library type dependencies. An additional conservative requirement is identical whole declaration blocks. The SDK id's Source carries both the solana-pubkey 2.4.0 macro definition and solana-sdk-ids 2.2.1 invocation; both crates/versions are checked in both builds. These criteria establish the script's selection on these inputs, not a source semantics theorem.

The shared declarations keep their original global names. `AspisShared.TypesExternal` and `AspisShared.FunsExternal` are **module** names, not a new declaration namespace. All remaining raw external declarations are wrapped in their program namespace. This lets unchanged principal modules resolve shared globals and program-specific names without aliases. The shared module hashes are:

```text
f2dca554fe93ffdcda8a65dde7a79563c0d38e50ab795d40f015662fa001c6d0  AspisShared/TypesExternal.lean
352ccc0ac8c8cad4cc5262728e846fb003df3e226182e0534f1c6e977830cd16  AspisShared/FunsExternal.lean
```

[shared-names.tsv](shared-names.tsv) records all 93 distinct raw external names (45 verifier + 74 Pool − 26 overlap), the considered elaboration auxiliary, and the 16 additional overlapping Types instances: 110 rows. Both trust rows, including absent rows for one-program items, are explicit. For the 20 refused colliding externals:

- Thirteen lack a version in their `/rustc/` Source path: `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from`, `Shared0Slice.Insts.CoreCmpPartialEqArray.eq`, `Slice.Insts.CoreCmpPartialEqArray.eq`, `Slice.Insts.CoreCmpPartialEqArray.ne`, `alloc.rc.Rc`, `alloc.vec.Vec.into_boxed_slice`, `core.array.Array.map`, `core.cell.Ref`, `core.cell.Ref.Insts.CoreOpsDerefDeref.deref`, `core.cell.RefCell`, `core.option.Option.Insts.CoreCmpPartialEqOption.eq`, `core.str.converts.from_utf8`, `core.str.error.Utf8Error`. The script does not infer a Source version from the compiler pin.
- Four have different elaborated types: `solana_account_info.AccountInfo.try_borrow_data`, `solana_clock.Clock.Insts.Solana_sysvarSysvar.get`, `solana_pubkey.Pubkey.create_program_address`, `solana_pubkey.Pubkey.create_with_seed`. The latter two mention different emitted PubkeyError types. The first explicitly mentions each program's AccountInfo.
- Three mention `solana_hash.Hash.to_bytes._proof_1`, an emission-local elaboration auxiliary rather than a shared/library constant: `solana_hash.Hash.to_bytes`, `solana_pubkey.Pubkey.new_from_array`, `solana_pubkey.Pubkey.to_bytes`. Identical printed types and identical auxiliary names do not satisfy dependency rule 3(d). The auxiliary has no external Source/version or trust row and is refused as a candidate.

All one-program externals remain namespaced because there is no second counterpart. The 16 generated Types instances mention program types and are outside external packaging scope; they are recorded as blockers, not moved or merged.

[Gate and plant outputs](packaged/gates-plants.txt) record plants **before** real gate passes:

| Gate | Plant | Real emission |
|---|---|---|
| G-raw | One character in a shared declaration block changed: reconstruction fails | Byte reconstruction passes |
| G-union | `core.cell.RefCell` dropped: inventory fails | Exact raw name sets and both externals.tsv covered |
| G-type | Full-name elaborated type audit record changed: selection gate fires | Rule 3 recomputed from separate environment records passes |
| G-funs | First byte of verifier Funs copy changed: hash gate fires | All four fixed hashes pass |
| Native | Independent missing-constant module rejected | Both standalone programs pass; joint import fails |
| Axioms | Not run | Not run: joint environment unavailable |

Plant (i) additionally changes one character in the Pool's shared-candidate declaration comment and the candidate is refused by the conservative byte criterion. Plant (ii) checks the real differing AccountInfo types and refusal. The G-type plant corrupts a serialized elaboration record; it is a gate fixture, not a new Lean elaboration. No successful joint `#print axioms`, or one-name joint shared axiom result, is claimed. The intended targets and the dormant axioms gate remain reviewable in the scripts and smoke source.

`package.py` splits complete declaration blocks and rejects unsupported block shapes. It lists the only allowed added import/wrapper lines exactly in [allowed-lines.json](packaged/allowed-lines.json). G-raw removes exactly those additions, reads the actual packaged/shared blocks, restores the raw declaration order, and compares reconstructed UTF-8 bytes with the raw template bytes. G-union separately checks set equality, duplicates and externals.tsv. G-type uses full-name elaborated types, expression serialization and constant/module dependencies, not textual signature similarity. The separate audit imports each program's recorded raw native environment, verifies its native source copies against raw, and hashes the objects before and after the audit; it reuses the pinned library cache. [input-cache.sha256](observations/dump/input-cache.sha256) records the exact cached objects. These are tool/cache assumptions, not discharged compiler-trust obligations.

The pin is `3df10bfced17a0b4a4ef65c638c03291e0d46cc5`. [inputs.json](packaged/inputs.json) records raw templates, principal modules, trust maps, resolves, audit sources and outputs by full SHA-256. The maps were checked against these full hashes before use:

```text
0c712150618d55ab2944672f4b28da3771655585dd1cf754015cd7a5bdd1a6d3  verifier map
449a328fb9a21fd6b33339b6ac70550a67e617deded48b35c9b91901a0993e3a  Pool map
```

The four unchanged raw/principal hashes are:

```text
7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3  verifier Funs.lean
83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40  verifier Types.lean
af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13  Pool Funs.lean
dee7b939cd6ed0ec5afca935596b143f04f25db75cc5cbed78796c34aef68d35  Pool Types.lean
```

The latest scripts are in [scripts/](scripts/); [observations/scripts-final01/](observations/scripts-final01/) preserves the sealed native-attempt revision. `run_inside.sh` is the full driver and must run through the slot wrapper, for example with a fresh output and attempt:

```bash
W=$HOME/project-offloads/future-version-20261111
bash "$W/fv_slot.sh" X19-REVIEW-new 9000 \
  bash "$W/x19/scripts-final03/run_inside.sh" "$W" "$W/x19/review-new"
```

The driver first repeats rule 2, then separately audits raw types, packages and plants, compiles standalone modules, fires the native plant, and tries joint import. It exits nonzero at the present blocker. `review_blocked.py` produces a metadata revision using audited raw types and exact source comparison to an existing native attempt; it reports blocked status explicitly. Neither script installs anything. The paths intentionally pin this lane's host, inputs and output area; generalising for a driver installation is not credited here.

There were eight slot attempts total, below the limit of fourteen, all capped at the default 8 GiB with no swap. [receipts-summary.tsv](receipts-summary.tsv) records each command, exit, wall time, both peak measures, swaps and input hash record. Early failures are retained: type-01 used an invalid printer option; type-02 missed a multiline `axiom` declaration; type-03 corrected that inventory. Native-01 was exploratory and stopped at a joint-import error inside its original plant; it is superseded by the sealed native plant and real joint smoke in final-01. Later metadata-only runs correct macro invocation provenance and record the additional generated collisions without changing Lean sources. A zero exit on those reporting runs is not a native pass.

No raw emission, aspis-next worktree, Rust source, Charon/Aeneas code, library, driver gate, or W/x7/bin was changed. Host task writes are under W/x19, apart from the slot wrapper's own receipts. No wallet/key work, deployment, theorem, or proof was done. Installation remains blocked on the unchanged Types-generated globals and, consequently, the unavailable joint axioms audit. The lead must decide the permitted next scope; the current external-only rules do not provide a validated resolution.

[attempt-inputs/](attempt-inputs/) adds SHA-256 manifests for each attempt's retained source/input records. Early exploratory runs did not seal their script/cache inputs contemporaneously; their retained generated source hashes are supplied for diagnosis, and no independent object-freshness conclusion is drawn from those runs. Final-01's source/cache comparisons and sealed script checks are the authoritative replacement. The source and artifact snapshots in this directory inherit this record's status: target not yet established.

Local review checked Python syntax, Bash syntax, copied-source SHA-256 values and the decision-table copy. `git diff --cached --check` reports only two trailing blank-line warnings in the shared module snapshots: those blank lines come from the retained raw declaration blocks and are kept for byte reconstruction. No artifact was reformatted to silence that check.
