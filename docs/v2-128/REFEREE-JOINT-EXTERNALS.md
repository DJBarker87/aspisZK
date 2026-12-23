# Independent Referee Audit of `JOINT-EXTERNALS.md`

**Verdict: ACCEPT-WITH-FIXES.** We audited the merged `JOINT` commits (`ca5064dafc4`, `e203f853d15`, merged at `87d8c861c09`), [JOINT-EXTERNALS.md](JOINT-EXTERNALS.md), [pin5/joint_externals_pin5.py](pin5/joint_externals_pin5.py), [pin5/JointClientExternals.lean](pin5/JointClientExternals.lean), and the receipt artefacts under `docs/v2-128/joint-externals/` against [V2-PIN-5](V2-PIN-5.md) and the client pin `V2-PIN-5R5`. We wrote this report to `REFEREE-JOINT-EXTERNALS.md` rather than overwriting [REFEREE-JOINT.md](REFEREE-JOINT.md) because `REFEREE-JOINT.md` records the accepted referee audit of the separate B3 campaign in [JOINT.md](JOINT.md) and is linked from [JOINT2.md](JOINT2.md) and [REFEREE-JOINT2.md](REFEREE-JOINT2.md).

The unification achieves its core formal objective. Every generated `Types.lean` and `Funs.lean` file remains byte-identical to its pinned hash, every unified external matches on crate name, `Cargo.lock` version, source location, and Lean signature across the raw Aeneas templates, the generator script reproduces all 14 hashes in [joint-externals/externals.sha256](joint-externals/externals.sha256) byte-for-byte, `JointExternalAgreement24` and `JointSha256Agreement` are proved by `rfl` and removed from every active headline theorem, and the `#print axioms` audit confirms the 84-to-74 drop with zero new axioms and zero `sorryAx`, `ofReduceBool`, or `trustCompiler`. We return ACCEPT-WITH-FIXES for four concrete housekeeping items listed in Section 7: leftover `agree*` fields in `compose6/Realisability.lean`, a `40` versus `39` docstring typo in `pin5/joint_externals_pin5.py`, an unrecorded `wasm_js` backend note for `getrandom-0.3.4` alongside the `V2-PIN-5R5` versus `V2-PIN-5R7` pin clarification, and the deferred downstream recompilations (`compose6`, `coupling10`, `compose/{Compose,NonVacuity}`, and `clientproof5`/`wrap3`).

Target not yet established for the overall Aspis V2 objective of more than 128 bits of classical security without grinding, together with proof verification and pool settlement in one Solana transaction within 1,300,000 compute units after proof staging. The remaining obligations outside external unification are discharging `E.Coupling` from the compiled Rust prover (including the open client-trace and worker obligations in [CLIENTPROOF5.md](CLIENTPROOF5.md)), proving equivalence between the compiled SBF binaries (`72256713`, `48502802`) and their Aeneas Lean translations (`323ccaad`, `5b6689ea`), establishing a worst-case analytical compute-unit bound alongside the measured LiteSVM runs, and deciding the syscall-level contract at `ASQ2` `invoke_for_return_data_v1`.

## 1. Scope of changed files and pin integrity

Before beginning the audit, `bash docs/v2-128/pin_check5.sh .` exited `0` with 38 passed and 0 failed (**measured**). Checking `git show --name-status ca5064dafc4 e203f853d15` confirms that every changed or added path lies strictly inside `docs/v2-128/`; no on-chain Rust code, release implementation, or pinned `pin5/pin5-lean.sha256` entry was modified (**measured**).

Against the raw Aeneas emissions on `BUILD_HOST`, we recomputed the SHA-256 digests of all four generated translations (**measured**).

| Translation | Pin | `Types.lean` | `Funs.lean` | Status in `JOINT` |
|---|---|---|---|---|
| `AspisV2` | `V2-PIN-5` | `7db8c821...` | `323ccaad...` | Untouched, byte-identical |
| `AspisV2Pool` | `V2-PIN-5` | `7521fd84...` | `5b6689ea...` | `Types`/`Funs` byte-identical; `*External.lean` and `JointAliases.lean` generated |
| `AspisV2Prover` | `V2-PIN-5` | `00040b7f...` | `6dd16b61...` | Untouched, byte-identical |
| `AspisV2Client` | `V2-PIN-5R5` | `c599b506...` | `dd53cea7...` | `Types`/`Funs` byte-identical; `*External.lean` generated |

We note one pin distinction for the record. The `AspisV2Client` translation (`dd53cea7`) targeted by `pin5/joint_externals_pin5.py` belongs to `V2-PIN-5R5` (`docs/v2-128/xclient/raw.sha256`), whereas `V2-PIN-5R7` introduced the separate client-only browser entry-path emission `AspisV2Wrap3` (`47d9ad19`, `docs/v2-128/wrap3/raw/AspisV2Wrap3/`). The `JOINT` commits did not touch `AspisV2Wrap3`, and inspection of `docs/v2-128/wrap3/AspisV2Wrap3/{TypesExternal,FunsExternal}.lean` confirms that `AspisV2Wrap3` already forwards its shared externals directly to pinned `AspisV2` and `AspisV2Prover` without introducing duplicated axioms.

## 2. Cross-crate identity and `Cargo.lock` verification

We parsed every `axiom` block (doc comment, Charon `Source:` line, and normalised Lean signature) across all four raw `TypesExternal_Template.lean` and `FunsExternal_Template.lean` files on `BUILD_HOST` (**measured**). Across the four crates there are exactly 12 distinct overlapping types and 58 distinct overlapping functions, confirming the counts reported in [JOINT-EXTERNALS.md](JOINT-EXTERNALS.md). Every overlapping pair matches verbatim on doc comment, source file path, line range, and Lean signature, with zero mismatches:

- Pool versus verifier: 6 of 6 types and 17 of 17 functions match identically (10 unified via `AspisV2.FunsExternal`, 3 concrete stdlib definitions, and 4 kept scoped in `AspisV2Pool` because their signatures mention crate-local `AccountInfo`, `Clock`, `ProgramError`, or `PubkeyError`).
- Pool versus prover: 1 of 1 type (`MaybeUninit`) and 4 of 4 functions match identically (2 unified: `BoxArray...try_from` and `alloc.vec.Vec.into_boxed_slice`; 2 concrete stdlib definitions).
- Client versus verifier: 2 of 2 types (`TryReserveError`, `IntoIter`) and 11 of 11 functions match identically.
- Client versus prover: 5 of 5 types (`TryReserveError`, `BTreeSet`, `MaybeUninit`, `getrandom.error.Error`, `zeroize.Zeroizing`) and 41 of 41 functions match identically.

We audited the pinned `Cargo.lock` files for the verifier/Pool tree, the prover tree, and the client workspace/browser crates (**measured**). The verifier and Pool share one workspace `Cargo.lock` containing single versions of every unified Solana crate: `solana-hash 2.3.0`, `solana-program 2.3.0`, `solana-pubkey 2.4.0`, `solana-sdk-ids 2.2.1`, `solana-sha256-hasher 2.3.0`, `solana-account-info 2.3.0`, and `solana-clock 2.2.3`. The prover and client trees both carry `zeroize 1.8.1`, `getrandom 0.3.4`, `aspis-prover 0.1.0`, and `aspis-r1-cost-probe 0.1.0`, and the local Rust files `crates/aspis-prover/src/lib.rs` (`b80bf695b953f653`), `crates/aspis-prover/src/state_only_hiding.rs` (`5e8e1268ccb7ff57`), and `crates/aspis-r1-cost-probe/src/speed_kernels.rs` (`a88729ae8eb1c308`) are byte-identical between the prover and client trees. The client `Cargo.lock` also contains additional major versions of `getrandom` (`0.1.16`, `0.2.17`, `0.4.3`), `solana-hash` (`4.4.0`), `solana-pubkey` (`3.0.0`, `4.2.1`), `solana-sdk-ids` (`3.0.0`), and `solana-sha256-hasher` (`3.1.0`) pulled by other workspace dependencies, yet Charon's `Source:` lines confirm that every unified declaration resolves strictly to the single shared version listed above.

We also checked the four crate-local trait records and enum wrapped by the eight forwarding definitions in `pin5/joint_externals_pin5.py` (`CLIENT_ZEROIZE_AND_ATOMIC_WRAPPERS`): `core.sync.atomic.Ordering`, `zeroize.Zeroize`, `zeroize.DefaultIsZeroes`, and `core.alloc.AllocatorClone`. All four match constructor-for-constructor and field-for-field between `AspisV2Prover/Types.lean` and `AspisV2Client/Types.lean`, so the forwarding definitions preserve exact structure and eta-reduce cleanly (**proved**).

One target-dependent backend difference merits explicit documentation. In `v2-browser-wallet/Cargo.toml`, the `wasm32` target enables `getrandom = { version = "=0.3.4", features = ["wasm_js"] }`, whereas the native prover uses the OS backend of the same crate version `0.3.4`. Identifying both under the abstract `getrandom.fill` contract is faithful at the specification level because both model fresh cryptographic randomness, though their runtime implementations differ across native and browser targets.

## 3. Reproducibility of the committed recipe

We uploaded the committed scripts and Lean sources from this worktree into an isolated scratch directory on `BUILD_HOST` and executed `pin5/joint_externals_pin5.py` (generation plus `--check`) for all three modes (`pool-verifier`, `pool-verifier-prover`, and `client`) against the pinned raw templates (**measured**). All 14 entries in [joint-externals/externals.sha256](joint-externals/externals.sha256) passed `sha256sum -c -` byte-for-byte. We also ran `docs/v2-128/funds10/prepare.py` from scratch against the raw Pool and verifier directories; it exited `0` and emitted the exact `pool-verifier` SHA-256 digests (`0a3d594f...`, `17812a0e...`, `9aefb793...`, `7521fd84...`, `5b6689ea...`).

One minor docstring discrepancy appears at `docs/v2-128/pin5/joint_externals_pin5.py:31`: the comment says `all 40 identical-crate functions`, whereas the code asserts `6 + 25 + 8 = 39` (matching [JOINT-EXTERNALS.md](JOINT-EXTERNALS.md) line 22).

## 4. Audit of theorem statements and remaining premises

We read the full declarations of the headline theorems and searched active Lean directories (`funds10`, `funds11`, `funds12`, `compose`, `compose4`, `compose5`, `compose6`, `coupling10`, `wrap3`, and `pin5`) for `JointExternalAgreement24` and `JointSha256Agreement`.

Both `JointSha256Agreement` (`f10/Adapter.lean`) and `JointExternalAgreement24` (`funds10/Joint.lean`) are now proved unconditionally by `rfl` on every field (**proved**), and both have been removed as premises or structure fields from:

- `V2.Funds5P.Pin5VerifierCpi.pin5_cross_crate_binding_24_eq`,
- `V2.Funds10.cross_crate_binding_24_eq`, `acceptedW24_joint_binding`, and `funds_pin5_w24_joint`,
- `V2.Compose.Security.Runtime`, `V2.Compose.compose_of_serial`, and `V2.Compose.compose_of_refinements`,
- `V2.Compose.Step3.joint` (`compose4/Joint.lean`),
- `V2.Compose.Step3.Capture.jointWithdrawal` (`compose5/Withdrawal.lean`) and `compose5/Joint.lean`,
- `V2.Compose.Step3.Capture.jointWithdrawalClosed` (`compose6/Withdrawal.lean`) and `remainingProved` (`compose6/RegistryAuth.lean`),
- `V2.Funds11.PhysicalRuntime`, `v2_theoremA5_pin5`, `v2_theoremB6_pin5`, and `v2_theoremB6_pin5_of_opening`,
- `V2.Funds12.PhysicalRuntimeOn`, `VisibleRuntimeOn`, `v2_theoremA5_pin5`, `v2_theoremA5_pin5_of_physical`, `v2_theoremB6_pin5`, `v2_theoremB6_pin5_level`, and `Step3Discharge.jointWithdrawal_no_twoSlice` plus both Step-3 non-vacuity theorems, and
- `V2.Coupling.charged` (`coupling10/Joint10.lean`) and `joined` (`coupling10/Joined10.lean`).

The browser privacy headline theorem `V2.Wrap3.privacy_browser_payment_new_v2_ro_framed` (`docs/v2-128/wrap3/Rel2RelBrowserV3.lean`) never referenced `JointExternalAgreement24`, `JointSha256Agreement`, or `AspisV2Pool`.

One leftover file was missed in `ca5064dafc4`: `docs/v2-128/compose6/Realisability.lean` was not updated, and its `JointObligations` structure (lines 170–198) still retains the 11 `agree*` equality fields (`agreeBorrow`, `agreeDeref`, `agreeUtf8`, `agreeHashBytes`, `agreeSetRet`, `agreePkEq`, `agreePkAsRef`, `agreePkFromArr`, `agreePkToBytes`, `agreeLoaderUpgr`, and `agreeHashv`) alongside doc comments referring to `JointExternalAgreement24`.

## 5. Build-host compilation and `#print axioms` verification

We inspected all 149 rows of [joint-externals/runs.tsv](joint-externals/runs.tsv): every row records exit `0` and `0` swaps, summed wall time equals `718.37` s, and peak RSS equals `5,279,660` KiB (`funds11/OrderedHistory`), matching [JOINT-EXTERNALS.md](JOINT-EXTERNALS.md) (**measured**).

To verify independently without relying solely on the committed logs, we ran fresh single-file Lean `v4.36.0-rc2` compiles on `BUILD_HOST` in a new scratch workspace under `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `lean -j1 -M7000 -DElab.async=false`, reusing only the pinned `V2-PIN-5` read-only `lib/` directory (verified `AspisV2/Funs.lean` `323ccaad` and `AspisV2Prover/Funs.lean` `6dd16b61`, with zero `AspisV2Pool` objects present). All 32 independently compiled modules exited `0` with `0` swaps and zero `sorryAx`, `ofReduceBool`, `trustCompiler`, or error diagnostics (**measured**):

- `pool-verifier-prover` + `client` batch (10 modules): `AspisV2Pool/{TypesExternal,Types,FunsExternal,Funs,JointAliases}`, `AspisV2Client/{TypesExternal,Types,FunsExternal,Funs}`, and `pin5/JointClientExternals` (wall times `0.80`–`53.56` s, peak RSS `3,860,392` KiB in `AspisV2Client/Funs`).
- `pool-verifier` `funds10` core batch (22 modules): `AspisV2Pool/{TypesExternal,Types,FunsExternal,Funs,JointAliases}`, `funds2/{RuntimeRows24,MarkerUniqueness24,VaultCustody24}`, `funds5/{Outer,Handlers}`, and `f10/{Dispatch,Calls,Adapter,Writes,Readback,Custody,Effects,Genesis,Links,Processor,Sequence,Joint}` (wall times `0.83`–`26.32` s, peak RSS `3,166,584` KiB in `f10/Writes`).

We deleted our scratch workspace on `BUILD_HOST` immediately after capturing these results.

Comparing [joint-externals/axioms.txt](joint-externals/axioms.txt) against the committed pre-unification baselines (`funds10/axioms.txt`, `funds11/axioms.txt`, and `funds12/axioms.txt`) and against our live `BUILD_HOST` outputs confirms the exact axiom changes (**measured**):

| Theorem | Baseline | Unified | Live audit | Removed / replaced |
|---|---:|---:|---:|---|
| `V2.Funds5P.Pin5VerifierCpi.pin5_cross_crate_binding_24_eq` | 8 | 6 | 6 (0 Pool) | 2 `AspisV2Pool.*` SHA-256 duplicates removed |
| `V2.Funds10.cross_crate_binding_24_eq` | 27 | 6 | 6 (0 Pool) | 10 `AspisV2Pool.*` + 11 non-SHA `_root_.*` removed |
| `V2.Funds10.acceptedW24_joint_binding` | 84 | 74 | 74 (4 Pool) | 10 `AspisV2Pool.*` duplicates removed |
| `V2.Funds10.funds_pin5_w24_joint` | 84 | 74 | 74 (4 Pool) | 10 `AspisV2Pool.*` duplicates removed |
| `V2.Compose.Step3.Capture.jointWithdrawal` (`compose5`) | 84 | 74 | — | 12 `AspisV2Pool.*` removed; 2 prover stdlib now `_root_.*` |
| `V2.Funds11.v2_theoremA5_pin5` / `v2_theoremB6_pin5` | 84 | 74 | — | 12 `AspisV2Pool.*` removed; 2 prover stdlib now `_root_.*` |
| `V2.Funds12.v2_theoremA5_pin5` / `v2_theoremB6_pin5` / `level` | 84 | 74 | — | 12 `AspisV2Pool.*` removed; 2 prover stdlib now `_root_.*` |
| `V2.Pin5.JointClient.wrapC_eq_wrapP` | — | 7 | 7 (0 Client) | Zero `AspisV2Client.*` axioms |

Across all 104 theorem reports in [joint-externals/axioms.txt](joint-externals/axioms.txt), the 74-axiom sets of `V2.Funds10.funds_pin5_w24_joint`, `V2.Compose.Step3.Capture.jointWithdrawal`, `V2.Funds12.v2_theoremA5_pin5`, and `V2.Funds12.v2_theoremB6_pin5` are identical element-for-element. Only the four crate-local-type `AspisV2Pool.*` axioms (`try_borrow_data`, `Clock.get`, `create_program_address`, `create_with_seed`) remain, zero `AspisV2Client.*` axioms appear, zero forbidden axioms (`sorryAx`, `ofReduceBool`, `trustCompiler`) appear, and the two entries reported as added relative to `funds11`/`funds12` (`BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from` and `alloc.vec.Vec.into_boxed_slice`) are the pre-existing `_root_.*` declarations from `AspisV2Prover/FunsExternal.lean`.

## 6. Unrecompiled modules and headline dependency check

The table below lists every active module family that was not recompiled against the unified externals in [joint-externals/runs.tsv](joint-externals/runs.tsv) (**measured** by direct import-graph inspection and host lookup).

| Module(s) | Status in `runs.tsv` | Imported by any headline theorem? | Reason / note |
|---|---|---|---|
| `compose6` codec modules, `compose6/RegistryAuth`, `compose6/Withdrawal`, `compose6/Realisability` | Not compiled | No (`funds11`, `funds12`, `compose4`, `compose5`, `wrap3` do not import `compose6`) | Deferred 91-module codec replay; `Realisability.lean` still has 11 `agree*` fields |
| `coupling10/Joint10`, `coupling10/Joined10` | Not compiled | No | Depend on `compose6/Withdrawal` |
| `compose/Compose`, `compose/NonVacuity` | Not compiled | No (`funds11` and `funds12` import `compose/Security` and `compose/Inventory`, both green) | Only `Prover5End.olean` on `BUILD_HOST` (`arith2`) conflicts with `BASE_PIN5` `Priv3.Priv.P11.PublicReads`; `compose/Prover` compiled individually |
| `clientproof5`, `clientproof6`, `wrap3` | Not compiled | `wrap3` holds the live browser privacy theorem (`privacy_browser_payment_new_v2_ro_framed`) | All three import `AspisV2Client`; `clientproof5/ExternalResults.lean`'s mismatched-exit premise is now vacuous under `wrapC_eq_wrapP` |

## 7. Required fixes

1. Remove the 11 redundant `agree*` fields and stale `JointExternalAgreement24` comments from `JointObligations` in `docs/v2-128/compose6/Realisability.lean`.
2. Correct the docstring count `all 40 identical-crate functions` to `all 39 identical-crate functions` at `docs/v2-128/pin5/joint_externals_pin5.py:31`.
3. Record in [JOINT-EXTERNALS.md](JOINT-EXTERNALS.md) that `v2-browser-wallet` enables `getrandom 0.3.4` with the `wasm_js` backend on `wasm32` (same crate version and API signature as native `0.3.4`, distinct runtime backend), and clarify that `AspisV2Client` (`dd53cea7`) is `V2-PIN-5R5` whereas `V2-PIN-5R7` is the separate `AspisV2Wrap3` (`47d9ad19`) translation.
4. Recompile the deferred downstream targets against the unified externals: `compose6` + `coupling10`, `compose/{Compose,NonVacuity}` after rebuilding `Prover5End.olean` on `BASE_PIN5`, and `clientproof5`/`wrap3` against the unified `AspisV2Client`.
