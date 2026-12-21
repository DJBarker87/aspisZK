# Independent referee report: Aspis V2-PIN-5 `FUNDS10.md`

Verdict: **ACCEPT (conditional formalisation)**, with one citation correction required for the V1 adoption dates in [FUNDS9.md](FUNDS9.md) and [FUNDS10.md](FUNDS10.md). I independently verified the guarded `SignedReadback` restatement, `JointExternalAgreement24`, the scoping to `r1_pool_adapter_w24.process_w24` and the removal of 15 unreachable axioms, the clean 31-module Lean 4.36.0-rc2 recompile and 77 `#print axioms` reports, the signed native-SOL withdrawal rerun and `NullifierAlreadyConsumed` replay rejection, and the version constant correction in [V2-PIN-5.md](V2-PIN-5.md). The only substantive discrepancy is that the V1 adoption dates added to the premise table in `FUNDS9.md` (and summarised in `FUNDS10.md`) repeat imprecise dates from [REFEREE-FUNDS9.md](REFEREE-FUNDS9.md) rather than the earlier owner-decision dates recorded in `origin/main:docs/end-to-end/SOUND-LEDGER.md`.

**Target not yet established.** The V2 objective requires more than 128 bits of classical security without grinding and at most 1,300,000 compute units (CU) for verification and settlement, including Pool operations, in one transaction after proof staging. Establishing the objective still requires a Lean inhabitant of `processAt` or `processAtW24` for real executions, refinement from the translated programs to the compiled ELFs and the Solana runtime, extraction from the authenticated statement to a valid private witness, an ordered history of issued notes at each checkpoint anchor, quantitative bounds for `PairLeafCR` and `PairLeafZeroPreimage`, a combined campaign soundness bound over shared hash logs, and a worst-case CU bound across all valid transactions.

Throughout this report quantities are labelled **measured** (observed directly from Lean, Cargo, Python, or LiteSVM runs) or **proved** (established by the Lean 4.36.0-rc2 kernel or direct source inspection).

## 1. Pre-audit gate and lexical scan

Before inspecting any proof file I ran `bash docs/v2-128/pin_check5.sh .` on branch `v2-128-funds10ref` at commit `3c63783c7f5` (Lean source commit `fbf673259fdcb21a9ff58b7324ccfc342e3ab073`). All 38 checks passed (**measured**), confirming base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, Pool ELF `48502802`, verifier ELF `72256713`, `AspisV2Pool/Funs.lean` `5b6689ea`, `AspisV2/Funs.lean` `323ccaad`, and `AspisV2Prover/Funs.lean` `6dd16b61`.

A nested-comment-stripped lexical scan across all 15 Lean source files used by `funds10/prepare.py` (the eight files under `docs/v2-128/funds10/`, `funds9/Genesis.lean`, and the six inherited files from `funds/`, `funds2/`, and `funds5/`) for `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, and `partial` outside `#print axioms` commands returned zero hits (**measured**). Checking [lifecycle.json](funds10/lifecycle.json) arithmetically confirmed that all eight cases satisfy exact debit, credit, headroom, proof-length (`65,372` bytes), and strict-limit (`1,299,999` CU) invariants (**measured**).

## 2. Check 1: Guarded `SignedReadback` and restated theorems

Inspecting [funds10/prepare.py](funds10/prepare.py) and [funds10/Custody.lean](funds10/Custody.lean) confirms that `SignedReadback` adds all three Agave CPI readback guards: `SliceDistinctKeys24 (Array.to_slice infos)`, `InstructionAccountWritable24 plan.instruction ai`, and `ai.executable = false` (**proved**). `UnsignedCopyTwoCallReadbackProposed24` in [funds5p/PrepVault.lean](funds5p/PrepVault.lean) lines 2163 to 2169 was left untouched, preserving the owner-adopted 21 December 2026 text.

Inside `Readback.lean`, `exact_withdrawal_transfer_account_infos_distinct_keys` unfolds `vault.exact_withdrawal_transfer_account_infos_v1` and `vault.exact_five_withdrawal_accounts`, extracts all ten pairwise key inequalities using `PoolPubkeyEqRow` and `PoolAccountInfoCloneRow24`, and proves `SliceDistinctKeys24 (Array.to_slice infos)` via `sliceDistinctKeys24_array5`. Consequently `spl_settle_read` discharges distinctness internally rather than exposing it to callers, and passes `hWritable` and `hNonExec` for `a[1]` (which `exact_withdrawal_transfer_account_infos_v1` clones into `infos[0]`). The restated theorems `spl_settle_read`, `spl_debit`, `signed_balance`, and `debit` each take `hEq : PoolPubkeyEqRow`, and the first three take `hWritable` and `hNonExec` on `a[1]`. The SPL branch of `Leg` carries `hWritable` and `hNonExec` directly, while `hEq` is supplied as a parameter to `debit`. One minor wording inaccuracy appears in `FUNDS10.md` line 9, which says `Leg` carries `PoolPubkeyEqRow` as well; in `Custody.lean` line 132 `debit` carries `hEq` and `Leg` does not.

In the independent probe file `Funds10RefProbes.lean` (compiled under a `6G/8G` zero-swap scope on `BUILD_HOST`, exit `0`, `1.23 s`, `2,780,652 KiB` peak RSS, `0` swaps, **measured**), `probe_signed_readback_typecheck` confirms the exact guarded signature, and `probe_signed_readback_skips_executable`, `probe_signed_readback_skips_readonly`, and `probe_signed_readback_skips_duplicate_keys` prove that `SignedReadback` imposes no post-state equality `t ai.key = v` whenever any one of the three guards fails (**proved**).

## 3. Check 2: V1 adoption names and dates in the premise table

Checking every adoption row cited in [FUNDS9.md](FUNDS9.md) lines 32 to 42 and [FUNDS10.md](FUNDS10.md) line 10 against `origin/main:docs/end-to-end/SOUND-LEDGER.md` (§23.3.1, §24, and line 3292), `origin/main:docs/end-to-end/AUDIT-FINAL-2.md` lines 245 to 251, and [REFEREE-FUNDS7.md](REFEREE-FUNDS7.md) shows three exact matches and six date discrepancies. Those discrepancies originated in `REFEREE-FUNDS9.md` §3 and §7 and were copied into `FUNDS9.md` and `FUNDS10.md` without checking the primary ledger entries.

| Row / counterpart | Date claimed in `FUNDS9.md` / `FUNDS10.md` | Date recorded in repository docs |
|---|---|---|
| `poolPubkeyEq`, `poolAccountInfoClone`, `PoolBorrowCarried`, `poolWriteData`, `poolFrame12`, `transferLamportsPoolFnV2` | `10 Dec 2026` | `4 / 10 / 12 Nov 2026` class-level delegations (`SOUND-LEDGER.md:2706,2855`; `AUDIT-FINAL-2.md:246`; no separate per-text owner-decision record) |
| `poolPubkeyBytes` (`bytesRow` totality) | `10 Dec 2026` | `19 Nov 2026` per-text (`SOUND-LEDGER.md:2706,2855`; `AUDIT-FINAL-2.md:246`) |
| `PoolLamportsCarried` | `10 Dec 2026` | `9 Dec 2026` per-text (`SOUND-LEDGER.md:2706,2855`; `AUDIT-FINAL-2.md:246`) |
| `FailedTransactionRow43` | `10–11 Dec 2026` | `18 Nov 2026` per-text (`SOUND-LEDGER.md:2710,2857`; `AUDIT-FINAL-2.md:249`) |
| `AtomPoolOwnerWrite` | `10–11 Dec 2026` | `8 Dec 2026` per-text (`SOUND-LEDGER.md:2710,2857`; `AUDIT-FINAL-2.md:249`) |
| `PreprocessFeePayerOwnerRow` | `13 Dec 2026` | Ledger discrepancy: `13 Dec 2026` (`SOUND-LEDGER.md:34,206`) versus `14 Dec 2026` (`SOUND-LEDGER.md:2711,2858`; `AUDIT-FINAL-2.md:250`) |
| `E2EAdopted20261213.DataIsEmptyLink` | `13 Dec 2026` | Matches (`SOUND-LEDGER.md:53,200`) |
| `SPL-R1` `SignedCopyTwoCpiReadbackRow32` | `20 Dec 2026` | Matches (`SOUND-LEDGER.md:3292`) |
| `UnsignedCopyTwoCallReadbackProposed24` | `21 Dec 2026` | Matches (`REFEREE-FUNDS7.md:3`) |

No unadopted premise is presented as adopted, and the row names match the V1 ledger. The next documentation touch should update those dates in `FUNDS9.md` and `FUNDS10.md` to cite the primary ledger dates above and note the 13 versus 14 December discrepancy on `PreprocessFeePayerOwnerRow`.

## 4. Check 3: `JointExternalAgreement24`

In [funds10/Joint.lean](funds10/Joint.lean), `JointExternalAgreement24` is a `Prop` structure containing exactly the ten identical-signature SDK and stdlib functions duplicated across `AspisV2Pool.*` and root `AspisV2.*` in [funds4/joint_externals.py](funds4/joint_externals.py) (`Ref.deref`, `from_utf8`, `Hash.to_bytes`, `set_return_data`, `Pubkey.eq`, `Pubkey.as_ref`, `Pubkey.new_from_array`, `Pubkey.to_bytes`, `bpf_loader_upgradeable.id`, and `hashv`, **proved**). The four crate-local-type externals (`try_borrow_data`, `Clock.get`, `create_program_address`, and `create_with_seed`) cannot share one declaration across separately extracted `Types.lean` files and remain outside `JointExternalAgreement24`.

`JointExternalAgreement24` is a new explicit hypothesis rather than a Lean `axiom`, and it appears only on `toJointSha256`, `cross_crate_binding_24_eq`, `acceptedW24_joint_binding`, and `funds_pin5_w24_joint`. The core theorems `processAtW24_sound`, `funds_pin5_w24`, `payout_requires_proof_w24`, and `note_conservation_w24` do not assume it. In `Funds10RefProbes.lean`, `probe_joint_external_agreement_sat_identical` proves that a parametric mirror of `JointExternalAgreement24` holds by `rfl` whenever all ten externals are instantiated identically across both namespaces, `probe_joint_external_agreement_refutable` proves that disagreeing `hashv` implementations refute it, and `probe_joint_deref_slice_u8` confirms that `deref_eq`'s quantifier `{T : Type}` applies directly to `Slice U8` (**proved**).

One minor docstring mismatch appears in `Joint.lean` lines 61 to 62: the comment above `acceptedW24_joint_binding` states that `from_utf8` coincides in the conclusion, whereas the theorem type states equality for `binding_24`, `Pubkey.to_bytes`, `Pubkey.eq`, `Ref.deref` on `Slice U8`, `set_return_data`, and `bpf_loader_upgradeable.id` (omitting `from_utf8`, `Pubkey.as_ref`, and `Pubkey.new_from_array`, which remain directly available from the `j` argument). On `funds_pin5_w24_joint`, Lean pulls root `core.str.converts.from_utf8` into the syntactic axiom footprint (`83 -> 84` axioms) through the structure type of `j`, even though the proof body projects only `toJointSha256`.

## 5. Check 4: Removal of 15 unreachable axioms and entrypoint coverage

Comparing `V2.Funds9.processAt_sound` (`98` axioms) against `V2.Funds10.processAtW24_sound` (`83` axioms) in [axioms.txt](funds10/axioms.txt) confirms that exactly 15 axioms were removed and zero were added (**measured**). Those 15 consist of the four legacy `r1_pool_adapter.*` constants (`pool_program_id`, `registry_program_id`, `write_lamports`, `write_zero_data`) and 11 stdlib and SDK constants reachable only through the non-`ASQ2` `else` branch of `AspisV2.process_r1_cost_probe_instruction`: `Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter`, `alloc.vec.Vec.as_mut_slice`, `core.array.iter.IntoIter`, `core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next`, `core.iter.traits.iterator.Iterator.any.default`, `core.result.Result.is_err`, `core.str.converts.from_utf8`, `solana_account_info.AccountInfo.try_lamports`, `solana_program_error.ProgramError.Insts.CoreCloneClone.clone`, `solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from`, and `solana_pubkey.Pubkey.create_with_seed`.

The full verifier entrypoint `AspisV2.process_r1_cost_probe_instruction` remains covered at the single-step level by `dispatchLinkW24_of_entrypoint` ([Effects.lean](funds10/Effects.lean) lines 84 to 89), `processAtW24_of_processAt` ([Processor.lean](funds10/Processor.lean) lines 44 to 54), and `processAt_sound_w24` (`Processor.lean` lines 155 to 157), whose 98-axiom set matches `V2.Funds9.processAt_sound` identically (**measured**). The probe `probe_sample_one_call_from_entrypoint` lifts `Sample.one_call_w24` directly from `processAt` (**proved**). `Sequence.lean` does not add a multi-step `History` corollary over `processAt`, although converting a `processAt` history into `HistoryW24` is immediate by induction via `processAtW24_of_processAt`.

## 6. Check 5: Signed native-SOL withdrawal rerun and `NullifierAlreadyConsumed`

In a fresh sibling workspace on `BUILD_HOST` with a private copy of the pinned host harness, `lifecycle-cache`, simulator signer key, and pinned ELFs (`aspis_pool.so` `48502802`, `aspis_r1_cost_probe_program.so` `72256713`, `spl_noop.so` `79ece80b`), I instrumented `pin5/v2_pin5_lifecycle_matrix.rs` with `funds10/witness_sol.py`, tightened the replay assertion strictly to `replay_err.contains("Custom(1095966758)")` (removing the bare `"1095966758"` fallback), and logged the raw `FailedTransactionMetadata` string for each replay (**measured**).

* Release build (`cargo +1.94.1 build --offline --locked --release -j3`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`): exit `0`, `38.55 s` wall time, `564,544 KiB` peak RSS, `0` swaps.
* Signed lifecycle run (`1,299,999` CU budget, signature verification enabled, same `6G/8G` zero-swap scope): exit `0`, `0.08 s` wall time, `31,752 KiB` peak RSS, `0` swaps, matching `docs/v2-128/funds10/lifecycle.json` byte-for-byte on all `8/8` cases.
* Native-SOL withdrawal replay rejections: `SOL-withdrawal-fee0` (`1,243,798` CU initial, `21,652` CU replay) and `SOL-withdrawal-fee37` (`1,241,679` CU initial, `24,476` CU replay) both returned `InstructionError(1, Custom(1095966758))`, log line `failed: custom program error: 0x41532026`, and `inner_instructions: [[], []]`, confirming that replay rejected before invoking the verifier CPI. Direct inspection of `programs/aspis-pool/src/error.rs:43` confirms `NullifierAlreadyConsumed = 0x4153_2026` (`1095966758`).

## 7. Check 6: Clean capped 31-module Lean recompile and PIN-5 constants

In a fresh directory on `BUILD_HOST` with zero reused `.olean` files, Lean `4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`), `Aeneas.olean` (`1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608`), and the eight verified raw PIN-5 emissions for Pool (`5b6689ea`) and verifier (`323ccaad`), I ran `funds10/prepare.py`, `funds10/check.sh` (one separate `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scope per module, `-j1 -M7000 -DElab.async=false`), and `funds10/evidence.py fbf673259fdcb21a9ff58b7324ccfc342e3ab073` (**measured**).

* All `31/31` modules exited `0` with zero warnings, zero errors, and zero swaps.
* Summed wall time was `169.64 s` (versus `181.79 s` reported in `FUNDS10.md`), and peak RSS was `4,330,836 KiB` on `AspisV2.Funs` (versus `4,336,700 KiB`).
* Source SHA-256 and `#print axioms` count parity against [runs.tsv](funds10/runs.tsv) was `31/31` with zero mismatches.
* All `77/77` `#print axioms` entries matched [axioms.txt](funds10/axioms.txt) byte-for-byte, with zero `sorryAx`, zero `ofReduceBool`, and zero `trustCompiler`.

| Probe (`Funds10RefProbes.lean`) | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Axioms |
|---|---:|---:|---:|---:|---|
| `probe_signed_readback_typecheck` | 0 | 1.23 | 2,780,652 | 0 | Standard + Pool `invoke_signed_copy_two_v1` / `Pubkey` / `Rc` / `RefCell` / `Clone` / `eq` / `as_ref` |
| `probe_signed_readback_skips_executable` | 0 | 1.23 | 2,780,652 | 0 | Same as above |
| `probe_signed_readback_skips_readonly` | 0 | 1.23 | 2,780,652 | 0 | Same as above |
| `probe_signed_readback_skips_duplicate_keys` | 0 | 1.23 | 2,780,652 | 0 | Same as above |
| `probe_joint_external_agreement_sat_identical` | 0 | 1.23 | 2,780,652 | 0 | Standard + `Hash`, `Pubkey`, `Ref`, `Utf8Error` |
| `probe_joint_external_agreement_refutable` | 0 | 1.23 | 2,780,652 | 0 | Standard + `Hash`, `Pubkey`, `Ref`, `Utf8Error` |
| `probe_joint_deref_slice_u8` | 0 | 1.23 | 2,780,652 | 0 | Standard + 10 duplicated Pool/root externals |
| `probe_pin5_version_constants` | 0 | 1.23 | 2,780,652 | 0 | `propext`, `Classical.choice`, `Quot.sound` |
| `probe_sample_one_call_from_entrypoint` | 0 | 1.23 | 2,780,652 | 0 | 98 (matches `processAt_sound_w24`) |

`probe_pin5_version_constants` confirms directly against `AspisV2Pool/Funs.lean` (`5b6689ea`, standard axioms only, **proved**) that `POOL_V1_PAIR_FOREST_MASTER_VERSION`, `POOL_V1_PAIR_FOREST_LANE_VERSION`, and `POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION` equal `4#u8`, `LANE_ACCOUNT_24_VERSION` and `ROOT_PAGE_24_VERSION` equal `3#u8`, and `MAGIC_CHECKPOINT_24` equals `ASPF24C3`. `CHECKPOINT_ACCOUNT_24_VERSION = 3` is set in `pin5/sentinel_v2_pin5.py:387` and inlined away in the Aeneas emission.

### Where this comes from

Audited on branch `v2-128-funds10ref` at `3c63783c7f5` (Lean source commit `fbf673259fdcb21a9ff58b7324ccfc342e3ab073`), inspecting `docs/v2-128/{FUNDS10,FUNDS9,V2-PIN-5,REFEREE-FUNDS9,REFEREE-FUNDS7}.md`, `docs/v2-128/funds10/*`, `docs/v2-128/funds5p/PrepVault.lean`, `docs/v2-128/funds4/joint_externals.py`, `programs/aspis-pool/src/error.rs`, `origin/main:docs/end-to-end/SOUND-LEDGER.md`, and `origin/main:docs/end-to-end/AUDIT-FINAL-2.md`, with clean-room Lean, probe, and signed LiteSVM verification executed in an isolated sibling workspace on `BUILD_HOST` as `BUILD_USER`.
