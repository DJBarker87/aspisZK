# Independent audit of CLIENTPROOF8 (`V2-PIN-5`)

Verdict: **ACCEPT-WITH-FIXES**.

I audited [`CLIENTPROOF8.md`](CLIENTPROOF8.md) and [`clientproof8/`](clientproof8/) on the merged 128-bit branch (`44989c40071`), verified `pin_check5.sh` (`38/38` passed), regenerated every source file deterministically with `check.sh --check`, inspected the full statements and underlying definitions of every headline theorem against the pinned `V2-PIN-5` Aeneas translations, rebuilt `ext8`, the 1,064-module dependent cone, `client`, `local..proof6`, and all 16 `proof8` targets on `BUILD_HOST` under `MemoryHigh=6G`, `MemoryMax=8G`, and `MemorySwapMax=0`, and reproduced all 78 `#print axioms` reports byte-identically against [`axioms.tsv`](clientproof8/axioms.tsv). All theorems in `proof8` compile and prove what their formal statements assert, with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `Lean.trustCompiler`. Five concrete fixes are required in the reproduction script, axiom-audit script, and report prose before treating `CLIENTPROOF8` as fully self-contained documentation.

Target not yet established. The overall objective of more than 128 bits of classical security without grinding, together with verification and settlement including pool operations within 1,300,000 CU in one Solana transaction after proof staging, remains open. `clientEight` removes `BitReversalTotal` and `CrossTypeParametricity` and lowers its axiom count from 39 to 36, while remaining conditional on `HonestInputPrecondition`, `HonestDeviceAllocations8`, `Store.DurableStorage`, `DurablePublicationContract`, and an unproved `discrepancy` term. This audit adds no CU measurement.

## Faithful externals and deletion of `CrossTypeParametricity`

Inspecting the diffs produced by [`externals8.py`](clientproof8/externals8.py) against the pinned `V2-PIN-5` inputs confirms that only three hand-supplied declarations change, while all six Aeneas-generated `Types.lean` and `Funs.lean` files across `AspisV2`, `AspisV2Prover`, and `AspisV2Client` remain byte-identical to their pinned hashes (`323ccaad...`, `6dd16b61...`, `dd53cea7...`).

- In `AspisV2/FunsExternal.lean`, `core.result.Result.is_err` changes from an `axiom` to a pattern match returning `ok false` on `.Ok _` and `ok true` on `.Err _`, matching Rust `Result::is_err`.
- In `AspisV2Prover/FunsExternal.lean`, `core.num.U8.reverse_bits` and `core.num.U32.reverse_bits` change from `axiom`s to `ok ⟨reverseBitsBv x.bv⟩`, where `reverseBitsBv` maps output bit `i` to input bit `w - 1 - i`. That bit order matches Rust `u8::reverse_bits` and `u32::reverse_bits`, and `reverse_bits_spot_checks` verifies `1_u32 -> 2147483648_u32`, `1024_u32 -> 2097152_u32`, `1_u8 -> 128_u8`, and `177_u8 -> 141_u8`.
- In `AspisV2Client/FunsExternal.lean`, all three declarations forward as computable `protected abbrev` aliases to `_root_.*`.
- Diffing `clientproof7/axioms.tsv` against `clientproof8/axioms.tsv` confirms that `V2.Coupling.Fifteen.clientEight` depends on 36 axioms versus 39 in `clientSeven`. The three dropped axioms are `core.num.U32.reverse_bits`, `core.num.U8.reverse_bits`, and `core.result.Result.is_err`, with zero axioms added.

In [`HonestPremises8.lean`](clientproof8/HonestPremises8.lean), `TryReserveAllocations` moves `alloc.vec.Vec.try_reserve_exact` out of `CrossTypeParametricity` for two distinct crate-local element types. Inspecting `AspisV2Prover/Funs.lean` confirms the constants in `build_pool_v1_pair_forest_copy_row_schedule_v1` (lines 5074, 6330, and 6518–6522): `POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 = 24#usize` gives `3 * 24 = 72` reserved elements, and `POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 = 136#usize` matches `64 + 72 = 136`. On success, Aeneas models `Vec` without a capacity field, so returning `(.Ok (), v)` is faithful to that model while keeping allocation success as an explicit named premise inside `HonestDeviceAllocations8`.

## Theorem-statement audit

I checked each requested declaration against its definitions, imports, and translated Rust target.

| Declaration | Verdict on statement | Audit finding |
|---|---|---|
| `Coupling8.honestOfWitness` | Sound as typed, needs documentation | Populates the third component of `Live.HonestData` (`Trial.Family`) with the constant zero function `fun _ _ _ _ => ⟨0, 0, 0, ((0, 0), (0, 0)), 0, 0, 0⟩`. In `Priv3`, `witness8Of` (`Priv3/Priv/P14/Inject.lean:95-98`) ignores `w.2.2.1` and replaces it with `realFamily`, and `instantiate` (`Priv3/Priv/P12/Campaign.lean:22-25`) consumes `request (w i)` without reading `Trial.Family`, so the zero fill does not break `runningPrivacy`. It still requires `hnorm` directly on `coeffWitness (valid x j).1` instead of applying `clean` as `Model12.lean` does. |
| `Coupling8.modelOfWitness` | Sound as typed, structurally vacuous for Rust | Proves `keysUniform := rfl` because `Experiment.law` hardcodes `uniformOfFintype (Keys h)`, proves `seedEntropy := fun _ => rfl` because `modelOfWitness` hardcodes `seedLaw` as the exact uniform product, and proves `rustMasked` via `realArith_isRealMasked` (`⟨hnorm x j, rfl⟩`) because `honestOfWitness` hardcodes `arith := realArith ...`. All correspondence between the real Rust wallet and the model remains inside the unproved `marginal` field. |
| `Coupling8.asksOfSublist` | Sound as typed, wrapper | Directly forwards a caller-supplied `hsub : ∀ r x tr, (E.observe r x tr).1.Sublist tr` to `∀ s, (E.out s).1.Sublist (E.trace s)`. |
| `Obligations8.rank12_iff_columns_passes` | Proved equivalence | `StrictRank.rank12` (`Guard12.lean:25-27`) is `(finrank (range (full ∘ freeMap)) = finrank (range full)) ∨ Columns.passes p`. By `trace_guard_iff_strict_trace` (`RankGuardsRefine.lean:2334`), the first disjunct equals `B ∧ C` where `B` is `∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p`, and `columns_passes_iff_freeColTraceRank` equates `Columns.passes p` with `B`. Thus `(B ∧ C) ∨ B ↔ B` holds unconditionally. `Guard12` imports `Priv3.Priv.P11.{Leaves,Guard}` and shares the same `Concrete.{baseEntry, row, inactive, width}` definitions as `RankGuardsRefine`. |
| `Obligations8.hiding_rank_f5_matches_joint` | Proved conditional helper | Matches the translated `f5w24_rank.hiding_rank_f5` body (`AspisV2Prover/Funs.lean:37757-37778`) and `StrictRank.determinantTest` (`Priv3/Priv/P11/Guard.lean:17-19`). The statement is conditional on caller-supplied rank entries `hr0..hr3`, canonicality `CanonG a`, `CanonG b`, and coordinate equalities `halo..hbhi`. |
| `Obligations8.trace_guard_w24_matches_rank12` | Proved conditional helper | Matches the translated `f5w24_rank.trace_guard_w24` body (`AspisV2Prover/Funs.lean:35930-35960`) at `ood_count = 3#usize`, discharging `U32ReverseBitsExactSpec` unconditionally. Conditional on `hzs`, `PointWeightsInv`, `hqlt`, and `hqnode`. Because `Obligations8` imports `Priv3` (`RankGuardsRefine`) while `Decision15.lean` uses the `B12*` clones, connecting both rank-guard theorems into `Decision15.arithmetic` still requires resolving the `B12*`/`Priv3` duplication and supplying the table-address equalities. |
| `Obligations8.prove_f5w24_attempt_refines_wire8` | Proved conditional layout refinement | Genuine specialization of `AttemptComposeRefine.prove_f5w24_attempt_refines_wire` against the translated `AspisV2Prover.f5w24_prover.prove_f5w24_attempt`, dropping `ResultIsErrSpec`, `U8ReverseBitsExactSpec`, and `U32ReverseBitsExactSpec` (13 to 10 stdlib contracts). Remains conditional on `SingleOracle inst hash O` (which requires `O = sha256Real`, `DigestSpec`, `FastOracle`), `TerminalF5W24Spec`, `hmat_run`, `hseq`, `hd_ok`, `hh1_ok`, `hh2_ok`, `htr_ref`, `hsum_zero` (`SumAt`, requiring successful `SumIn` projection even on later-rejected runs), and `hrep` (`ReplayAt`, requiring `VerifierReplaySpec`). `AttemptWireOk` fixes total proof length (`65,372` bytes), section lengths, Merkle sibling pads, and opening/divisor formatting over the prover's own computed buffers rather than equating them to `Wire.encode`. |
| `Rollback8.runtime_reads_within_rMax` | Proved arithmetic | `rMax = 2^96 + 1369 * nMax + 2^28 * nMax` (`Model12.lean:14`). With `m ≤ nMax = 2^20` and `Q_ext ≤ 2^96 + (2^28 - 4) * nMax`, `Q_ext + 1373 * m ≤ rMax` holds exactly because `1373 - 1369 = 4`. Note that `Q_ext` shrinks by `4 * nMax = 2^22` to pay for the 4 extra reads per attempt. |
| `Rollback8.replayRows_within_rMax` | Proved composition | Composes `V2.Coupling.Fifteen.Pool.replayRows` (`Correspondence15.lean:100`) directly with `runtime_reads_within_rMax`, preserving `FundsW24`, trace consistency, and length bound `≤ rMax`. Carries all 79 Pool/Solana axioms from `replayRows`, and does not connect the runtime journal into `Experiment.trace`. |

I also verified that `docs/v2-128/compose/Experiment.lean` is byte-identical to the `compose/Experiment.lean` in the pinned `MAIN` build tree on `BUILD_HOST`, and that `B12P11PublicReads.lean:44` and `Priv3/Priv/P11/PublicReads.lean:43` both declare `V2.ZK3.Campaign.Seeded.Online.treeKey`, confirming the duplicate-declaration collision described in `CLIENTPROOF8.md`.

## Independent rebuild and axiom audit (**measured**)

Running `bash "$V2/clientproof8/check.sh"` verbatim from an empty directory on `BUILD_HOST` with the pinned `PIN5_BASE`, `MAIN`, `VREF`, `COUPLING15`, `BCHLINK_LIB`, `AENEAS_LEAN`, and `LEAN_BIN_DIR` failed immediately at line 73 with `Module name collision for Stages`, because `VREF/lib/Stages.olean` (`V2.Refine.Stages`) shares its filename with `proof6/src/Stages.lean` (`V2.ClientProof.Buffer.Stages`).

To audit the compiled proofs without editing `clientproof8/`, I ran steps 1–3 of `check.sh` directly in a fresh sibling directory on `BUILD_HOST` (`CONE_WORKERS=2`, every Lean invocation inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, `-j1 -M7000 -DElab.async=false`, source revision `c1e8737d9b837b11173f4301c30ad3d039b35f06`), rebuilding `ext8` (8 targets), the 1,064-module cone (`pin5_cone8`: `572` in `1509.3` s, `vref8`: `268` in `1117.2` s, `main_cone8`: `58` in `555.6` s, `bal8`: `102`, `join8`: `64`), `client`, `local..proof6`, and all 16 `proof8` targets.

| Metric | Recorded (`runs.tsv`) | Independent rebuild |
|---|---:|---:|
| Targets compiled | 223 | 223 |
| Non-zero exit / non-zero swap | 0 / 0 | 0 / 0 |
| Summed wall time across 223 targets (s) | 933.86 | 890.83 |
| `ext8` summed wall time (8 targets, s) | 129.63 | 105.67 |
| `proof8` summed wall time (16 targets, s) | 175.32 | 189.17 |
| Peak process RSS overall (KiB) | 6,255,112 (`proof6/CommitEquiv`) | 6,257,084 (`proof6/CommitEquiv`) |
| Peak process RSS in `proof8` (KiB) | 5,601,000 (`RealWithdrawalWitness8`) | 5,600,464 (`RealWithdrawalWitness8`) |
| `AuditClientEight` / `AuditComposeEight` warnings or errors | 0 / 0 | 0 / 0 |
| `axioms.tsv` diff (78 reports) | baseline | exact match (0 diffs) |

Local verification of [`axioms.tsv`](clientproof8/axioms.tsv) and [`runs.tsv`](clientproof8/runs.tsv) confirmed 78 declarations, 49 depending only on `{Classical.choice, Quot.sound, propext}` (2 with empty axiom sets), 0 forbidden axioms, `clientEight` at 36 axioms, and exact SHA-256 matches for all seven `.lean` files in `clientproof8/`.

Because `audit.py:58` matches only lines starting with `theorem `, it omits the three `def` declarations in `Coupling8.lean` even though `Coupling8.lean:116-120` prints axioms for them. I ran `#print axioms` directly against the freshly compiled `proof8/lib/Coupling8.olean` on `BUILD_HOST` (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, exit `0`, `1.77` s, `4,893,960` KiB peak RSS, `0` swaps). All three depend only on `[propext, Classical.choice, Quot.sound, solana_pubkey.Pubkey, alloc.rc.Rc, core.cell.Ref, core.cell.RefCell]`:

- `V2.ClientProof.Coupling8.honestOfWitness`
- `V2.ClientProof.Coupling8.modelOfWitness`
- `V2.ClientProof.Coupling8.couplingOfMarginalAsks`

After recording the measurements, I deleted the entire `1.7 GiB` scratch directory on `BUILD_HOST`.

## Required fixes

1. **Fix `Stages` collision in `clientproof8/check.sh:70-77`.** Running `check.sh` verbatim against the pinned `VREF` aborts on `Module name collision for Stages` between `VREF/lib/Stages.olean` and `proof6/src/Stages.lean`. Either rename `proof6`'s `Stages` module or exclude `Stages` only for the `VREF` check while documenting why `compose_targets` (`check.sh:118`) omits `proof6/lib`.
2. **Include `Coupling8` `def` declarations in `audit.py` and `axioms.tsv`.** Update `clientproof8/audit.py:58` (or add a dedicated list) so `honestOfWitness`, `modelOfWitness`, and `couplingOfMarginalAsks` appear in `axioms.tsv`, matching the `#print axioms` lines in `Coupling8.lean:116-120`.
3. **Document `Coupling8` field construction accurately in `CLIENTPROOF8.md`.** State explicitly that `honestOfWitness` fills `Trial.Family` with the zero function (unused by `witness8Of` and `instantiate`), that `hnorm` must already hold on `coeffWitness (valid x j).1`, and that `modelOfWitness` / `asksOfSublist` discharge `RunningModellingPremises` and `asks` by definition over `Experiment.law` and caller-supplied `hsub`, leaving the entire Rust-to-model correspondence inside `marginal`.
4. **List the non-stdlib premises of `prove_f5w24_attempt_refines_wire8` in `CLIENTPROOF8.md:86`.** Beside the reduction from 13 to 10 stdlib contracts, name `SingleOracle` (`O = sha256Real`), `TerminalF5W24Spec`, `hmat_run`, `hseq`, `hd_ok`, `hh1_ok`, `hh2_ok`, `htr_ref`, `hsum_zero` (`SumAt`), and `hrep` (`ReplayAt`), and note that `AttemptWireOk` matches the prover's own computed buffers rather than `Wire.encode`.
5. **Note the `B12*`/`Priv3` boundary on the rank-guard bridges and the `4 * nMax` budget shift in `CLIENTPROOF8.md:85-87`.** State that `hiding_rank_f5_matches_joint` and `trace_guard_w24_matches_rank12` require porting `compose`/`RankGuardsRefine` onto `B12*` and supplying the coordinate/table-address equalities before plugging into `Decision15.arithmetic`, and note that `runtime_reads_within_rMax` reduces the allowed `Q_ext` budget by `4 * nMax = 2^22` to absorb `1,373` versus `1,369` reads per attempt.

## Where this comes from

Audited on branch `v2-128-refcp8` at merge commit `44989c40071` (underlying `clientproof8` source revision `c1e8737d9b837b11173f4301c30ad3d039b35f06`, base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`). Audited files: [`CLIENTPROOF8.md`](CLIENTPROOF8.md), [`clientproof8/`](clientproof8/), [`compose/Experiment.lean`](compose/Experiment.lean), and the read-only `V2-PIN-5` packages on `BUILD_HOST`.
