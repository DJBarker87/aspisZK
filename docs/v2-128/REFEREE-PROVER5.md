# Independent referee report on V2-PIN-5 prover linking (`PROVER5.md`)

**Verdict: REJECT (do not promote `prove_f5w24_attempt_refines_wire_of_valid` as a non-vacuous prover refinement).**

The compilation, staging, axiom table, and `strace` claims in [PROVER5.md](PROVER5.md) reproduce cleanly against V2-PIN-5 (`AspisV2/Funs.lean` `323ccaad...`, `AspisV2Prover/Funs.lean` `6dd16b61...`). However, the headline theorem `V2.ProverRefine5.End.prove_f5w24_attempt_refines_wire_of_valid` is vacuously true because two of its hypotheses (`hrep` and `hparam`) are unconditionally false in Lean 4 without any assumption on the payment statement or oracle, and a third hypothesis (`hsum_zero`) quantifies universally over all arbitrary trace columns and challenges. We refuted both `hrep` and `hparam` directly in Lean `v4.36.0-rc2` with zero `sorryAx` and zero errors. The second headline theorem, `V2.ProverRefine5.End.pin5_campaign_privacy_130_rustSkipOnPole`, is a valid Option B3 / V2-PIN-5 model-level privacy theorem over `Priv3.*`, and it has no formal dependency on `prover-refine5`, `CopyHelperRefine5`, or `AspisV2Prover/Funs.lean`.

Target not yet established. Overall classical security above 128 bits without grinding, a non-vacuous prover-to-model refinement, and end-to-end Rust-to-model equivalence remain open.

## Summary of checks

| Check | Result | Evidence |
| --- | --- | --- |
| PIN-5 gate (`pin_check5.sh`) | **PASS** (`38/38`) | Re-run at commit `b553dff17ac` before any audit step. |
| (1) End-theorem hypotheses, 15 stdlib specs, 34 external decls | **FAIL (vacuous)** | `hrep_false` and `hparam_false` proved in Lean 4 (`exit = 0`, zero `sorryAx`); `hsum_zero` quantifies over all arbitrary columns and challenges; `SingleOracle` omits `isSha256`; `CoreMemDropSpec` and `OptionTrySpec` are redundant. |
| (2) Universal quantification vs fixture, and meaning of `of_valid` | **PARTIAL / FAIL** | Quantifies over general inputs rather than one fixture, so the quantifier domain is broad, but `of_valid` hides `htr_ref`, `hmat_run`, `hseq`, `hd_ok`, `hh1_ok`, `hh2_ok`, `hterm`, `hsum_zero`, `hparam`, and `hrep`. Only `pub.payment` is checked by `PaymentPublic24Valid`. |
| (3) Privacy theorem dependency graph | **PARTIAL (unlinked)** | `Priv3End` imports `Priv3.LogUpPole`, `Priv3.Priv.P14.Owner`, and `Priv3.LazyCampaign`, which target Option B3 (`"ASPIS5F5"`), with zero imports of `prover-refine5`, `CopyHelperRefine5`, or `AspisV2Prover.*`. |
| (4) Absence of `pair_leaf_compress_24` from prover translation | **PASS (with gap)** | `pair_leaf_compress_24` is only called in trace/witness construction outside `prove_f5w24_with_ranks`. Its AIR constraint (`PAIR_LEAF_COMPRESSION_TWEAK`) is inside `AspisV2Prover/Funs.lean` lines 14713 to 14755 (`add_schedule_lanes_24`), which `prover-refine5` bypasses behind `hterm`. |
| (5) Reproducibility, clean rebuild, `strace`, `#print axioms` | **PASS** | `stage.py` staged `1,209` base files and `1,238` files with `--with-prover5` (`0` mismatches); `29/29` modules compiled cleanly (`exit = 0`, `swap = 0`, `713.31 s` summed wall, `7,198,364 KiB` max peak RSS); `strace` showed `0` outside reads; `#print axioms` matched `axioms.tsv`. |

## 1. End-theorem statements, hypotheses, and vacuity (**proved** / **measured**)

### Critical defects in `prove_f5w24_attempt_refines_wire_of_valid`

Inspecting [Prover5End.lean](prover-refine5/Prover5End.lean#L54-L188), [AttemptComposeRefine.lean](prover-refine5/AttemptComposeRefine.lean#L119-L222), [CommitHelpersRefine.lean](prover-refine5/CommitHelpersRefine.lean#L334-L342), and [WireAssemblyRefine.lean](prover-refine5/WireAssemblyRefine.lean#L1133-L1138) shows three unsatisfiable or broken premises inherited directly into `Prover5End.lean`.

First, `hrep` (`Prover5End.lean:159-165`) requires `VerifierReplaySpec` to hold for every `pref3 : alloc.vec.Vec U8` of length `64,472` and every choice of `alpha`, `z0`, `z1`, `z2`, `p`, `kappa`, `rho`, `alpha_g`, `queries`, and `state_after35`. Inside [WireAssemblyPart1.lean](prover-refine5/WireAssemblyPart1.lean#L1895-L1940), `VerifierReplaySpec.from_proof_ok` states that `f5w24_verify.PreparedF5W24.from_proof inst pub (deref buf2) hash ...` returns `Result.ok (Ok val, g1)` with `val.rho = rho`. Because `from_proof` is a deterministic Lean function of `buf2`, applying `hrep` twice to the all-zero `pref3` of length `64,472` with `rho1 = Quintic.ZERO` and `rho2 = [1, 0, 0, 0, 0]` forces `val1 = val2` and therefore `0 = 1`. We machine-checked this refutation (`RefereeProver5Probe.hrep_false`) in Lean `v4.36.0-rc2` (`exit = 0`, zero `sorryAx`; axioms `[propext, Classical.choice, Quot.sound, alloc.collections.TryReserveError, alloc.vec.Vec.try_reserve_exact, core.result.Result.is_err]`).

Second, `hparam` (`Prover5End.lean:153-158`) asserts that for every triple of canonical `QuinticCirclePoint` values `(z0, z1, z2)`, there exist `ts : Fin 3 → F` such that `(absF z_i.x, absF z_i.y) = ((1 - t_i^2) / (1 + t_i^2), 2 t_i / (1 + t_i^2))`. It omits both the circle equation `OnCircleF` (`x^2 + y^2 = 1`) and `x ≠ -1`. Evaluating at `z0 = z1 = z2 = ⟨Quintic.ZERO, Quintic.ZERO⟩` yields `0 = (1 - t^2) / (1 + t^2)` and `0 = 2t / (1 + t^2)`. Because `p = 2^31 - 1 ≡ 3 (mod 4)` and `[F : M] = 5` is odd, the algebra norm shows that `-1` has no square root in `F`, so `1 + t^2 ≠ 0` for every `t : F`. Clearing denominators gives `2t = 0` (hence `t = 0`) and `1 - t^2 = 0` (hence `1 = 0`). We machine-checked this refutation (`RefereeProver5Probe.hparam_false`) in Lean `v4.36.0-rc2` (`exit = 0`, zero `sorryAx`; axioms `[propext, Classical.choice, Quot.sound]`, using no external Rust axioms).

Third, `hsum_zero` (`Prover5End.lean:143-152`) quantifies universally over all `base_rows : Array (Array M31 1024#usize) 27#usize`, all `d_rows d_coeffs h1_rows h2_rows : Array Quintic 1024#usize`, and all `wf : Fin 17 → F`, requiring both `∑_{a < 1024} termFn ... = 0` and `SumcheckDeg27 cols df termFn wf`. Because `hterm : TerminalF5W24Spec pub termFn` pins `termFn` to the concrete `terminal_f5w24` constraint evaluator, and `base_rows` is completely unconstrained, `hsum_zero` fails for any valid statement whose constraint polynomial is not identically zero across every possible assignment of columns and challenges. This universal quantifier already appears inside `CommitHelpersRefine.lean:334-342` (over all `h1_rows`, `h2_rows`, `wf`) and is widened further in `AttemptComposeRefine.lean:198-207` and `Prover5End.lean:143-152`.

### Other hypothesis and postcondition findings

- **`SingleOracle` weakens the FIPS 180-4 SHA-256 tie.** In [MerkleTreeRefine.lean](prover-refine5/MerkleTreeRefine.lean#L25-L28), `V2.ProverRefine4.SingleOracle` contains only `digest : DigestSpec inst hash O` and `fast : FastOracle O`. Unlike `prover-refine2/ProverBase.lean:332`, it omits `isSha256 : O = sha256Real`, so `O` is unconstrained beyond agreeing with the abstract `inst` and `speed_kernels.sha256_fast.sha256`.
- **`hder` contains a vacuous tail.** Lines 83 to 99 of `Prover5End.lean` include an unused predicate `pub_bytes_fn` and a trailing universally quantified `→ True` clause. It does not introduce unsoundness, only dead boilerplate.
- **`hmat_run` assumes the mask-material helper outcome.** Lines 115 to 121 of `Prover5End.lean` assume `build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref ... = Result.ok (core.result.Result.Ok mat, pr)`. It does not assume the conclusion of `prove_f5w24_attempt`, and `mask_material_success_sets_consumed` derives `hn2 : field_entropy ≠ zeroBlk` from it.
- **`AttemptWireOk` does not pin the full wire output to `Wire.encode`.** In [AttemptComposeRefine.lean](prover-refine5/AttemptComposeRefine.lean#L72-L104), `sem_bytes`, `ood_bytes`, `inactive_b`, `c0_bytes`, `c1_bytes`, `final_bytes`, `cert_b`, and `folded_root` are existentially quantified with only byte-length equalities (`8024`, `1800`, `40`, `240`, `240`, `2560`, `480`). Only the 16-byte header (`"ASPIS5F5"`), the 21 openings, the padded sibling arrays, and the 21×5 inverse divisors are tied to model expressions. [PROVER5.md](PROVER5.md#L94) correctly notes that byte-for-byte equality with `Wire.encode` remains open, though comments in `Prover5End.lean:32` and `AttemptComposeRefine.lean:46` describe `AttemptWireOk` as matching `Wire.encode`.

### Audit of the 15 stdlib spec hypotheses

All 15 stdlib spec names listed in [PROVER5.md](PROVER5.md#L46) appear verbatim in `Prover5End.lean:58-63`. None of them assumes the conclusion of `prove_f5w24_attempt_refines_wire_of_valid`. Two of them are already provable without hypotheses from the concrete definitions generated in `AspisV2/FunsExternal.lean`:

- `CoreMemDropSpec` (`AttemptRefine5.lean:163`) is proved unconditionally (`RefereeProver5Probe.core_mem_drop_spec_trivial`, axioms `[propext, Quot.sound]`) because `AspisV2/FunsExternal.lean:128` defines `core.mem.drop := fun _ => ok ()`.
- `OptionTrySpec` (`Prover4Base.lean:111`) is proved unconditionally (`RefereeProver5Probe.option_try_spec_trivial`, axioms `[propext, Classical.choice, Quot.sound]`) from `AspisV2/FunsExternal.lean:150,166`.

The remaining 13 specs (`ArrayLtU64Spec`, `RangeContainsUsizeSpec`, `FreshBTreeSetInsertSpec`, `ZeroizingSpec`, `BoxArray27InitSpec`, `TryReserveExactSpec`, `VecTruncateSpec`, `VecClearSpec`, `ResultIsErrSpec`, `SliceSortUnstableU32Spec`, `VecDedupU32Spec`, `U32ReverseBitsExactSpec`, `U8ReverseBitsExactSpec`) are satisfiable behavioural specifications of uninterpreted Aeneas `axiom` symbols. Note that `TryReserveExactSpec` assumes infallible allocation up to `2^25` elements, and `FreshBTreeSetInsertSpec` models only a single insertion into an empty `BTreeSet` (not durable cross-call uniqueness).

### Audit of the 34 external declarations

The 34 external declarations reported by `#print axioms V2.ProverRefine5.End.prove_f5w24_attempt_refines_wire_of_valid` match `PROVER5.md:55-92` and `docs/v2-128/prover-refine5/axioms.tsv` verbatim. Inspecting `AspisV2/TypesExternal.lean`, `AspisV2/FunsExternal.lean`, `AspisV2Prover/TypesExternal.lean`, and `AspisV2Prover/FunsExternal.lean` in the freshly staged tree confirms that every one of the 34 declarations is a pure uninterpreted `axiom` type or function symbol with no equational axioms attached. Zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or `into_iter` entries appear.

## 2. Quantification scope and meaning of `of_valid`

The signature of `prove_f5w24_attempt_refines_wire_of_valid` does not restrict to a fixed fixture; it quantifies universally over `pub`, `s`, `t`, `x`, `trace`, `shared1024`, `shared256`, and `seed`. The suffix `_of_valid` refers specifically to discharging `hpub_eq` and `hpub_len = 2037` via `PublicBytesRefine.encode_public_bytes_ok` from `hv : PaymentPublic24Valid pub.payment` (`PublicBytesRefine.lean:30-54`, which omits lane-9 nonzero checks to match Option B3). It does not validate `pub.transition` (which is checked inside `terminal_f5w24`, hidden behind `hterm`), and it leaves `htr_ref`, `hmat_run`, `hseq`, `hd_ok`, `hh1_ok`, `hh2_ok`, `hterm`, `hsum_zero`, `hparam`, and `hrep` as explicit assumptions. In particular, `htr_ref` directly assumes that any well-formed noised version of the input `trace` refines `V2.Sound.IOP.Payment.base (Joint.realTrace t x 0)`.

## 3. Dependency graph of `pin5_campaign_privacy_130_rustSkipOnPole`

Computing the transitive local import closure of `Priv3End.lean` over the freshly staged tree visits `1,042` modules:

- Direct imports of `Priv3End.lean` are only `Priv3.LogUpPole`, `Priv3.Priv.P14.Owner`, and `Priv3.LazyCampaign`.
- Zero `prover-refine5` modules and zero `AspisV2Prover.*` modules appear anywhere in the transitive import closure.
- `Priv3.Priv.P12.Wire` defines `headerBytes` using `"ASPIS5F5"`, so the theorem is genuinely the Option B3 / V2-PIN-5 model privacy theorem rather than an unported earlier-pin `Priv.*` module.
- `AspisV2.Funs` enters the closure only incidentally through `Priv3.Priv.P15.FreeDisjoint → priv3.Payment → model.Bridge.Copy → model.Bridge.Schedule → model.Bridge.Air → d1sound.Values → d1sound.Base → fgred.Ledger → ... → Base → AspisV2.Funs`. The theorem itself uses only `[propext, Classical.choice, Quot.sound]`.

Consequently, `pin5_campaign_privacy_130_rustSkipOnPole` does not formally depend on `CopyHelperRefine5` or `prove_f5w24_attempt_refines_wire_of_valid`. Both `Prover5End.lean:37` ("for the translated 138-link `V2.Helper3.rustActOf` active function matching `CopyHelperRefine5`") and `PROVER5.md:39` imply a stronger connection than the import graph carries; connecting the translated prover to the campaign privacy theorem remains open. As a minor documentation discrepancy, `Prover5End.lean:39` writes `Wire.ownerPrivacy130` while `Priv3End.lean:34` applies `Wire.Joint.ownerPrivacy130`.

## 4. Absence of `pair_leaf_compress_24` from the prover translation

Checking both the PIN-5 prover Rust tree and the extracted `AspisV2Prover/Funs.lean` (`6dd16b61...`) confirms:

- `pair_leaf_compress_24` is defined in `crates/aspis-statement/src/poseidon24.rs:397` (`PAIR_LEAF_COMPRESSION_TWEAK = M31(0x4153_1006)` at line 259) and called only by `PairLeafWitness24::leaf_digest` (`crates/aspis-statement/src/pool_v1/f5w24_types.rs:739`), which runs outside `f5w24_prover::prove_f5w24_with_ranks` (line 1866 accepts an already-constructed `&Trace24`).
- Trace construction (`crates/aspis-statement/src/pool_v1/f5w24_trace.rs:188`) writes `pre[23] = PAIR_LEAF_COMPRESSION_TWEAK` directly and is also outside the prover extraction root.
- The AIR constraint encoding Option B3 pair-leaf compression (`crates/aspis-statement/src/pool_v1/f5w24_terminal.rs:172`) is present inside `AspisV2Prover/Funs.lean:14713-14755` (`add_schedule_lanes_24`, using `in_leaf_init`, `out_leaf_init`, `pair_leaf_init`, `out_leaf_occ`, `lane22_adj`, and `lane23_tweak`).

Therefore, the absence of `pair_leaf_compress_24` itself from `AspisV2Prover/Funs.lean` is expected for the chosen extraction root. The missing piece inside `prover-refine5` is that `add_schedule_lanes_24` is never refined because `terminal_f5w24` is abstracted behind `hterm : TerminalF5W24Spec pub termFn`, and `pair_leaf_init`, `PAIR_LEAF`, and `add_schedule_lanes_24` have zero hits across `docs/v2-128/prover-refine5/`.

## 5. Reproduction, clean rebuild, `strace`, and `#print axioms` (**measured**)

1. **Staging.** Running `docs/v2-128/port5b/stage.py --compiled-only` against the pinned V2-PIN-5 raw emissions (`AspisV2/Funs.lean` `323ccaad...`, `AspisV2Prover/Funs.lean` `6dd16b61...`) into fresh empty directories produced `1,209` verified files (`0` mismatches) without `--with-prover5`, and `1,238` files (`1,209` verified plus `29` `prover-refine5`, `0` mismatches) with `--with-prover5`. Comparing the `1,209` base files against the existing `port5b-r2` source directory on `BUILD_HOST` showed `0` diffs.
2. **Clean capped rebuild.** In a new sibling workspace on `BUILD_HOST`, we placed the hash-verified `port5b-r2` `lib/` read-only on `LEAN_PATH` (together with `bchlink`, Aeneas/Mathlib, and Lean `v4.36.0-rc2`) and compiled all `29` `prover-refine5` modules from scratch into a fresh `lib/` directory inside `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `lean -j1 -M7000 -DElab.async=false`. Every module exited `0` with `0` swap and zero `sorryAx` warnings. Summed wall time across the `29` modules was `713.31 s`, and maximum peak RSS was `7,198,364 KiB` (`CommitC1C2Refine.lean`, `66.92 s`).
3. **`strace` and axioms audit.** Running `strace -f -e trace=openat` on a probe importing `Prover5End` and printing `#print axioms` for both end theorems exited `0` and opened `27` `.olean` files from our fresh `lib/` (`27/29`, omitting the two standalone sanity modules `CopyHelperPin5` and `TraceNoisePin5`), `1,007` from the read-only verified `port5b-r2` `lib/`, `183` from `bchlink`, `3,834` from Aeneas/Mathlib, `2,427` from the Lean toolchain, `0` outside those directories, and `0` from any other workspace. Both `#print axioms` outputs matched `docs/v2-128/prover-refine5/axioms.tsv` verbatim.
4. **Adversarial probe.** Compiling `adv_probe.lean` in the same capped scope exited `0` with zero errors and zero `sorryAx`, verifying `hrep_false`, `hparam_false`, `core_mem_drop_spec_trivial`, and `option_try_spec_trivial`.
5. **Cleanup.** Our temporary workspace on `BUILD_HOST` and local scratch staging files were deleted after recording these results.

## Required repairs before re-review

To make `prove_f5w24_attempt_refines_wire_of_valid` non-vacuous and aligned with its stated claims:

1. Restrict `hparam` to the actual OOD triple `(ood.z0, ood.z1, ood.z2)` and include `OnCircleF` (and `x ≠ -1`), or prove the rational parameterisation directly from `sample_ood_f_simul_refines`.
2. Restrict `hsum_zero` to the concrete noised `base_rows`, `d_rows`, `d_coeffs`, `h1_rows`, `h2_rows`, and transcript challenges produced on that attempt, and prove `SumcheckDeg27` from the actual constraint polynomial degree.
3. Restrict `hrep` (`VerifierReplaySpec`) to the actual assembled 64,472-byte prefix and its transcript-derived challenges (or discharge it from the verifier-side refinement modules).
4. Restore `isSha256 : O = sha256Real` in `V2.ProverRefine4.SingleOracle` (or document the weakened oracle contract explicitly), remove the redundant `CoreMemDropSpec`, `OptionTrySpec`, and vacuous `hder` tail, and refine `terminal_f5w24` / `add_schedule_lanes_24` (or keep `hterm` explicitly named as covering Option B3's `PAIR_LEAF_COMPRESSION_TWEAK`).
5. Prove byte-for-byte equality between `AttemptWireOk` and `V2.ZK3.Campaign.Seeded.Online.Wire.encode`, connect the 8-attempt prover loop to `V2.MultiRho3.campaignFrom`, and document clearly that `pin5_campaign_privacy_130_rustSkipOnPole` is currently a model-side theorem not yet linked to `prover-refine5`.
