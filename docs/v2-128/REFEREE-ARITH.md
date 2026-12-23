# Independent audit of ARITH (`docs/v2-128/arith/`)

Verdict: **ACCEPT WITH FIXES**. The arithmetic-agreement proof in `docs/v2-128/arith/` compiles cleanly against the pinned V2-PIN-5 translations, contains no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, or compiler-trust axioms, and removes both hash-oracle axioms (`aspis_prover.host_hashv` and `speed_kernels.sha256_fast.sha256`) from `aligned_exact`, `discrepancy_eq_zero`, and `comparison_zero`. The committed-spend theorem `actualSpend` derives all four outer hash arguments from an accepting pool execution without free argument parameters. Four fixes are required before treating `ARITH.md` and `arith/` as an accurate closure record: the staged `Reserve.reserve_eq` premise is far stronger than `TryReserveExactSpec` and claims guaranteed allocation success for up to `2^25` elements of any type; `validate_delivery_carrier_err` contains a vacuous disjunct and `PreRollbackCall` remains an assumed inductive premise rather than a theorem about failing pool executions; `arith/check.sh` skips the 22 generated modules when verifying source digests; and `ARITH.md` omits `valid`, `budget`, and the distinction between `R3.FieldOrder.layout` and `traceOrder` from its opening summary.

Target not yet established. The project target remains more than 128 bits of classical security without grinding, with verification and pool settlement in one Solana transaction after proof staging within 1,300,000 CU. The proofs audited here remain conditional on the premises catalogued below, on the random-oracle model, and on correspondence between the Aeneas-translated Lean functions and the compiled SBF and WebAssembly artefacts.

## Statement audit and event `E`

The top-level theorems in [ArithBound.lean](arith/ArithBound.lean) are `aligned_exact`, `discrepancy_eq_zero`, and `comparison_zero`. All three apply to the restated `Bound15` module (`OrderedBound15.lean`), which [stage.py](arith/stage.py) generates by replacing the permutation `traceOrder` in [Bound15.lean](coupling15/Bound15.lean) and [Campaign15.lean](coupling15/Campaign15.lean) with the concrete expansion order `R3.FieldOrder.layout`. By `acceptedConflict` in [ArithSeparation.lean](arith/ArithSeparation.lean), the original `traceOrder` disagrees with `R3.FieldOrder.layout` on accepted inputs. The discrepancy theorem therefore proves `Pr(E) = 0` for the restated event under `R3.FieldOrder.layout`, matching the order in which `AspisV2Prover` consumes field draws (`FieldValues.lean`), and does not discharge the original `traceOrder` discrepancy in `coupling15/Bound15.lean`.

In `OrderedBound15.lean`, the discrepancy event `E` is

```lean
def discrepancy := avg keys fun x => Honest.chance (coins (S x) nMax) fun z =>
  sampled e₀ R3.FieldOrder.layout (H x z) (R x) (client x) z.2 ∧
    ¬ Ordered.aligned e₀ lo hi (H x z) (R x) (rust x) (client x) z.2
```

Here `S x` is `table e₀ R3.FieldOrder.layout D pay valid client extra x`, a finite superset of reachable model inputs together with `extra x`; `coins (S x) nMax` samples a uniform oracle table on `S x` and `nMax = 2^20` independent uniform 32-byte master seeds; `H x z` is `Fourteen.Adaptive.oracle S x z`; `sampled` asserts that private sampling succeeds at every payment node along `client x`; and `Ordered.aligned` asserts that at every `.pay j f` node reachable by feeding `Fourteen.Adaptive.model e₀ R3.FieldOrder.layout h q j (s 0)` into the client tree, every live attempt `i : Fin 8` satisfies `V2.Coupling.Fifteen.arithmetic`. `aligned_exact` proves `Ordered.aligned` deterministically for every oracle `h`, client tree `t`, and seed tuple `s`, without assuming `sampled`. `discrepancy_eq_zero` therefore makes the negated conjunct identically false and obtains zero by pointwise contradiction rather than by bounding a failure probability.

This statement covers the Aeneas-translated `AspisV2Prover` model driven by `Client.drive` in an idealised lazy random-oracle experiment. It does not cover compiled SBF or WebAssembly binaries, concrete SHA-256, timing channels, delivery failures, storage faults, or concurrency anomalies outside `Client.linked` and `Client.stored`.

The hypotheses of `aligned_exact` and `discrepancy_eq_zero` do not assume the conclusion (`arithmetic`), and they are satisfiable in the abstract reference library model (`V2.Prover11.reference_ok` in [Contracts11.lean](prover11/Contracts11.lean)). The hypotheses `hbuilt`, `htrans`, and `hfp` constrain only the public statement encoding, canonical trace entries, `validate_transition_24`, and the 16-byte domain fingerprints; `hlive12` states only that attempt `i` is live after earlier rejections and successful draws. By contrast, `comparison_zero` accepts `Client.built`, `Client.linked`, and `Client.stored` for arbitrary hooks `a x z`, so the agreement between parallel workers, the reservation file, and the sequential prover model is carried as an explicit premise on `a x z` rather than proved inside `arith/`.

### How `comparison_zero` feeds the 130.24-bit privacy bound

`OrderedBound15.comparison` calls `Compare15.wallet` and `Compare15.balancedBound`, which imports `owner_campaignBound_enclosure` (`620901 / 10^45`). Substituting `discrepancy_eq_zero` into `Ordered.comparison` yields

```lean
Close (real client driven by Client.drive) (simulation e₀ keys pay client)
  (620901 / 10^45 + 1 / 2^211)
```

where `Close p q d` bounds `|yes (p.bind test) - yes (q.bind test)| ≤ d` for every randomised binary test `test` observing the retained key and client output, and `simulation` runs `Fourteen.Adaptive.ideal` using only public payment statements, a lazy uniform random oracle, and uniform `Rest` and `Trial.Pool` draws with eight retries under `StrictRank.check12`. In exact arithmetic, `-log2(620901 / 10^45) = 130.2427605402452` bits and `-log2(620901 / 10^45 + 2^-211) = 130.2427605402452` bits (the `2^-211 ≈ 3.04 × 10^-64` seed-collision term affects the binary logarithm only past the 24th decimal place). [V2-PIN-5.md](V2-PIN-5.md) reports `130.242761971634553` bits for the unrounded rational `D(2^20, 2^96)` satisfying `620900 / 10^45 < D < 620901 / 10^45`. The proved bound exceeds 128 bits conditionally on every remaining premise below and on the random-oracle model.

### Hash abstraction check

[ArithDecision.lean](arith/ArithDecision.lean) defines a metaprogram `abstractHashArith11` inside `run_cmd` that rewrites `aspis_prover.host_hashv` and `speed_kernels.sha256_fast.sha256` to explicit parameters `(host fast)` using `addDecl (.thmDecl ...)`. Because every generated declaration is checked by the Lean kernel, this step introduces no axioms. `openPinnedAt11_of_stdLib` instantiates those parameters with `V2.Coupling.host H` and `V2.Coupling.fast H` from [Running.lean](coupling/Running.lean), which return `Result.ok (block (H (keyBytes parts)))` and `Result.ok (block (H (ProverRefine2.bytes input.val)))` respectively. Neither `host_hashv` nor `sha256` appears in the axiom list of `aligned_exact`, `discrepancy_eq_zero`, or `comparison_zero`. `OptionTrySpec` is proved unconditionally as `optionTry_ok` in [AttemptFacts6.lean](prover-refine5/AttemptFacts6.lean).

## Classification of remaining premises

Every premise appearing in `aligned_exact`, `discrepancy_eq_zero`, `comparison_zero`, `actualSpend`, and `actualHistory_replay` is classified below as **derivable** (discharged by an existing proof or directly from the definition), **adopted std row candidate** (value preservation only, without asserting heap-allocation success), or **explicit named premise** (asserts allocation success, external metadata, client-side execution, cryptographic/SDK behaviour, or rollback logging).

### Prover and client premises

| Premise | Where defined | Classification | Notes |
|---|---|---|---|
| `Client.built` | `coupling15/Hooks15.lean:29` | Explicit named premise | Asserts `buildInput` returns `some (rust x j)`, `encode_public_bytes` matches `Wire.statement (pay x j)`, and all 27 × 1,024 trace cells are canonical `< 2^31 - 1` matching `valid`. `aligned_exact` uses only the latter two clauses. |
| `Client.linked` | `coupling15/Hooks15.lean:30` | Explicit named premise | Asserts worker executions match `Worker.run plan (jobs ...)` and `serial (jobs ...) = trial ...`. Tracked in `clientproof*`. |
| `Client.stored` | `coupling15/Hooks15.lean:32` | Explicit named premise | Asserts exclusive reservation-file access preserves invariant `valid` and equals `reserve H d k` (including checksum inputs). Tracked in `clientproof*`. |
| `TransitionOK` | `arith/stage_terminal.py:57` | Explicit named premise | Requires `live_snapshot.pool`, `deployment_domain`, and `validate_transition_24` to succeed. Not encoded by `encode_public_bytes`. |
| `hfp` (`pinnedFingerprints`) | `arith/ArithBound.lean:40,83,124` | Explicit named premise | Requires `(pay x j).fingerprints = pinnedFingerprints`. Not encoded by `encode_public_bytes`. |
| `valid` (`ValidTrace`) | `arith/ArithBound.lean:35,77,112` | Explicit named premise | Assumes every payment input carries a valid witness trace for `Payment.Pin3.relation`. |
| `budget : r ≤ rMax` | `arith/ArithBound.lean:128` | Explicit named premise | Bounds client request depth for `Owner.campaignBound`. Omitted from `ARITH.md`'s opening summary. |
| `large` / `small` (`SharedLoPoints.new`) | `arith/ArithBound.lean:38-39,85-86,126-127` | Explicit named premise | Asserts `SharedLoPoints.new` succeeds on `1024#usize` and `256#usize` (depends on allocation and `rev32`). |

### The sixteen `RustStdLib` contracts

| Contract | Source | Classification | Notes |
|---|---|---|---|
| `ArrayLess` | `prover7/Contracts7.lean:43` | Adopted std row candidate | Pure `[u64; 4]` lexicographic comparison, no allocation. |
| `Contains` | `prover7/Contracts7.lean:47` | Adopted std row candidate | Pure `Range<usize>::contains`, no allocation. |
| `Zeroizing` | `prover7/Contracts7.lean:55` | Adopted std row candidate | Wrapper over `[u8; 32]`, no heap allocation. |
| `Truncate` | `prover7/Contracts7.lean:72` | Adopted std row candidate | In-place length shrink (`Vec::truncate`), no allocation. |
| `Clear` | `prover7/Contracts7.lean:76` | Adopted std row candidate | In-place clear (`Vec::clear`), returns empty `Vec`; Aeneas drops capacity. |
| `IsErr` | `prover7/Contracts7.lean:80` | Adopted std row candidate | Pure pattern match on `Result::is_err`, no allocation. |
| `Sort32` | `prover7/Contracts7.lean:84` | Adopted std row candidate | In-place `slice::sort_unstable` on `u32`, permutation and sortedness only. |
| `Dedup32` | `prover7/Contracts7.lean:88` | Adopted std row candidate | In-place `Vec::dedup` on `u32`, no allocation. |
| `Reverse32` | `prover7/Contracts7.lean:92` | Adopted std row candidate | Pure `u32::reverse_bits`, no allocation. |
| `Reverse8` | `prover7/Contracts7.lean:96` | Adopted std row candidate | Pure `u8::reverse_bits`, no allocation. |
| `IteratorAnySpec` | `prover8/Contracts8.lean:32` | Adopted std row candidate | Equality between `Iterator::any` default method and Aeneas `loop` `runAny`; no allocation. |
| `SliceSortUnstableU16Spec` | `prover11/Contracts11.lean:13` | Adopted std row candidate | In-place `slice::sort_unstable` on `u16`, permutation and sortedness only. |
| `VecDedupSpec` | `prover11/Contracts11.lean:20` | Adopted std row candidate | In-place `Vec::dedup` on `u16`, no allocation. |
| `FreshInsert` | `prover7/Contracts7.lean:51` | Explicit named premise | Asserts `BTreeSet::default` and inserting one element into the empty set both succeed (heap allocation). |
| `Box27` | `prover7/Contracts7.lean:60` | Explicit named premise | Asserts `Vec::into_boxed_slice` and `TryFrom<Box<[T]>> for Box<[T; 27]>` succeed (`into_boxed_slice` can reallocate when capacity exceeds length). |
| `Reserve` | `arith/stage_geometry.py:14-22` | Explicit named premise | **Staged premise broadened.** Asserts `l.reserve v n = .ok (.Ok (), v)` for every type `T : Type` with `v.len + n ≤ 2^25` (verified directly by `#check @V2.Prover7.Reserve.reserve_eq`). On `BaseColumn = [u32; 1024]` (4 KiB), `2^25` elements would require 128 GiB, which no real allocator guarantees. `prover-refine5/Prover4Base.lean:48-68` defines the tighter `262,144`-byte `ReserveElemSize`-restricted `TryReserveExactSpec`. |

### Pool outer-argument and rollback premises

| Premise | Where defined | Classification | Notes |
|---|---|---|---|
| `sha : SHA (block ∘ H)` and `spec : agrees H` | `arith/ArithPoolOuter.lean:536` | Explicit named premise | Random-oracle syscall agreement for verifier adapter and pool `hashv`. |
| `AdoptedV1SdkRows24` | `arith/ArithPoolOuter.lean:544` | Explicit named premise | Adopted Solana SDK and account-borrowing contracts from `funds5p`. |
| `PreRollbackCall H rs` | `arith/ArithPoolRollback.lean:122` | Explicit named premise | Inductive record of pre-rollback `hashv` reads supplied as a hypothesis to `ActualHistory.rollback`, not derived from failing executions of the translated pool handlers. |
| `hret : ret.val = verVec.val` and `htry` | `arith/ArithPoolRollback.lean:89-92` | Explicit named premise | Used only by `binding_digest_agreement`, which proves output equality `(reply H d_adap).2 = (reply H f_pool).2` rather than input equality `d_adap = f_pool`. |
| `delivery_carrier_cases` | `arith/ArithPoolRollback.lean:20` | Derivable | Proved directly by unfolding `check_delivery_carrier_bytes_v1`. |

## Pool rollback audit (`ArithPoolOuter` and `ArithPoolRollback`)

`actualSpend` in [ArithPoolOuter.lean](arith/ArithPoolOuter.lean) legitimately removes the free outer-argument assumptions of `Outer15.spend` for committed spends. Unfolding `processAtW24 ... (.spend q)` recovers the exact delivery-carrier slice array `a_del`, marker seed key `b_mark`, adapter binding key `d_adap`, pool binding key `f_pool`, and verifier trail `l`.

[ArithPoolRollback.lean](arith/ArithPoolRollback.lean) does not achieve the corresponding closure for aborted transactions. In `validate_delivery_carrier_err` (lines 43–71), the first disjunct is `∃ rs, rs = [] ∧ Aborted rs`, which is logically equivalent to `True` (proved throughout by `Or.inl ⟨[], rfl, .begin⟩`), so the theorem makes no statement about the `hashv` calls executed on early-reject branches. Similarly, `ActualHistory.rollback` (lines 231–236) takes `∀ l ∈ ys, PreRollbackCall H l` directly as an assumption, and the `postVerifier` constructor takes `htrail`, `hsup_l`, `hsup_post`, and `hpost_len ≤ 2` as inputs. The docstring on `actualHistory_replay` (lines 256–258, claiming no unverified rollback assumptions) and the corresponding paragraph in `ARITH.md` overstate what is proved for aborted invocations.

## Required fixes

1. **Tighten `Reserve.reserve_eq` in [stage_geometry.py](arith/stage_geometry.py).** Replace the arbitrary-type `v.val.length + n.val ≤ 2 ^ 25` clause with the `262,144`-byte `ReserveElemSize`-restricted `TryReserveExactSpec` from `prover-refine5/Prover4Base.lean`, or update `ARITH.md` to state the broadened premise and its unsatisfiability for real allocators on large element types. Note that `ArithReplay.materials15_exact` already uses the tighter `TryReserveExactSpec` and `Ops11` only needs `(v.val.length + i.val) * 8 ≤ 262144`.
2. **Repair `ArithPoolRollback.lean` and align `ARITH.md`.** Remove the vacuous `∃ rs, rs = [] ∧ Aborted rs` disjunct from `validate_delivery_carrier_err`, and either derive `PreRollbackCall` from a syscall-instrumented semantics of failing pool instructions or revise the docstring of `actualHistory_replay` and `ARITH.md` to state plainly that pre-rollback syscall logs are assumed through `PreRollbackCall`.
3. **Close the `check.sh` staging gap.** [check.sh](arith/check.sh) currently runs only `ast.parse` on the Python staging scripts and skips the 22 generated modules when comparing SHA-256 digests against `runs.tsv` (`if os.path.exists(p):`). Extend it to regenerate and verify the staged modules when given `Funs.lean`, or state clearly that the default invocation validates only the 35 hand-written files.
4. **Update `ARITH.md`'s summary.** Explicitly note that `discrepancy_eq_zero` and `comparison_zero` concern the restated `OrderedBound15` event under `R3.FieldOrder.layout` rather than `traceOrder`, list `valid`, `budget : r ≤ rMax`, and the allocation-success clauses (`Reserve`, `FreshInsert`, `Box27`, `SharedLoPoints.new`), and distinguish the rounded bound `-log2(620901 / 10^45 + 2^-211) = 130.2427605402452` bits from `V2-PIN-5.md`'s unrounded `130.242761971634553` bits.

## Independent verification receipts

All checks below ran on the V2-PIN-5 worktree (base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`). Static scans found zero `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `native_decide`, or `ofReduceBool` across all 35 hand-written `.lean` files in `docs/v2-128/arith/` (the only two `partial def` declarations are the kernel-checked `run_cmd` metaprograms `abstractHashArith` and `abstractHashArith11`), and zero `sorryAx`, `ofReduceBool`, or `Lean.trustCompiler` entries in `axioms.tsv`.

- `bash docs/v2-128/pin_check5.sh .`: 38 passed, 0 failed.
- `bash docs/v2-128/arith/check.sh`: exit 0 (57 `runs.tsv` entries with exit 0 and swap 0, 205 `axioms.tsv` declarations with zero `sorryAx`; note that the script skips the 22 generated modules locally).
- Fresh staging of `docs/v2-128/arith/stage_replay.py` (with `--check`) and `stage.py` on `BUILD_HOST` against pinned `AspisV2Prover/Funs.lean` (`6dd16b61...`): 56/56 present source digests matched `runs.tsv` (only `ArithTerminal`, staged by `stage_terminal.py`, was reused from the same-pin `arith2` object directory after verifying identical `Funs.lean` hashes `323ccaad...`, `6dd16b61...`, and `5b6689ea...`).
- Sequential single-file recompilation on `BUILD_HOST` in fresh scratch object directory (deleted after verification), each module inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `timeout 180 lake env lean -j1 -M7000 -DElab.async=false`:

| Metric | Measured value |
|---|---|
| Modules recompiled (`ArithPrefix` through `ArithOpening`, 18 `Replay*`, `ArithReplay*`, `ArithPublicBytes`, `ArithDecision`, `ArithPoolOuter`, `ArithPoolRollback`, `ArithBound`) | 39 |
| Non-zero exits / swap events / `sorryAx` / `ofReduceBool` / `trustCompiler` | 0 / 0 / 0 / 0 / 0 |
| Total wall time (39 modules) | 446.92 s |
| Peak RSS (`ArithOpening`, 47.91 s) | 6,828,972 KiB (6.51 GiB) |
| `ArithCommit` wall time / peak RSS | 61.30 s / 6,715,444 KiB (6.40 GiB) |
| `ArithReplayQueries` wall time / peak RSS | 42.31 s / 5,687,348 KiB (5.42 GiB) |
| `ArithReplay` wall time / peak RSS | 24.44 s / 5,995,616 KiB (5.72 GiB) |
| `ArithDecision` wall time / peak RSS | 7.67 s / 5,504,892 KiB (5.25 GiB) |
| `ArithPoolOuter` wall time / peak RSS | 4.88 s / 4,805,560 KiB (4.58 GiB) |
| `ArithPoolRollback` wall time / peak RSS | 2.13 s / 4,747,436 KiB (4.53 GiB) |
| `ArithBound` wall time / peak RSS | 2.17 s / 4,982,596 KiB (4.75 GiB) |

Fresh `#print axioms` output from `ArithBound` matched [axioms.tsv](arith/axioms.tsv) with zero extra and zero missing axioms on all four declarations: `aligned_exact` (36), `discrepancy_eq_zero` (36), `comparison_zero` (36), and `actualHistory_replay` (83). A direct Lean `#check @V2.Prover7.Reserve.reserve_eq` against the compiled `ArithBound.olean` confirmed the broadened `v.len + n ≤ 2^25` arbitrary-type contract.

## Where this comes from

This audit covers `docs/v2-128/ARITH.md` and `docs/v2-128/arith/` on branch `v2-128-refarith` (base revision `8b4c4f82ac1ef4e59cdc2576605e9bae82b78d7f`, V2-PIN-5). All build-host scratch directories created for this audit were deleted upon completion; no existing workspace object caches were modified.
