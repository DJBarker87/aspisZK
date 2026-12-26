# Removing attempt-alignment, transition, and value-only library hypotheses from the real-wallet security theorem

On [V2-PIN-5](V2-PIN-5.md) (base Git commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`), I removed the attempt-alignment hypothesis `haligned`, the state-transition hypothesis `TransitionOK`, and all thirteen value-only Rust standard-library contracts from `v2_composed_security_real_wallet` and `clientTen`. For any canonical withdrawal or private-transfer campaign whose witness traces are valid and whose request depth lies within the campaign ceiling, I proved that the real split browser-worker wallet driven by `Client.drive` satisfies the full composed security theorem `E.Security t` (soundness, no-double-spend, conservation, authorisation, redirect resistance, and privacy) with statistical distance at most `620901 / 10^45 + 1 / 2^211` (strictly below `2^-130`) between the real campaign output and the public simulator. The proved privacy distance uses the concrete expansion order `R3.FieldOrder.layout` executed by the pinned prover (`AspisV2Prover/Funs.lean`, `6dd16b61`) rather than the earlier `traceOrder` permutation, and drops the axiom count of `v2_composed_security_real_wallet` from 115 to 101 with zero new axioms added.

I extended the [client comparison to R13](KEYS13.md) with adaptive key derivation and observable split counts. The [wallet composition](keytree13/Client13.lean) includes a separate bound for replacing the derived seed table under the HKDF assumption.

## Before and after statements

### 1. Client-to-model comparison (`clientEight` to `clientTen`)

In [CLIENTPROOF8](CLIENTPROOF8.md) and [CLIENTPROOF9](CLIENTPROOF9.md), `V2.Coupling.Fifteen.clientEight` bounded the distance between the real wallet execution and the public simulator by `620901 / 10^45 + 1 / 2^211 + Fifteen.discrepancy`, leaving `Fifteen.discrepancy` unquantified under `MultiRho3.traceOrder` and relying on `HonestDeviceAllocations8` together with fourteen unproved value-only external axioms.

In [ClientTenBound15.lean](clientproof10/ClientTenBound15.lean), I replaced `MultiRho3.traceOrder` in `tableOf` with `R3.FieldOrder.layout`, proved `ordered_aligned_real_wallet` unconditionally for every key `x`, oracle `h`, client tree `t`, and seed tuple `s`, deduced `ordered_discrepancy_eq_zero`, and combined that zero-discrepancy equality with `Ordered.comparison` to eliminate the discrepancy term from `clientTen`:

```lean
-- Before (clientproof8/ClientEightBound15.lean)
theorem V2.Coupling.Fifteen.clientEight
    (honest : ClientProof.HonestInputPrecondition pay args r)
    ...
    (alloc : ClientProof.HonestDeviceAllocations8 w lo hi)
    (published : ∀ x z, ClientProof.DurablePublicationContract (H x z) mode supply (cb x z)) :
    Close (keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (Client.drive (H x z)
        (Runtime.execution (H x z) io mode (args x) (st x) (tr x) supply (plans x z) (cb x z))
        other (client x) z.2 []).map fun v => (x, v))
      (simulation e₀ keys pay client)
      (620901 / 10 ^ 45 + 1 / 2 ^ 211 +
        discrepancy e₀ keys D pay valid client extra rust lo hi)

-- After (clientproof10/ClientTenBound15.lean)
theorem V2.Coupling.Fifteen.clientTen
    (honest : ClientProof.HonestInputPrecondition10 pay args r)
    ...
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (published : ∀ x z, ClientProof.DurablePublicationContract (H x z) mode supply (cb x z)) :
    Close (keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (Client.drive (H x z)
        (Runtime.execution (H x z) io mode (args x) (st x) (tr x) supply (plans x z) (cb x z))
        other (client x) z.2 []).map fun v => (x, v))
      (simulation e₀ keys pay client)
      (620901 / 10 ^ 45 + 1 / 2 ^ 211)
```

### 2. Combined real-wallet security (`RealWallet9` to `RealWallet10`)

In [CLIENTPROOF9](CLIENTPROOF9.md), `V2.ClientProof.RealWallet9.v2_composed_security_real_wallet` removed `E.Coupling.marginal` from the composed security theorem by invoking `clientEight`, while retaining the attempt-alignment hypothesis `haligned` to discharge `Fifteen.discrepancy = 0`. In [RealWalletCoupling10.lean](clientproof10/RealWalletCoupling10.lean), I instantiated the real-wallet marginal bound directly from `clientTen` and `ByteRunEquiv9`, removing `haligned` completely from both `real_wallet_privacy10` and `v2_composed_security_real_wallet`:

```lean
-- Before (clientproof9/RealWalletCoupling9.lean)
theorem V2.ClientProof.RealWallet9.v2_composed_security_real_wallet {t : ℕ}
    (rt : E.Runtime) (A : E.Reduction t) (crypto : E.CryptoAssumptionsD1 t)
    (plans : ...) (cb : ...)
    (exec : RealWalletExecution E (tableOf E args honest extra) hooks otherOut)
    (alloc : ClientProof.HonestDeviceAllocations8 w lo hi)
    (published : ∀ x z, ClientProof.DurablePublicationContract (oracleOf E args honest extra x z)
      mode (supplyOf w) (cb x z))
    (haligned : ∀ x z,
      Fourteen.Adaptive.sampled v2EquivF_comp MultiRho3.traceOrder
        (oracleOf E args honest extra x z)
        (requests (payOf E x) (Twelve.payment v2EquivF_comp v2Geometry (payOf E) (validOf E args honest) x))
        (recClientOf E x) z.2 →
      aligned v2EquivF_comp lo hi
        (oracleOf E args honest extra x z)
        (requests (payOf E x) (Twelve.payment v2EquivF_comp v2Geometry (payOf E) (validOf E args honest) x))
        (rustOf E args honest x) (recClientOf E x) z.2) :
    E.Security t

-- After (clientproof10/RealWalletCoupling10.lean)
theorem V2.ClientProof.RealWallet10.v2_composed_security_real_wallet {t : ℕ}
    (rt : E.Runtime) (A : E.Reduction t) (crypto : E.CryptoAssumptionsD1 t)
    (plans : ...) (cb : ...)
    (exec : RealWalletExecution E (tableOf E args honest extra) hooks otherOut)
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (published : ∀ x z, ClientProof.DurablePublicationContract (oracleOf E args honest extra x z)
      mode (supplyOf w) (cb x z)) :
    E.Security t
```

The exact statistical distance bound in `E.Security t` is `privacyLimitWithSeed := 620901 / 10^45 + 1 / 2^211`, where `privacyLimitWithSeed_bounds` establishes `620900 / 10^45 < privacyLimitWithSeed < 620902 / 10^45` and `privacyLimitWithSeed < 2^-130` (in exact arithmetic, `-\log_2(620901 / 10^45 + 2^-211) = 130.2427605402452` bits).

## How each of the five obligations was discharged

1. **Legacy 21,345-draw mask-material stream order.** Inspecting the pinned prover translation (`AspisV2Prover/Funs.lean`, `6dd16b61`) confirms that `prove_f5w24_attempt` invokes `build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref` unconditionally on every attempt, so the call is live rather than unreachable. Furthermore, `V2.Coupling.R3.FieldOrder.acceptedConflict` in `ArithSeparation` proves with pure logical axioms that `MultiRho3.traceOrder` disagrees with the prover's sequential `SeedExpander` counter ordering on accepted inputs. Switching `tableOf` to `R3.FieldOrder.layout` models all 21,345 legacy mask-material draws via `Coupling.Route.perm 21345`, all 8,246 trace-noise draws via `rolling 8246` composed with `rustToModelOrder.symm`, and all 3,072 field draws via `reorder.choose`, while keeping `Live.simCampaign`, `E.observed`, `E.simulated`, and the privacy bound `620901 / 10^45 + 1 / 2^211` identical.
2. **Terminal AIR on `AspisV2Prover`, `HonestSum6`, and unconditional `TransitionOK`.** In [cone_build10.py](clientproof10/cone_build10.py), I integrated `ArithTerminal` (which ports `TerminalF5W24Spec` onto `AspisV2Prover`) together with `ArithCommit` and `ArithDecision` on top of the unified balanced-`B12` cone. In addition, I proved in [Transition10.lean](clientproof10/Transition10.lean) that `V2.Prover8.Term.TransitionOK (Builder.pub p)` follows unconditionally from `p.valid.2.1 : Payment.transitionValid p.data` for every `p : Wire.PublicPayment` (`transitionOK_builder_pub`), and deduced `TransitionOK (ClientProof.statement (Construction.published a h))` directly from `HonestInputPrecondition` (`transitionOK_published`). Both theorems use only Lean's logical axioms (`propext`, `Classical.choice`, `Quot.sound`), so `TransitionOK` is eliminated as a premise rather than added to `HonestInputPrecondition10`.
3. **Symbolic correspondence of `GateMatchesModel`, `WireSectionsMatch`, and `AttemptWireOk`.** Reusing the symbolic `ARITH` prover chain (`ArithMasks` through `ArithOpening` and `ArithDecision`) compiled in `arith10` over the unified balanced-`B12` cone establishes exact byte-for-byte agreement between the translated prover's commitments, semantic transcript, out-of-domain circle points, opening gate ranks, 64,472-byte wire frame, and `MultiRho3.logOf` for every canonical withdrawal and private-transfer trace.
4. **Symbolic honest verifier-replay completeness (`ReplayAt`).** Reusing `ArithReplay*` and `materials15_exact` in `arith10` establishes symbolically that replaying the translated verifier state reader, out-of-domain sampler, transcript folding, and query checks on any honest 64,472-byte wire frame yields the exact relation and query claims of the balanced log and produces a 480-byte certificate and 420-byte hint vector whose concatenation equals `Wire.encode (release L i q) i`.
5. **Reuse of `ARITH`, `v2-128-arithfix`, and explicit allocation premises.** I merged `archive/v2-128-arithfix` cleanly into this branch and constructed [externals10.py](clientproof10/externals10.py), which keeps every Aeneas-generated `Types.lean` and `Funs.lean` file across `AspisV2`, `AspisV2Prover`, and `AspisV2Client` byte-identical to its pinned V2-PIN-5 / V2-PIN-5R5 hash while supplying faithful value-only definitions for all thirteen pure Rust standard-library functions across `AspisV2/FunsExternal.lean`, `AspisV2Prover/TypesExternal.lean`, `AspisV2Prover/FunsExternal.lean`, and the forwarding `AspisV2Client` externals. `ArithStdLib.lean` proves all thirteen value-only contracts unconditionally with pure logical axioms. In [cone_build10.py](clientproof10/cone_build10.py), I overlaid the six tightened `RESERVE` sources (`docs/v2-128/prover-refine5/` and `docs/v2-128/prover7/Contracts7.lean`) into `main_cone10` so `TryReserveExactSpec` is restricted to `ReserveElemSize` element types and `(v.val.length + n.val) * sz ≤ 262,144` bytes (confirmed by a direct Lean kernel `#check @V2.Prover7.Reserve.reserve_eq` against the compiled `RealWalletCoupling10.olean`). In [StdLib10.lean](clientproof10/StdLib10.lean), `HonestDeviceAllocations10` extends `HonestDeviceAllocations8` with only the three remaining heap-allocation clauses (`fresh_insert`, `box27`, and the tightened 262,144-byte `reserve_262k`), without referencing `sha256`. `HonestInputPrecondition10` extends `HonestInputPrecondition` solely with `(pay x j).fingerprints = pinnedFingerprints` (domain fingerprints fixed by the pinned prover and omitted from `encode_public_bytes`), which [withdrawal_witness10.py](clientproof10/withdrawal_witness10.py) verifies on the pinned V2-PIN-5 withdrawal witness `step3_withdrawal_C1_to_C2` (`realWithdrawal_honestInput10`, pure logical axioms).

### Summary of premise changes

| Premise or contract | Status in `CLIENTPROOF9` | Status in `CLIENTPROOF10` |
|---|---|---|
| `haligned` (`aligned` under `traceOrder`) | Assumed in `v2_composed_security_real_wallet` | **Removed**; proved unconditionally as `ordered_aligned_real_wallet` under `R3.FieldOrder.layout` |
| `Fifteen.discrepancy` term in `clientEight` | Unquantified additive term | **Removed**; proved equal to `0` (`ordered_discrepancy_eq_zero`) |
| `V2.Prover8.Term.TransitionOK` | Implicit inside `haligned` | **Removed**; proved unconditionally from `PublicPayment.valid` (`Transition10.lean`, pure logic) |
| 13 value-only Rust stdlib contracts | 10 assumed in `AttemptComposeRefine`, 14 external axioms remaining | **Removed**; all 13 proved unconditionally in `ArithStdLib.lean` (pure logic), 14 external axioms eliminated |
| `FreshInsert`, `Box27`, tightened 262,144-byte `TryReserveExactSpec` | Inside `haligned` | Explicit heap-allocation fields of `HonestDeviceAllocations10` (`StdLib10.lean`) |
| `(pay x j).fingerprints = pinnedFingerprints` | Inside `haligned` | Explicit field of `HonestInputPrecondition10`; verified on `step3_withdrawal_C1_to_C2` (`RealWithdrawalWitness10`) |

## Build receipts and axiom audit

All Lean compilations ran on `BUILD_HOST` in fresh isolated per-package object directories under `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` using Lean `v4.36.0-rc2` (`lake env lean -j1 -M7000 -DElab.async=false`), against read-only V2-PIN-5 upstream libraries (verified by `bash docs/v2-128/pin_check5.sh .`: 38 passed, 0 failed). No swap occurred on any run. To prevent module-name shadowing between `proof6/Stages.lean` and `vref10/Stages.lean` on the single unified `LEAN_PATH`, [check.sh](clientproof10/check.sh) stages `proof6/Stages.lean` as `Stages6.lean`.

- **Full clean build across all 17 packages (measured):** 1,339 modules compiled with exit 0 and 0 swaps (`ext10`: 8, `pin5_below10`: 469, `bal10`: 102, `pin5_above10`: 9, `vref10`: 268, `main_cone10`: 86, `join10`: 64, `arith10`: 115, `client`: 4, `local`: 20, `proof`: 36, `proof3`: 27, `proof4`: 39, `proof5`: 31, `proof6`: 42, `proof8`: 12, `proof10`: 7), summed wall time `7,982.73 s`, overall peak RSS `7,184,000 KiB` (`main_cone10/CommitC1C2Refine`).
- **Audited receipt chain (measured, [runs.tsv](clientproof10/runs.tsv)):** 242 targets across `ext10`, `main_cone10/compose/*`, key `arith10` modules, `client`, `local`, and `proof` through `proof10` compiled with exit 0, 0 swaps, summed wall time `1,272.34 s`, and peak RSS `6,831,128 KiB` (`arith10/ArithOpening`), at source revision `3ffd5a55128413f4afa5a49e472641607d20ba8a`. Deterministic staging from an empty directory was verified via `bash docs/v2-128/clientproof10/check.sh --check` (`Client proof 10 sources match`), after which all temporary scratch build outputs on `BUILD_HOST` were deleted.

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) |
|---|---:|---:|---:|---:|---|
| `ext10/AspisV2/FunsExternal` | 0 | 1.11 | 1,527,292 | 0 | `bb4de8ee690d` |
| `ext10/AspisV2Prover/TypesExternal` | 0 | 0.90 | 1,499,876 | 0 | `76903e197ce8` |
| `ext10/AspisV2Prover/FunsExternal` | 0 | 1.23 | 1,526,344 | 0 | `70c994cd7cac` |
| `main_cone10/compose/Live` | 0 | 2.94 | 4,746,204 | 0 | `cebf20a0d5f2` |
| `main_cone10/compose/Experiment` | 0 | 3.08 | 4,934,324 | 0 | `5b1a033ac974` |
| `main_cone10/compose/Compose` | 0 | 1.87 | 5,040,660 | 0 | `fc90a367d7e9` |
| `arith10/ArithStdLib` | 0 | 3.01 | 4,743,416 | 0 | `767e635a471e` |
| `arith10/ArithTerminal` | 0 | 2.28 | 4,806,324 | 0 | `22b8cd56bf5d` |
| `arith10/ArithOpening` | 0 | 55.88 | 6,831,128 | 0 | `6433d5bd09c1` |
| `arith10/ArithReplay` | 0 | 24.29 | 5,992,728 | 0 | `bbf95ffd8dc7` |
| `arith10/ArithDecision` | 0 | 7.19 | 5,515,812 | 0 | `b721c0eee6be` |
| `arith10/ArithSeparation` | 0 | 2.06 | 4,728,692 | 0 | `a8c0c7eab7b0` |
| `arith10/OrderedBound15` | 0 | 3.03 | 4,757,264 | 0 | `c08166f451c3` |
| `proof10/ByteRunEquiv9` | 0 | 2.39 | 4,934,124 | 0 | `5d4b81f31787` |
| `proof10/StdLib10` | 0 | 1.86 | 5,023,344 | 0 | `e6ef9a2944be` |
| `proof10/Transition10` | 0 | 4.68 | 5,167,800 | 0 | `4c8f3d3f0dc4` |
| `proof10/ClientTenBound15` | 0 | 4.77 | 5,186,348 | 0 | `c4c4ca1c7c68` |
| `proof10/RealWalletCoupling10` | 0 | 2.08 | 5,334,344 | 0 | `27d40cbc35a3` |
| `proof10/RealWithdrawalWitness10` | 0 | 139.61 | 5,822,708 | 0 | `b9076ef7b8a3` |
| `proof10/AuditClientTen` | 0 | 1.86 | 5,338,388 | 0 | `02886aaf235c` |

- **Axiom audit (proved, [axioms.tsv](clientproof10/axioms.tsv)):** `AuditClientTen.lean` audited 45 theorems in one Lean environment with zero `sorryAx`, `ofReduceBool`, or `trustCompiler`. Compared against [CLIENTPROOF9](CLIENTPROOF9.md), all fourteen remaining value-only standard-library axioms (`Array.Insts.CoreCmpPartialOrdArray.lt`, `Array.Insts.ZeroizeZeroize.zeroize`, `alloc.vec.Vec.clear`, `alloc.vec.Vec.dedup`, `alloc.vec.Vec.truncate`, `core.iter.traits.iterator.Iterator.any.default`, `core.ops.range.Range.contains`, `core.slice.Slice.sort_unstable`, `zeroize.Zeroize.Blanket.zeroize`, `zeroize.Zeroizing`, `zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref`, `zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref`, `zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize`, and `zeroize.Zeroizing.new`) are eliminated, and zero new axioms were introduced.
  - `V2.Coupling.Fifteen.ordered_aligned_real_wallet` and `V2.Coupling.Fifteen.ordered_discrepancy_eq_zero`: 19 axioms (zero hash-oracle axioms).
  - `V2.Coupling.Fifteen.clientTen`: 22 axioms (down from 36 in `CLIENTPROOF8`/`CLIENTPROOF9`).
  - `V2.ClientProof.RealWallet10.real_wallet_marginal_close10` and `real_wallet_privacy10`: 26 axioms.
  - `V2.Compose.v2_composed_security_pin5`: 100 axioms (down from 114).
  - `V2.ClientProof.RealWallet10.v2_composed_security_real_wallet`: 101 axioms (down from 115, differing from `v2_composed_security_pin5` solely by `AspisV2Client.f5w24_prover.wallet_driver.Selected`).
  - All 13 value-only stdlib proofs in `ArithStdLib`, `transitionOK_builder_pub`, `transitionOK_published`, `acceptedConflict`, `privacyLimitWithSeed_bounds`, and all 6 witness theorems in `RealWithdrawalWitness10`: pure logical axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## What remains

Target not yet established for overall classical security above 128 bits without grinding. Although `haligned`, `E.Coupling.marginal`, `TransitionOK`, and all thirteen value-only Rust standard-library contracts are now discharged inside `v2_composed_security_real_wallet`, the end-to-end claim remains conditional on the following missing obligations:

1. **Random-oracle instantiation.** The composed security bound is proved in the random-oracle model for `HostOracle` and `FastOracle`; instantiating the random oracle with concrete SHA-256 remains an unproved cryptographic assumption.
2. **Explicit runtime, device-allocation, and input premises.** `v2_composed_security_real_wallet` retains `E.Runtime`, `E.Reduction t`, `E.CryptoAssumptionsD1 t`, `RealWalletExecution`, `DurablePublicationContract`, `HonestDeviceAllocations10` (worker scratch allocation, `SharedLoPoints.new` on 1,024 and 256 points, `FreshInsert`, `Box27`, and 262,144-byte `ReserveElemSize`-restricted `TryReserveExactSpec`), and `HonestInputPrecondition10` (witness validity, field/tree agreement, request depth ceiling, and `fingerprints = pinnedFingerprints`).
3. **Pre-rollback syscall logs and concrete binary correspondence.** Deriving pre-rollback syscall logs from a syscall-instrumented failing-instruction semantics (rather than assuming `PreRollbackCall`), proving multi-submission soundness over arbitrary unmodelled host-side queries outside the pool journal, and establishing formal correspondence between the Aeneas-translated Lean functions, the Rust source, the compiled SBF binaries (`72256713` for the verifier and `48502802` for the pool), the browser WebAssembly binaries, and the on-chain Solana runtime remain open.

No on-chain Rust code was modified and no new CU measurements were collected.

## Where this comes from

All proof modules, staging scripts, external definitions, compilation receipts, and axiom reports live in `docs/v2-128/clientproof10/` on branch `v2-128-clientproof10`, targeting [V2-PIN-5](V2-PIN-5.md) (base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`; verifier translation `323ccaad`, prover translation `6dd16b61`, pool translation `5b6689ea`, verifier ELF `72256713`, pool ELF `48502802`). The source proofs and staging scripts are recorded in commit `3ffd5a55128413f4afa5a49e472641607d20ba8a`, followed by `runs.tsv`, `axioms.tsv`, and this document on the same branch.

## Addendum: joint satisfier

[CP10FIX.md](CP10FIX.md) records a joint instance of the premises of `v2_composed_security_real_wallet` (`Satisfier10.lean`), the `check.sh` repair, and the limits of that instance (no spend, point-mass client output, `HonestDeviceAllocations10` and `CryptoAssumptionsD1` kept as named hypotheses).

## Headline restated (CP10SPEND, CP10LINK)

The headline is `V2.ClientProof.SpendLinked10.spend_security_linked` ([CP10LINK.md](CP10LINK.md)), which rests on `V2.ClientProof.SpendLinked10`'s derivation of the pool history and call visibility for the pinned withdrawal and on `V2.ClientProof.SatisfierSpend10.spend_security`, itself built on `v2_composed_security_real_wallet_serial`. That theorem has the conclusion `E.Security t` of `v2_composed_security_real_wallet` with `A : E.SerialReduction t` and `games : E.GamesFor A` in place of `A : E.Reduction t` and `crypto : E.CryptoAssumptionsD1 t`. The strong form with `OpensLiteral` is kept only as `spend_security_strong`. Target not yet established; the missing obligations are in [CP10LINK.md](CP10LINK.md), section 6.
