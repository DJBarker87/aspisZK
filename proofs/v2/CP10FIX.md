# CP10FIX: a joint satisfier for the premises of `v2_composed_security_real_wallet`

Target on [V2-PIN-5](V2-PIN-5.md) (base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`): overall security above 128 bits without grinding, with verification and settlement in one transaction within 1,300,000 CU. This job concerns one link of the model-level privacy and composed-security chain, and adds no CU measurement and no change to any on-chain code.

An interim audit of [CLIENTPROOF10](CLIENTPROOF10.md) found that only `HonestInputPrecondition10` had a witness. We built a joint instance for the remaining premises, fixed the `check.sh` failure, and applied the outstanding wording fixes from [REFEREE-CLIENTPROOF9](REFEREE-CLIENTPROOF9.md). No premise turned out to be unsatisfiable. The instance has limits that matter to a reader, listed under "What the instance does not show".

## 1. `check.sh` (clientproof9 and clientproof10)

Before, step 3 of both scripts read `$base/src/$part/$m.lean` for every read-only tree, and failed with `No such file or directory` on `VREF/src/AspisV2/Types.lean`, because that tree carries only `Funs.lean` for `AspisV2`. After, each file is skipped with `[[ -f ... ]] || continue` when the tree does not hold it; the hash of every file that is present is still checked against `pin5-lean.sha256`. The `Stages` collision named in the same audit is already absent from `clientproof10` (it stages `proof6/Stages.lean` as `Stages6.lean`). In `clientproof9` it remains, together with the import order that lets `proof6/lib` shadow `vref9/lib`; that directory is a frozen record superseded by `clientproof10`, and renaming there would invalidate its receipts, so it is left as recorded.

Measured on the build host (BUILD_HOST), from an empty directory each: `clientproof10/check.sh --check` prints `Client proof 10 sources match`, and `clientproof9/check.sh --check` prints `Client proof 9 sources match`. The unrestricted `clientproof10/check.sh` ran to its end (below).

## 2. The satisfier

[`clientproof10/Satisfier10.lean`](clientproof10/Satisfier10.lean) proves `satisfier_security`:

```lean
theorem satisfier_security
    (P : Pool) (sched : Schedule 1 1) (s0 : V2.Funds5P.State) (o0 : Offer)
    (sdk : AdoptedV1SdkRows24 P.pid P.sys P.cb P.rb P.cl)
    (joint : JointExternalAgreement24)
    (valloc : V2.Refine.Rev.VerifierAllocations)
    (crypto : (E0 P sched s0 o0).CryptoAssumptionsD1 256)
    (lo hi : SharedLoPoints) (clo chi : AspisV2Client.f5w24_prover.SharedLoPoints)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (hash : AspisV2Client.f5w24_prover.Host) (otherOut : Retry5.Output → Wire.Result)
    (io : Store.DurableStorage)
    (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected) :
    (E0 P sched s0 o0).Security 256
```

Its proof applies `RealWallet10.v2_composed_security_real_wallet` itself, so every premise of that theorem is supplied for one experiment `E0` (type `Experiment (Fin nMax → Digest) Unit Unit 1 1 Qpriv 1`):

| Premise of `v2_composed_security_real_wallet` | How it holds in `E0` |
|---|---|
| `HonestInputPrecondition10 (fun x => (E.plan x).family) args Qpriv` | `honest0`: `family` is the constant `realPay`, `args` the constant `realArgs` of the pinned withdrawal witness (`RealWithdrawalWitness10`: `realValid`, `realFields_eq`, `realCorrectTree`, `fingerprints` by `rfl`). The budget field is `Qpriv ≤ rMax` (`qpriv_le_rMax`); the witness file only had `1 ≤ rMax`. |
| `E.Runtime` | `rt0`, from `sdk`, `joint` and `valloc` with the empty pool history (`HistoryW24.nil`). `replay` is vacuous because `E0.execution` always returns the unchanged state with no events. |
| `E.Reduction 256` | `A0`: the literal-key and literal-salt programs of `Linked.Withdrawal.reduction` (cost 256). `reads` is vacuous for the same reason as `replay`. |
| `E.CryptoAssumptionsD1 256` | Not constructed: hypothesis `crypto`. |
| `RealWalletExecution` | Built in the proof: `coins_uniform` by `rfl`; `queries_covered` from `covers_const` (the user asks one string `k0`, which lies in the table because `extra0 x = {k0}` and `table_mem` shows `extra x ⊆ table`); `observe_sublist` by `List.Sublist.refl`; `observe_eq_drive` from `drive_askAll` and `oracleRun_const`. |
| `DurablePublicationContract` for all `(x, z)` | `idealSubmit_published`: the callback `idealSubmit H alloc` returns `whole H _ _ _ h` for every ready job and rejects anything else; `Dispatch.deliver` gives the required equation for every `plan`, and `tag_injective` plus injectivity of `Array.to_slice` identify the job. |
| `HonestDeviceAllocations10 w lo hi` | Not constructed: hypothesis `alloc`. `WorkerScratch24.new` depends on the opaque constant `alloc.vec.Vec.try_reserve_exact` (`#print axioms`), so allocation success does not follow from the definitions. `SharedLoPoints.new` is axiom-free, but its success was not evaluated here. |
| `plans`, `cb`, `io`, `mode`, `otherOut`, `lo`, `hi`, `w` | `plans` is the point mass on the plan that completes every phase in index order; `cb` is `⟨clo, chi, hash, idealSubmit …⟩`; the rest are free values, so the premises hold for every choice. |

The kept hypotheses (`sdk`, `joint`, `valloc`, `crypto`, `alloc`) are the named premises of the headline theorem and of `Experiment.Runtime`. Consistency of `alloc` is an argument about a model of the opaque constant, not a Lean fact: the constant `try_reserve_exact` that returns `.ok (.Ok (), v)` on every input satisfies each clause (`TryReserveExactSpec` asks exactly that inside its byte bound).

Pinned `compose/Security.lean` has a field `joint : JointExternalAgreement24` in `Experiment.Runtime`; the copies of `compose/Security.lean` (no `joint`) and `compose/Compose.lean` (5,179 bytes, `funds_pin5_w24_joint rt.sdk (rt.history s)`) in this directory predate it, and the cone builders use the pinned copies (`funds_pin5_w24_joint rt.sdk rt.joint (rt.history s)`, 5,188 bytes). This resolves REFEREE-CLIENTPROOF9 item 6: the repository copies are historical and the pinned files are authoritative. The satisfier takes `joint` as a hypothesis.

### What the instance does not show

1. `RealWalletExecution.observe_eq_drive` equates `PMF.pure (…)` with `Client.drive`, so `Client.drive` must be a point mass for every `(x, z)`. In `E0` this holds because the client's output does not depend on the prover results: it is a script of `Npriv` payment requests followed by `Qpriv` asks of one string. A client whose output depends on the prover's attempts would need `E.queries` to read every table point on which that output depends. We did not build such an instance, and we did not check that `|U x| ≤ Qpriv` would allow it. The instance therefore shows that the premises are jointly consistent, not that the wallet's real output satisfies `observe_eq_drive`.
2. `E0` has no spend. The pool execution is the empty history, so `Runtime.replay` and `Reduction.reads` hold vacuously. A spending instance would need `E.Reduction t`, which requires `candidate code salt s i = opening w` for every extracted witness `w` of every authorised fresh run; the existing spending record (`Linked.Withdrawal.reduction`) is only a `SerialReduction`, which is weaker. We did not attempt that instance and make no claim about its satisfiability.
3. No transfer instance. The repository has a concrete witness only for the withdrawal (`step3_withdrawal_C1_to_C2`).
4. The wallet code enters through `HonestInputPrecondition10` and the `Runtime.execution` hooks that the theorem builds from `E0`'s `args`; the instance does not execute the translated prover.

## 3. Outstanding REFEREE-CLIENTPROOF9 fixes

| # | Item | Status |
|---|---|---|
| 1 | `Stages` collision and `VREF` Types.lean in `check.sh` | `VREF` guard applied to both scripts; `Stages6` already in `clientproof10`; `clientproof9` left as a frozen record (above). |
| 2 | `haligned` unsatisfiable under `traceOrder` | Superseded by `clientproof10`, which removes `haligned` (`ordered_aligned_real_wallet`). |
| 3 | Document `RealWalletExecution` determinism | Added to the docstring of `RealWalletExecution` in `RealWalletCoupling10.lean` and to section 2 above. |
| 4 | "Before" blocks in `CLIENTPROOF9.md` | `compose/Live.lean` imports `Priv3.RunningPrivacy` and applies `Wire.interact v2EquivF_comp b.family (record b.client [] []) start`; `Coupling` is the four-field `Type` structure with `Experiment.privacy` bounded by `privacyLimit`. Corrected in `CLIENTPROOF9.md`. |
| 5 | Counts and names | 34 theorems in `PrivateDraws9` (33 on the three logical axioms, `traceNoiseDomain_eq_noise` on none); five stdlib names corrected against `AttemptComposeRefine.lean:126-129`; the weak conclusions of `rustRunningSeq_of_ok` and `helper_draws_of_ok`, and the unused imports in `DiscrepancyBridge9`, are described in the text. The Lean sources of `clientproof9` are not edited, so its receipts stay valid. |
| 6 | `compose/Compose.lean` provenance | Section 2 above. |
| 7 | REFEREE-CLIENTPROOF8 fixes | Errata section appended to `CLIENTPROOF8.md` (items 3, 4, 5, and the status of item 2). Item 1 is the same as item 1 here. |

`RealWalletCoupling10.lean` changed in two ways: the eight helper abbreviations `payOf`, `recClientOf`, `trOf`, `stOf`, `validOf`, `tableOf`, `oracleOf`, `supplyOf` lost `private` so that `Satisfier10` can name them, and the docstring above was added. Neither changes a statement.

## 4. Axioms

`#print axioms` for `satisfier_security` lists 101 names, and `audit10.py` asserts that this set equals the set of `RealWallet10.v2_composed_security_real_wallet`. The 101 are the 100 of `v2_composed_security_pin5` plus `AspisV2Client.f5w24_prover.wallet_driver.Selected`, as in [CLIENTPROOF10](CLIENTPROOF10.md). `Satisfier10` adds no axiom. The other 11 new reports (in [`axioms.tsv`](clientproof10/axioms.tsv)): `drive_payAll`, `drive_askAll`, `covers_const`, `table_mem`, `tag_injective` on the three logical axioms; `oracleRun_const` and `qpriv_le_rMax` on `propext` alone; `idealSubmit_published` on the three plus `Selected`; `honest0` and `k0_mem` on the three plus the four Solana runtime types (`alloc.rc.Rc`, `core.cell.Ref`, `core.cell.RefCell`, `solana_pubkey.Pubkey`); `rt0` on 38 names. None contains `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`. The 45 earlier reports are byte-identical to the recorded `axioms.tsv` (the unrestricted `check.sh` ended with `cmp` success before the new module was added).

## 5. What ran (measured)

All Lean runs on BUILD_HOST, each module in its own `systemd-run --user --scope` with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `lake env lean -j1 -M7000`, in a fresh directory; the cone build used two workers (`CONE_WORKERS=2`). `bash docs/v2-128/pin_check5.sh .` first: 38 passed, 0 failed.

- Full `clientproof10/check.sh` at commit `74352eff84c` (the cone, `arith10`, and every package through `proof10` on the original sources): exit 0, wall 103 min 17 s, 1,339 modules, no swap, peak RSS 7,198,900 KiB (`main_cone10/CommitC1C2Refine`), ending in `cmp axioms.tsv` success against the recorded file. This is the single cone build of the job. The changes after it touch only `proof10` sources and audit scripts, none of which a cone module imports.
- Focused replay on that cone of the three `proof10` targets that changed, with the final sources (revision `49feeb8a1b9167bbd187cdf427988a8395c27153`): `RealWalletCoupling10` 2.33 s, 5,329,536 KiB; `Satisfier10` 2.80 s, 5,334,356 KiB; `AuditClientTen` 2.21 s, 5,326,240 KiB; all exit 0, swap 0. `audit10.py` then regenerated [`runs.tsv`](clientproof10/runs.tsv) (243 targets) and `axioms.tsv` (57 reports) and passed all its assertions (`clientEight=22`, `clientTen=22`, `composed_pin5=100`, `composed_real_wallet=101`).
- Focused compiles of `Satisfier10` while developing it (about 3 s each, several iterations), before the replay.
- `check.sh --check` from empty directories: both `clientproof9` and `clientproof10` match.

Not run: the CU gates, the Rust and SBF builds, the adversarial and runtime suites, and a second full replay; none of their sources changed.

## 6. What remains

Missing obligations specific to this link: a satisfier whose client output depends on the prover's attempts; a spending satisfier, which needs `E.Reduction t` for an extracted-witness class; a transfer instance; discharge of `HonestDeviceAllocations10` (or an argument that the opaque allocator constant has a model, checked in Lean); and the premises listed at the end of [CLIENTPROOF10](CLIENTPROOF10.md) (random-oracle instantiation with SHA-256, pre-rollback syscall logs, and the binary-to-source correspondence).
