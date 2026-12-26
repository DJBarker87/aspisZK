# CP10SPEND: a spend-bearing satisfier for the real-wallet composed theorem

Target on [V2-PIN-5](V2-PIN-5.md) (base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`): overall security above 128 bits without grinding, with verification and settlement in one transaction within 1,300,000 CU. This job concerns one link of the model-level chain, adds no CU measurement and changes no on-chain code. It extends [CP10FIX](CP10FIX.md), whose satisfier `Satisfier10.satisfier_security` had an empty pool history.

## 1. What was proved

All statements are in [`clientproof10/SatisfierSpend10.lean`](clientproof10/SatisfierSpend10.lean), compiled against the CP10FIX cone. Each reports exactly the 101 axioms of `v2_composed_security_real_wallet` (the audit asserts set equality), none of them `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`.

1. `v2_composed_security_real_wallet_serial`. The statement of `v2_composed_security_real_wallet` with `A : E.Reduction t` and `crypto : E.CryptoAssumptionsD1 t` replaced by `A : E.SerialReduction t` and `games : E.GamesFor A`. The proof is the proof of the original, ending in `compose_of_serial_sim` instead of `v2_composed_security_of_sim`. The conclusion is the same `E.Security t`. Since `v2_composed_security_of_sim` is `compose_of_serial_sim` applied to `E.ofOpening A`, the original theorem never uses `reads` beyond passing through `ofOpening`; the serial form is the weaker hypothesis for the same conclusion.
2. `spend_security`. A concrete experiment `E1` whose pool history, on the published traces equal to `full`, is the single pinned withdrawal (`Linked.Withdrawal.trial` over a real-wallet source experiment `S1`), with `E1.Security 256` as conclusion. Its reduction is `Linked.Withdrawal.reduction` (a `SerialReduction`, with `serialEq` from the kernel-checked `serial_eq` for the withdrawal nullifier), so `serialEq` has content on the spend branch.
3. `spend_reachable`. If `byteRun (keyAt full) Qpriv [] w = full`, then the sample `(r, x, w)` lies in `E1.law.support` for any wallet coins `r` and key `x`, and `E1.run` of it is the withdrawal. The spend branch is therefore not excluded by the experiment; the embedding of a sound trace as such a `full` is `Step3.embed`.
4. `exec1`. `RealWalletExecution` for `E1` with arbitrary hooks and `otherOut` (all four fields, including `observe_eq_drive`).
5. `rt1`. `E1.Runtime`. Of its five fields `sdk`, `joint` and `alloc` are the named hypotheses of the headline theorem; `history` and `replay` are derived from the two spend premises below.
6. `nf_not_injective` and `spend_security_strong` (section 3).

## 2. Before and after

| | CP10FIX `E0` | CP10SPEND `E1` |
|---|---|---|
| Pool history | empty (`HistoryW24.nil`) | one `Event.spend (withdrawal acc)` from `s0` to `s1` when the published trace equals `full`, otherwise empty |
| `Runtime.replay` | vacuous (no spends) | derived from `Visible` (below) and `logged_of_visible`; `matchesCall` from `Linked.validated` and `Visible` |
| Reduction | literal programs, `reads` vacuous | literal programs, `serialEq` from `serial_eq` on the spend branch |
| Wallet client | `Npriv` payments, `Qpriv` asks of one string, output `()` | asks `keyAt full n` for `n = Qpriv-1, ..., 0` then `Npriv` payments, output `H (keyAt full 0)` |
| `observe_eq_drive` | `drive_askAll` | `drive_askSeqV`, for every hook record and `otherOut` |
| Premises beyond the five | none | `hist`, `vis` |

`hist` is `HistoryW24 P.pid P.sys ⟨acc.vault, false⟩ P.cb P.cl s0 s1 [spend (withdrawal acc)]`. `vis` is `Linked.Withdrawal.Visible` for the experiment, the proof bytes `b` and the trace `full`: there is an SHA interpretation `H` such that every call `c` invoked by the withdrawal and satisfying `c.actual` has a common caller with the payment, has proof bytes `b`, and has all its hash requests among the entries of `full`. They have the types of facts that the existing Step 3 records produce for the same fixtures (`jointWithdrawalClosed` for the history, `Capture.acceptance` with `TwoSliceAgreement` for the calls). Those modules (`compose5`, `compose6`, about fifty of them) are not in the CP10FIX cone and were not compiled here, so neither premise is discharged and no claim is made that the Step 3 instance is `E1` or satisfies `crypto`. The instance shows that, given a pool history and a call-visibility fact of this shape, every other obligation of the real-wallet composed theorem holds for a spending experiment with the pinned wallet inputs `realPay`/`realArgs`. The remaining obligation is the link from the Step 3 conclusions to `hist` and `vis`, including the `joint` field that the cone's `Runtime` carries and the Step 3 records predate.

Instantiation of the other premises: `HonestInputPrecondition10` by `honest1` (the same pinned witness as `honest0`); `DurablePublicationContract` by `idealSubmit` (CP10FIX); `plans` the point mass on the in-order plan; `AdoptedV1SdkRows24`, `JointExternalAgreement24`, `VerifierAllocations`, `CryptoAssumptionsD1 256` and `HonestDeviceAllocations10` remain hypotheses.

## 3. Findings

### 3.1 The strong `Reduction` is not obtained, and the theorem does not need it

`Reduction.reads` demands `candidate code salt s i = opening w` for every extracted witness `w` of every authorised fresh run. For the literal programs of `Linked.Withdrawal.reduction` this says that the witness returned by `runBatch` on the 65,372 proof bytes and the recorded trace opens, at the two row groups read by `opening`, to the wallet's key and salt. The repository has no proof of that. Equality of nullifiers cannot supply it: `nf` maps 20 limbs to 10, and `nf_not_injective` (axioms: `propext`, `Classical.choice`, `Quot.sound`) proves by cardinality, `p^20 ≤ p^10` being false, that `nf` is not injective. So `SerialReduction → Reduction` is not provable for this instance by any argument from nullifier equality, and the bridge asked for in the brief does not exist as a theorem. What can be stated is the obligation itself, `OpensLiteral`, and `spend_security_strong`, which proves `E1.Security 256` through the original `v2_composed_security_real_wallet` when `OpensLiteral` is supplied.

This is a finding about the statement of `v2_composed_security_real_wallet`: its `Reduction` hypothesis is stronger than the proof consumes, because the proof passes through `ofOpening` to the serial form. We propose restating the headline with `SerialReduction` and `GamesFor`, which is `v2_composed_security_real_wallet_serial`. The conclusion is unchanged, the premise is the one the existing spending record supplies, and no security claim is lowered. `CryptoAssumptionsD1 t` still yields `GamesFor A` for every billed pair (`crypto.nullifier _ _ A.cost`), as `spend_security` does.

### 3.2 `observe_eq_drive`

The field (`RealWalletCoupling10.lean`, lines 62 to 65) equates `PMF.pure (E.observe z.2 x (oracleRun …))` with `Client.drive … (hooks x z) otherOut (record (E.plan x).client [] []) z.2 []`. Two consequences follow from the definition of `Client.drive` (`coupling15/Hooks15.lean`, lines 57 to 62):

* The right side must be a point mass for every `(x, z)`. A `done v` with `v` not a point mass, and a `pay` step whose continuation differs between two plans in the support of `plans x z`, are excluded. Wallet randomness must therefore sit in the coins `z.2`, which `E.observe` receives as `r`.
* The first component of `E.observe` must equal the client's recorded asks, and the second the list of payment requests, so the value component must be a function of the log of the first `Q` oracle calls.

It does not force the client to ignore the oracle. `E1` is a satisfying instance (`exec1`, for every hook record) in which the output is `H (keyAt full 0)`, which `observe` recovers from the log with `List.lookup`; `Satisfier10`'s `E0` had output `()`, and its docstring phrased the restriction more narrowly than needed. It also does not force the output to ignore the prover's attempts, but `E1` does not exercise that case either: the `pay` steps of `askSeqV` discard the receipt (`PMF.bind_const` in `drive_payAll`). A client whose output depends on a receipt satisfies the field only if `receipt` does not depend on `plan` (`Hooks15.same` gives this under the builder, coordinator and storage hypotheses) and the receipt is a function of oracle answers that `E.queries` reads, which needs the prover's table points among the experiment's queries and `observe` to project the log onto the client's asks. We did not build that instance.

Whether the field makes the privacy statement say less than intended depends on what is intended. For the theorem as an end-to-end statement about the real wallet, a scheduler whose choices influence the client's output is outside it. We propose, without having proved it, moving the scheduling randomness into the coins (`R := coins × scheduler choice`) so that `observe_eq_drive` quantifies over it as it does over `z.2`, and the real scheduler's law enters through `E.coins`. That changes `experiment_law_eq_adaptive_oracle`'s coin type and is a separate job.

### 3.3 Transfer

Not built. The repository has a transfer proof fixture (`step2_transfer_A_to_R_C1`) but no pool-history or call-visibility record for it, and `Linked.Withdrawal` is specific to the withdrawal event and payment.

## 4. Axioms

`#print axioms` (`AuditClientTen.log`, 72 reports, all in [`axioms.tsv`](clientproof10/axioms.tsv)): `v2_composed_security_real_wallet_serial`, `spend_security` and `spend_security_strong` each list the 101 names of `v2_composed_security_real_wallet` (the audit asserts equality of the sets). `strongReduction` lists 83, `rt1` 38, `honest1`, `exec1` and `spend_reachable` 7 (the three logical axioms and the four Solana runtime types), and `drive_askSeqV`, `oracleRun_key`, `covers_key`, `accAfter_last`, `lookup_head`, `accAfter_pos` and `nf_not_injective` 3. The 57 earlier reports are byte-identical to the recorded ones.

## 5. What ran (measured)

On BUILD_HOST, each module in its own `systemd-run --user --scope` with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `lake env lean -j1 -M7000`, against the objects of the complete CP10FIX replay of 23 December (a full `clientproof10/check.sh` run of the same cone sources: every cone, `arith10` and `proof` to `proof8` row in [`runs.tsv`](clientproof10/runs.tsv) has the source hash recorded there). `bash docs/v2-128/pin_check5.sh .` first: 38 passed, 0 failed.

| Target | exit | wall (s) | peak RSS (KiB) | swap |
|---|---|---|---|---|
| `RealWalletCoupling10` | 0 | 3.01 | 5,312,988 | 0 |
| `Satisfier10` | 0 | 3.40 | 5,321,880 | 0 |
| `SatisfierSpend10` | 0 | 3.67 | 5,333,160 | 0 |
| `AuditClientTen` | 0 | 3.30 | 5,309,596 | 0 |

Source revision `cf1ea794f6b3d6f688637d05982ae7f671b6f452`. The first compile of each intermediate version of `SatisfierSpend10` (about 3 s each) is not tabulated. `audit10.py` passed with the new assertions (set equality of the three theorems above with `v2_composed_security_real_wallet`; the seven new proofs on the three logical axioms only).

The cone was not rebuilt. No cone, `arith10` or earlier-package source changed, only a new leaf module and the audit script, and `AGENTS.md` excludes an unchanged full regression. `runs.tsv` keeps its recorded rows and gains rows for `SatisfierSpend10` and the regenerated `AuditClientTen`. A complete `check.sh` replay of the final tree has not been run.

## 5a. Update (CP10LINK)

The two premises `hist` and `vis` of `spend_security` are derived from the Step 3 records in [CP10LINK.md](CP10LINK.md). The headline is now `spend_security_linked` in `link10/SpendLinked10.lean`, resting on the serial theorem `v2_composed_security_real_wallet_serial` (`SerialReduction` and `GamesFor`, same conclusion `E.Security t`). `OpensLiteral` stays only in `spend_security_strong`. The sentence in section 6 that neither premise is discharged is superseded.

## 6. What remains

Obligations of this link: discharge `hist` and `vis` from the Step 3 records inside one environment, which needs the `compose5`/`compose6` chain compiled against the cone's `Runtime` with its `joint` field and the Step 3 liveness rows and `TwoSliceAgreement` as named hypotheses; prove or assume `OpensLiteral` if the strong `Reduction` is to be kept in the headline, or adopt the serial restatement; a satisfier whose output depends on the prover's receipts; a transfer instance; and the premises recorded at the end of [CP10FIX](CP10FIX.md).
