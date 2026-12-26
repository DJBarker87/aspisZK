# CP10LINK: the pool history and call visibility of the spending satisfier, from the Step 3 records

Target on [V2-PIN-5](V2-PIN-5.md) (base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`): overall security above 128 bits without grinding, verification and settlement in one transaction within 1,300,000 CU. This job closes one link of the model-level chain, adds no CU measurement and changes no on-chain code. It continues [CP10SPEND](CP10SPEND.md), whose `spend_security` took `hist` and `vis` as hypotheses.

## 1. What was proved

All statements are in [`link10/SpendLinked10.lean`](link10/SpendLinked10.lean), compiled in the one environment that contains the clientproof10 cone, `SatisfierSpend10`, and the COMPOSE4/5/6 Step 3 records.

1. `commonCaller_link` (with `pay_split`, `envelope_eq`, `front_agree`, `after_agree`, `publicBytes_fa`, `match_fa`). If `CommonCaller pub o fixturePay fixtureEnv` then `CommonCaller pub o Linked.pay Linked.envelope`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
2. `link_record`. From the hypotheses of `Capture.jointWithdrawalClosed` (no `TwoSliceAgreement` premise since UNIFY10): there are a final state `t` and a trace `full` with `LinkRecord`, that is, (a) `HistoryW24 (pk s program) (keyAt s 6) ⟨(keys s).vault,false⟩ cb cl (initial s) t [spend (withdrawal (keys s))]` (the `hist` of `spend_security`) and (b) `∃ id accounts, Linked.Withdrawal.VisibleAt D1 id accounts fixtureProofBytes full` (its `vis`, on the executed CPI context), together with a sample in `E1.law.support` on which `E1` settles the withdrawal (`spend_reachable` applied to `F.trace a = full`). The history comes from the history conjunct of `jointWithdrawalClosed` after rewriting `F.run a`. Visibility comes from `Capture.all_requests_at` on `frozenTrace` for `signedCall`; `funds12.CpiContext.invokedOn_unique` shows every call executed on the context of `signedCall` is `signedCall`; the requests are lifted from `frozenTrace` to `full` by the sublist `(F.out a).1 <+ F.trace a`.
3. `spend_security_linked`. `spend_security` with `hist` and `vis` replaced by the Step 3 record (section 3). Axioms: the same 101 names as `spend_security` (the audit asserts set equality).

## 2. One environment (updated by UNIFY10)

Section 2 of the first version described a `link10/pre` snapshot of the pre-unification COMPOSE sources, built against the MAIN externals because the cone still had the `joint` field. UNIFY10 ported the cone to the unified externals (`ca5064dafc4`), so `link10/pre`, `pre.sha256`, `stage_link10.py` and `audit_link10.py` are retired and `SpendLinked10` compiles in the same environment as the cone, `compose`, `compose5/6` and `funds11/12`. `jointWithdrawalClosed` and `Runtime` take no `JointExternalAgreement24`. See [UNIFY10](UNIFY10.md).

## 3. Before and after

| | `spend_security` (CP10SPEND) | `spend_security_linked` |
|---|---|---|
| Pool, accounts, states, trace | arguments `P acc s0 s1 full` | `stepPool s rb` of the capture, `keys s`, `initial s`; `t`, `full` produced by the record |
| `hist`, `vis` | hypotheses | derived (`link_record`) |
| `crypto : E1.CryptoAssumptionsD1 256` | one hypothesis on `E1` | `∀ t full, LinkRecord ... t full → E1(t,full).CryptoAssumptionsD1 256` |
| Step 3 premises | none | the hypotheses of `jointWithdrawalClosed`: `SHA (extendLog poolContinuation)`, `VerifierAllocations`, `AdoptedV1SdkRows24`, `sysvarLivenessRow`, `Environment`, `TokenCalls`, `PageCalls`, `Creation`, `VerifierLiveness`, `RegistryAuthCalls` |
| Conclusion | `E1.Security 256` | `∃ t full, LinkRecord ∧ E1(t,full).Security 256` |
| Other hypotheses (`sdk`, `valloc`, wallet and allocation premises) | as before | as before; `sdk` and `alloc` are shared with the Step 3 premises |

The change of `crypto` is a change of quantifier, not of content: the same assumption, required of the experiment the record yields. Both the removed premises are replaced by assumptions, not by theorems: the Step 3 liveness rows are the witness-only rows adopted for witnesses (16 December), and `TwoSliceAgreement` is no longer a premise: `Runtime.replay` now ranges over the executed CPI context only (UNIFY10), where `invokedOn_unique` proves the uniqueness.

## 4. Findings

* `Linked.pay` is not `fixturePay`. They agree on every field and on `frontier j`, `after j` for `j < 20`; for `j ≥ 20` `Linked.pay.frontier j = 0` and `fixturePay.frontier j` reads `Payment.emptyRoots`, which has more than 20 entries. `pay_split` proves equality up to those two functions; `publicBytes` (through `Fin (20*10)`) and `StatementMatch` (through `Fin 20`) read only `j < 20`, which gives `commonCaller_link`.
* Step 3 is instantiated on a source experiment `S1 ... [] fixtureProofBytes` that `jointWithdrawalClosed` uses only through `placed`; `hist` and `vis` do not depend on it.
* The experiment `E1` is one honest withdrawal. The theorem is not a statement about an adversarial campaign of spends.

## 5. Axioms

`#print axioms` (in [`link10/axioms.tsv`](link10/axioms.tsv)): `pay_split`, `envelope_eq`, `commonCaller_link`: `propext`, `Classical.choice`, `Quot.sound`. `link_record`: 84 names, all among the 101 of `spend_security`. `spend_security_linked`: the 101 names of `spend_security`, equal as sets. None is `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`. No axiom was added. The 98 other names are the existing opaque Aeneas externals and runtime types.

## 6. What ran (measured)

Source revision of the replay: `c638020060431ab942e36e06b91b241cf3d3242e` (this record and `link10/runs.tsv`, `link10/axioms.tsv` follow in a later commit; no Lean source changed). `bash docs/v2-128/pin_check5.sh .`: 38 passed, 0 failed.

* Focused first: the 166 COMPOSE4/5/6 modules and `b3replay/{Blob,FixtureBlobs}` in a fresh object directory on BUILD_HOST (each in its own `systemd-run --user --scope` with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `lake env lean -j1 -M7000`), exit 0, then `RealWalletCoupling10`, `Satisfier10`, `SatisfierSpend10` (digests as in `clientproof10/runs.tsv`), then `SpendLinked10`.
* Then one complete `clientproof10/check.sh` replay (with step 7) from an empty directory on BUILD_HOST, `CONE_WORKERS=2`: started 10:58 UTC, finished about 13:05 UTC on 23 December 2026, exit 0, zero swaps; the recorded `AuditClientTen` axiom file and the new `link10/axioms.tsv` compared equal. Link10 part ([`link10/runs.tsv`](link10/runs.tsv)): 167 modules, exit 0, 1,877.6 s of compile time, peak 5,539,420 KiB, swap 0. Peak over the whole replay: 7,168,412 KiB (Lean's 7,000 MB cap), swap 0.

## 7. What remains

Obligations of this link: the Step 3 liveness rows and the SDK rows as hypotheses (discharging them needs the runtime model or the narrowing of `Runtime.replay` to the executed CPI); `OpensLiteral` if the strong `Reduction` is wanted; a satisfier whose output depends on receipts; a transfer instance; and the premises recorded at the end of [CP10FIX](CP10FIX.md).
