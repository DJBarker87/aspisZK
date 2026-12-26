# REDO6: V2-PIN-6 (payment expiry) proof redo

This document records the move of every V2 headline from V2-PIN-5 to V2-PIN-6 with client R12: the model and
statement changes, the new expiry theorem, the premises that appeared, the fixtures, the axioms and the replay.
Claims are stated with the file that proves them. Measured values come from the replay named at the end.

## 1. What changed in the program and what it does to the statements

V2-PIN-6 (translation hashes in `pin18/pin18-raw-lean.sha256`) differs from V2-PIN-5 in three ways that reach the proofs.

1. `PaymentPublic24`, `WithdrawalPublic24` and `PrivateTransferPublic24` have a last field `expiry_slot : U32`.
   `encode` writes it at bytes 312..315, where PIN-5 wrote a zero pad, and `decode` reads it from there instead of
   rejecting a non-zero pad. The payment relation and the AIR are unchanged.
2. `process_pair_forest_terminal_w24` compares the clock slot with `expiry_slot` right after the input
   validation and returns `PaymentExpired` when the slot is larger. Every layout, custody, CPI and write step
   follows that comparison.
3. `dispatch_pool_instruction_v1` has four arms (`AS2I`, `AS2D`, `AS2C`, `ASQ2`); the four width-8 arms and
   their 487 functions and 99 types are gone. Five opaque externals (`core.slice.Slice.chunks`, `core.slice.iter.Chunks`,
   `Chunks.next`, `alloc.vec.Vec.into_boxed_slice`, `BoxArray...try_from`) are no longer referenced by the Pool.

### Before and after, model

| Declaration | Before (PIN-5) | After (PIN-6) |
|---|---|---|
| `Envelope` (`lean/P10/Public.lean`, `lean436/P10/Public.lean`) | `anchorSequence`, `delivery` | adds `expiry : Fin (2^32)` |
| payment bytes (`payment`) | ends `addr delivery ++ le32 0` | ends `addr delivery ++ le32 expiry.val` |
| `PaymentPublic24` encode lemmas (`arith/ArithPublicBytes.lean`, `prover-refine5/PublicBytesRefine.lean`, `coupling8/Payment8.lean`, generators `prover8/encoding.py`, `coupling8/stage.py`, `clientproof4/public.py`) | 13 writes (withdrawal), 12 (transfer) | 14 and 13; the last write is `expiry_slot` |
| `PaymentPublic24.decode` equality proofs (`funds11/OrderedHistory.lean`, `funds12/CanonicalOffer.lean`) | the decode rejects a non-zero pad at 312..315 | the decode reads `expiry_slot`; the pad rejection is gone |
| `dispatch_pool_instruction_v1_exact` (`funds10/dispatch6.txt`, replaces the PIN-5 text of `funds3/WholeDispatch24.lean`) | nine cases, eight handlers | four cases `AS2I`, `AS2D`, `AS2C`, `ASQ2`; every other prefix gives `False` |
| `terminal_calls_exact` (`funds10/prepare.py`, `clientproof10/cone_build10.py` for `funds5.Handlers`) | conclusion without an expiry call | same conclusion; the two expiry calls and the `PaymentExpired` branch are inverted inside the proof |

The `Envelope` change is a model change, not a weakening: the relation that the verifier and prover prove about
(`Payment.Public`, the statement, the AIR) does not mention it. It only makes the bytes of the model payment equal the
bytes the translated code reads and writes.

## 2. The expiry theorem

`expiry6/PoolExpiry6.lean` and `expiry6/SettlementExpiry6.lean`, compiled in step 7c of `clientproof10/check.sh`
and listed in the headline audit (`unify10/audit_unify10.py`).

```
theorem terminal_accepted_not_expired {R : Type} (inst : processor.PoolCpiRuntimeV1 R) ...
    (h : process_pair_forest_terminal_w24 inst p a ix slot rent runtime = .ok (.Ok (), runtime')) :
    ∃ n reqBytes req expiry,
      TERMINAL_REQUEST_24_BYTES = .ok n ∧
      Slice.index (SliceIndexRangeToUsizeSlice U8) ix {«end» := n} = .ok reqBytes ∧
      PairForestTerminalRequest24.decode reqBytes = .ok (.Ok req) ∧
      PaymentPublic24.expiry_slot req.payment = .ok expiry ∧
      slot.val ≤ expiry.val
```

An accepted terminal call ran on a statement whose expiry slot is not below the clock slot. The converse direction is
`terminal_expired_error`: with a decoded request, validated inputs and `expiry.val < slot.val`, the call returns
`.ok (.Err pe, runtime)` for the `PaymentExpired` error and leaves the runtime unchanged.

The entrypoint form (`SettlementExpiry6.lean`) is

```
theorem process_instruction_asq2_not_expired
    (top : processor.process_instruction p a ix = .ok (.Ok ()))
    (magic : classifyPoolMagic ix = .asq2) : NotExpired ix
```

where `NotExpired ix` says that the Clock sysvar read of the entrypoint returned a clock whose slot is at most the
`expiry_slot` of the payment decoded from `ix`. `processAtW24_spend_not_expired` states the same for the execution
relation `processAtW24` of the funds theorems: each recorded run is an accepted entrypoint run, and an `ASQ2` run is not
expired. These are statements about the translated Pool code. They say nothing about the verifier or about the
wallet; whether a wallet chooses a sensible `expiry_slot` is not a property proved here.

## 3. Fixtures


A payment with `expiry_slot = 0` settles only when the clock slot is 0. Each place where an expiry value
was set is classified below. A settlement or acceptance witness must satisfy `clock slot <= expiry_slot`;
`0` is used only where one of the other two conditions holds.

| Place | Expiry | Role | Why it is not vacuous |
|---|---|---|---|
| `compose6/codecs.py` (`payment`), used by `compose6/Realisability.lean` | 0 | settlement/acceptance witness | The fixture is decoded from the recorded request bytes, whose bytes 312..315 are 0. The witness clock `concreteClk` in `Realisability.lean` has slot 0, so `slot <= expiry` holds (`0 <= 0`). |
| `prover7/fixture.py` (`payment`) | 0 | prover-side statement fixture | The recorded proof is bound to the recorded public bytes (bytes 312..315 are 0); the fixture has no clock and no settlement claim. |
| `clientproof7/withdrawal_witness.py` (`RealWithdrawalWitness10`) | 0 | recorded real withdrawal for the client-side proof relation | The witness reproduces the recorded request (bytes 312..315 are 0). The client relation has no clock; settlement is not claimed. |
| `refine/iff/NonVacuity.lean`, `TransferNonVacuity.lean`, `gen_pin5_nonvacuity.py` | 0 | verifier-model biconditional fixtures | Byte-identical to the frozen verifier fixtures (public bytes with 0 at 312..315). The verifier model has no clock; the expiry check belongs to the pool. |
| `Envelope.expiry` literals in `b3*`, `extract9*`, `front`, `model4`, `P10/P12/P15` probes, `GeomDec`, `Priv` | 0 | payment-relation (model) fixtures | The model relation does not read the clock. They are not pool-settlement witnesses. |
| `funds12/CanonicalOffer.lean` (`envOfPub`) | `p.expiry_slot` | derived from the statement | No fixed value. |

## 4. Liveness premise `clk.slot <= expiry_slot` (before and after)

PIN-6 makes the pool return `PaymentExpired` when the clock slot exceeds `expiry_slot`. Every theorem that
constructs a successful settlement therefore needs `clk.slot.val <= payment.expiry_slot.val`. Where a theorem
assumes that the pool already succeeded, the inequality is not a premise: it is derived from
`V2.Expiry6.terminal_accepted_not_expired` (and, at the instruction level,
`process_instruction_asq2_not_expired` in `expiry6/SettlementExpiry6.lean`).

The inequality appears as a premise only in the witness-construction direction, where nothing in scope says
that the pool succeeded and the theorem builds a successful run:

| Declaration | Before (PIN-5) | After (PIN-6) | Reason |
|---|---|---|---|
| `compose4/Terminal.lean`, `Checks` | no expiry field | adds `expiry`, `expiryAt`, `live : clk.slot.val <= expiry.val` | The handler evaluation computes the settled result, so it must pass the new expiry branch. |
| `compose5/Instance.lean`, `Pending` | none | adds `live` | Same, at the level of the pending call. |
| `compose5/Withdrawal.lean`, `Remaining` | none | adds `live` | Same. |
| `compose6/RegistryAuth.lean`, `remainingProved` | none | explicit `live` argument | Builds `Remaining`; the clock is arbitrary here. |
| `compose6/Withdrawal.lean`, `jointWithdrawalClosed` | none | explicit `live` argument | It constructs a successful execution; it does not assume one. Without the inequality the conclusion is false for a recorded payment with expiry 0 and a clock past slot 0. |
| `link10/SpendLinked10.lean`, `link_record` and `spend_security_linked` | none | explicit `live` argument | Both consume `jointWithdrawalClosed`, which constructs the settlement; the premise is the same inequality, forwarded. |
| `compose6/Realisability.lean`, `JointObligations` | none | adds the row `live` | Witness-only liveness row; `joint_external_realisable` discharges it with the slot-0 clock against the recorded expiry 0. |

No soundness-direction theorem gained a premise.

## 5. Sources that stay at PIN-5 and the pin checks

`funds3`, `funds4`, `funds5` and `funds5p` are unchanged in the repository: their PIN-5 text, records and run tables
are PIN-5 evidence. The V2 headlines do not use a PIN-5 build of them. The unify cone compiles generated copies
(`f10.*` by `funds10/prepare.py` and `compose/stage_funds10.py`, which slice the PIN-5 text and substitute the
PIN-6 dispatch and the expiry steps) and the module `funds5.Handlers`, with the expiry steps inserted by
`clientproof10/cone_build10.py`, all against the PIN-6 translations in the same environment. A headline therefore
depends on those PIN-6 compilations. Nothing in the unify cone imports a module compiled against the PIN-5
translations.

`pin_check19.sh` replaces `pin_check5.sh`, `pin_check16.sh`, `pin_check17.sh` and `pin_check18.sh` in the release step
(`release1/step_pins.sh`). It runs `pin_check18.sh` (PIN-6 sources, ELF hashes, evidence gates, client R12 file list),
checks that `port5b/compiled6.sha256` differs from the PIN-5 manifest `port5b/compiled.sha256` in exactly the five
translation files and the four model files that carry the expiry field, checks that no PIN-5 translation hash remains in
the chain scripts, and runs `closure_check6.py` (the R12 client closure of 419 files) in three modes.
`pin_check5.sh` kept its PIN-5 meaning; three document hashes in its records were refreshed after commit `8db48764a46`
changed the status text of `FAERIE-V2.md`, `SENTINEL.md` and `V2-PIN-5-CANDIDATE.md`.

## 6. Axioms

Union over the four audit tables (`AuditUnify10`/`AuditFresh10`, the client chain, `AuditComplete11`, key release):
86 names, all inside the 89 names of RELEASE1. Three names are no longer used, with no replacement:
`core.slice.Slice.chunks`, `core.slice.iter.Chunks` and `core.slice.iter.Chunks.Insts...next`. Row by row against
`auditfix/axioms.tsv` (45 rows) 20 rows lose names and none gains one; the new reference table is
`auditfix/axioms-pin6.tsv` (the 45 rows and the four `V2.Expiry6` headlines). The four `V2.Expiry6` headlines use 46, 46,
60 and 69 names, all of them names already in the RELEASE1 union. No table contains `sorryAx`, `Lean.ofReduceBool` or
`Lean.trustCompiler`. Headline sizes (names per declaration): funds A5/B6 74 to 69, composed security 88 to 85,
wallet and spend headlines 89 to 86, privacy 26 and fresh-driver 19 unchanged.
`release1/collect.py` checks the PIN-6 reference table, the sizes and the inclusion in the RELEASE1 union.

## 7. The replay

Target: `docs/v2-128/release1/replay.sh` (manifest `release1/manifest.tsv`, adapted to PIN-6: `step_pins.sh` runs
`pin_check19.sh`, `step_pin5_base_stage.sh` stages `port5b/compiled6.sha256`, `collect.py` reads
`auditfix/axioms-pin6.tsv`). It ran once, in empty directories, from a git-clean checkout of source revision
`99a3fd1974ded7546480c4af01f661030b7d5a00`, with `CONE_WORKERS=3`; every Lean process ran with `-j1 -M7000` in its own
systemd scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`). Toolchain Lean 4.36.0-rc2
(`release1/results-pin6/lean-version.txt`). No Rust ran; the time is Lean compilation.

Measured (host receipts, `release1/results-pin6/`):

| Step | Exit | Wall (s) |
|---|---|---|
| env, pins, pin5_base_stage | 0 | 0.3, 8.7, 5.6 |
| pin5_base_build (1,209 modules) | 0 | 1,936.0 |
| main_stage, unify_preflight (0 stale source hashes) | 0 | 18.0, 3.0 |
| unify_build | 0 | 4,602.8 |
| complete_build | 0 | 292.4 |
| keys_build | 0 | 9.1 |
| collect | 0 | 0.6 |

Totals: 2,788 modules compiled, 0 failures, 0 swaps, 0 non-zero exits, sum of per-module wall time 14,182 s,
largest per-module peak RSS 7,225,200 KiB (`main_cone10`; the scope limit is 8 GiB). The run took 1 h 55 min of
wall time (17:00:42Z to 18:55:19Z). RELEASE1's replay compiled 2,781 modules and its key-release run added 5 (2,786 receipts);
the PIN-6 replay has the same 1,209 base modules and adds the two `expiry6` modules (2,781 + 2 + 5 = 2,788).

Audit tables from the replay equal the committed ones byte for byte (`unify10/axioms.tsv`, `clientproof10/axioms.tsv`,
`complete/axioms-audit11.tsv`, `keysproof/axioms-keys.tsv`): 124 + 31 + 20 + 17 declarations, 181 distinct, union of 86 axiom
names, 0 outside the RELEASE1 baseline, 49 of 49 reference rows reproduced, 17 of 17 documented headline sizes matched,
no `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`. The `#print axioms` list of every headline,
including the four `V2.Expiry6` theorems, is the corresponding row of `unify10/axioms.tsv`.
`clientproof10/runs.tsv` and `unify10/runs.tsv` are the receipt tables of this replay.

Later commits on the branch change only documents and the result tables in `release1/results-pin6/`; no Lean,
generator or pin file differs from the replayed revision.

Not covered by this replay: the Rust side of PIN-6 (ELF build, LiteSVM suites, wallet), which belongs to the
PIN-6 candidate record (`pin18/`) and was not rerun here; the proofs above are about the Aeneas translations of the PIN-6
sources and are connected to the ELF only through the pin records.
