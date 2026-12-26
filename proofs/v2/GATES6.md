# V2-PIN-6 gates: record fixtures, mutants, forged proofs, expiry tests, wallet suites

This note records the Rust and test work that ports the V2-PIN-5 record fixtures, mutant suite and forged-proof gates to the V2-PIN-6 candidate described in [V2-PIN-6.md](V2-PIN-6.md), and adds tests for the expiry slot and for the client R12 expiry change. No Lean file was touched and nothing was deployed. Every run used LiteSVM or the local validator stand-in; no network transaction was sent. The logs are in [v2-pin6-evidence/gates6](v2-pin6-evidence/gates6). All Rust runs were release builds inside a systemd scope with `MemoryHigh=6G`, `MemoryMax=8G` and `MemorySwapMax=0`, at most three jobs.

Target of every run: the four ELFs in `pin18/pin18-elf.tsv` (Pool `74863c57`, verifier N `e164995b`, registry `0ff3ed91`, upload `cd59a36c`), the source tree reproduced by `pin18/v2_pin6.py` from base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, and client R12 as modified by this note. Proof size is 65,372 bytes in every run.

## Overlays added

`pin18/patch_record_pin6.py` turns the V2-PIN-5 record fixture and record negative harnesses into their V2-PIN-6 forms. `pin18/run_mutations_pin6.py` is the mutant campaign for the V2-PIN-6 ELFs. `pin18/v2_pin6.py` gained the corrected client R12 (below), the new expiry test files, a `aspisWarpSlot` method in the LiteSVM RPC stand-in, the V2-PIN-6 ELF hashes in the wallet end-to-end and CLI scripts, and the expiry cases in the CLI matrix and the browser end-to-end script. The two harness inputs are checked by hash before patching.

## Record fixtures

Statement expiry is `0x0102_0304` (16,909,060) in both fixtures. Each run exited 0 in 5.4 s with a peak of 42.6 MB resident and no swap.

| Case | Proof bytes | Mutations rejected | Proof sha256 |
|---|---|---|---|
| withdrawal | 65,372 | 693 of 693 | `d20406375fc6faf6c2bbbf367e128aa1ef8ed872e0b6c00e4406c5ad98cacda1` |
| transfer | 65,372 | 693 of 693 | `9c9ce5d7d6d5a02eb6404aabee235e122e6843aa923bfd857fa8c86abfbcf9bd` |

The 693 are the 672 V2-PIN-5 mutations plus 21 expiry mutations: each of the four expiry bytes flipped with xor `0x01`, `0x80` and `0xff` (12), the values 0, 1, expiry minus 1, expiry plus 1 and `u32::MAX` (5), and four flips of the canonical-slice copy. These run against the native verifier, which encodes the decoded statement.

## Record negatives (LiteSVM, signed)

The record negative suite passes 95 of 95 (87 rejections with state unchanged, 8 acceptances; V2-PIN-5 had 61). Peak compute 1,270,312 units, below the 1,299,999 cap; 1.1 s, 57 MB resident. The new cases:

- 12 adapter cases `adapter_expiry_byte{b}_xor{m}`: each expiry byte of the statement flipped, rejected by the verifier.
- Boundary: clock equal to the expiry is accepted, for SPL and SOL.
- Expired by one slot, for SPL and SOL, and expired by a far-future clock: rejected with `PaymentExpired` (1,095,966,779) before any verifier CPI, and every protected account unchanged.
- A statement proved with an expiry already in the past (`spl5past`, expiry 100 at clock 150): rejected the same way.
- Expiry edited after proving to 0, minus one, plus one and `u32::MAX`: rejected by the verifier, not by the Pool check, except where the edited value falls below the clock (then `PaymentExpired`).
- The 12 byte flips after proving, each expected to be rejected by the verifier unless the flipped value is below the clock.

The first run of this suite failed on one expectation (`pool_expiry_byte1_xor01_after_proving`: 300 xor `0x100` is 44, below the clock, so the Pool rejects it first). The expectation was corrected in the patcher; the Pool was not changed.

## Mutants and forged proofs

Eighty mutants in all: the 70 of V2-PIN-5, including the reference mutants and the three forged-proof gates, plus ten expiry mutants (X01 to X10). Seventy-seven are killed. Three survive and are equivalent on the SBF path (below).

- Pool part: 61 of 61 killed, including the five expiry mutants X01 to X05 (check removed; `>` changed to `>=`; expiry truncated to 16 bits; wrong error code; one slot of grace).
- Verifier part, first pass: 15 of 18 killed; forged-proof gates 3 of 3. Each forged proof is rejected by the unmutated verifier and accepted by the mutated one, which then pays out 400,000,000 lamports.
- X10 (on-chain transcript absorbs `pay_bytes[..312]`, so the expiry bytes are unbound): killed by the first positive proof.

Survivors, all verifier mutants: X06 (decode sets `expiry_slot = 0`), X07 (encode writes zero in bytes 312 to 315) and X09 (decode reads the field big endian). The on-chain verifier hashes the raw 316 payment bytes (`CanonicalPublicSlices`) into its transcript; the decoded field is used by the Pool and by the native verifier, not by the on-chain transcript. These three mutants therefore do not change what the ELF computes, and no test over the ELF can kill them. They were re-run with the record negative suite added (`mutations_verifier_x06-x09_with_record`) and still survive. The expiry binding in the transcript is shown by X10 and by the 12 flipped-byte cases above, which are rejected by the ELF; the encode path of the native verifier is covered by the 693 fixture mutations. X08 (decode again requires bytes 312 to 315 to be zero) is killed.

Not done: a forged-proof gate in which prover and verifier are both mutated to leave the expiry out of the transcript, with a proof then accepted under a different expiry. X10 covers the verifier side only.

## Client R12 and the wallet fix

The R12 overlay in V2-PIN-6.md set the browser expiry to `balance.through_slot` plus the window. Two defects:

1. `balance` is local to one call of `handleFlow` and is undefined during a payment or withdrawal step unless a pending-payment guard refreshed it. The unmodified R12 browser suite fails at its first private send with `TypeError: Cannot read properties of undefined (reading 'through_slot')` (`control_r12_unfixed_signature.log`).
2. The scan slot is a finalized read, so it can be 32 slots or more behind the confirmed clock, and an idle wallet can be arbitrarily far behind. Even where `balance` exists, a stale scan gives an expiry that is already past or has most of its window gone when the payment is submitted.

Fix: `v2-browser-wallet/web/expiry.js` (`expirySlot`) makes one confirmed `getSlot` read when the payment is prepared and adds the window; `rpc_bridge.js` exposes `bridge.currentSlot`; `flow-worker.js` calls it. The function saturates at `u32::MAX` and throws when the slot is unavailable instead of falling back to a stale value. The overlay also writes the new wasm hash into `WASM_INTEGRITY` in `flow-worker.js`; R12 had changed the wasm without updating it. The recorded wasm sha256 is `b717ef30499ec347da42ec71b384fb9b8a695cbcf0c878486fc0b6ad5b69512f`, and the integrity value is `sha256-txfvMEmew0faQuxxs4T7m4ppXLzwyHhIb8C2rVtpUS8=`.

Tests of the change:

- `v2-browser-wallet/test/expiry-v2.test.mjs`: five node tests (window arithmetic, saturation, a fresh read for every call, rejection of null, undefined, NaN and negative slots, and rejection of a bad window). All node tests: 30 of 30.
- Browser scenario `V2_SCENARIO=expiry`: a payment, then the validator clock warped 1,000 slots forward (`aspisWarpSlot`), then a withdrawal. The second payment's expiry (1,473) is 103 slots after its settlement slot (1,370) and 473 slots after the first payment's settlement; both settle. A scan-based expiry would have been 1,000 slots stale. Run: pass, 26.4 s, 99 MB.
- In the three key-mode suites the audit reads every one of the eight verify transactions and checks the slot gap before expiry is between 0 and 150: signature 87 to 105, random 101 to 104, password 102 to 105 slots.
- CLI matrix: `--expiry-window 400` on one transfer per pool is honoured (window between 150 and 400 slots at settlement; two such settlements). The audit over the eight settlements gives 80 to 334 slots before expiry.
- CLI expired payment: `--expiry-window 0` on a withdrawal in each pool. Nothing settles and the CLI exits non-zero. The message is `outcome unknown: relayer status poll timed out; new payments stay blocked until a scan shows this payment spent or its lane advanced`; it does not name `PaymentExpired`. The Pool-level rejection is covered by the signed LiteSVM cases above; the CLI itself does not report the cause. A first version of this test ran the SOL case with the passphrase that the matrix had rekeyed earlier, so the SOL withdrawal failed at authentication and proved nothing about expiry. The test now uses the current passphrase and asserts that the failure is not an authentication failure.

## Browser and CLI suites

Client R12 was built on the build host from the pin tree plus overlay: `wallet_v2`, `relayer_v2`, `cosigner_v2`, `setup_v2`, `keeper_v2`, `cli_wallet_v2` (also with `test-crash-hooks`), `v2-litesvm-rpc` and the wasm module. Cargo tests: `v2-browser-wallet` library 52 passed (2 ignored); `v2-wallet-service` 31 passed (13 + 4 + 14).

| Suite | Result | Wall (s) | Peak RSS (MB) |
|---|---|---|---|
| browser, signature | PASS | 94.9 | 98 |
| browser, random seed | PASS | 95.8 | 99 |
| browser, password | PASS | 100.4 | 98 |
| browser, signature to phrase migrate | PASS | 22.9 | 98 |
| browser, expiry scenario | PASS | 26.4 | 97 |
| CLI matrix, 8 payments, SOL and SPL | PASS | 449.5 | 43 |
| CLI keys | PASS | 82.3 | 67 |

Peak RSS is that of the python driver reported by `time`; the browser and the validator stand-in are children and are not included. The matrix wall time rose from 260 s in the first run to 449 s in the last because the build host was running other jobs.

Compute and proof size (measured): CLI matrix 1,244,252 to 1,263,371 units, all eight proofs 65,372 bytes; maximum 1,263,371 (SPL withdrawal, fee 37). Record negatives maximum 1,270,312. The V2-PIN-6 note records 1,268,670 for its matrix and 1,280,107 for the worst case over the negative and lifecycle suites; none of these exceeds 1,299,999.

## Pin status

`pin18-client-r12.sha256` now lists 75 files (the previous 70, with changed hashes for the files edited here, plus `expiry.js`, `expiry-v2.test.mjs`, the LiteSVM RPC `main.rs`, and the two CLI scripts). `pin_check18.sh` checks the new count and the evidence in `gates6`; it passes 7 of 7. ELF hashes and the verifier, Pool and prover source lists are unchanged. `pin_check5.sh` fails 2 of 38 checks (`v2-pin4.sha256` and `v2-pin5.sha256`, because `FAERIE-V2.md`, `SENTINEL.md` and `V2-PIN-5-CANDIDATE.md` changed after PIN-5); this predates this work.

## Open

- The Lean proofs listed in the V2-PIN-6 translation diff are not rechecked against the new emission.
- The three equivalent verifier mutants above, and the missing two-sided forged-proof gate for the expiry bytes.
- The CLI does not report an expired payment as expired.
- The mutant campaign ran once on the final ELFs; the expiry-only reruns (X06 to X09 with the record suite, X10) are separate logs.
