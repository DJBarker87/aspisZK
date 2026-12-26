# Client R13: payment splitting and a 900-slot expiry window

Client R13 changes wallet files only. No program, ELF or file of the client-proof closure differs from client R12, so the programs and the `pin18`/`pin_check19` program hashes are those of V2-PIN-6. Verification and settlement still take place in one transaction per payment; a split payment is several ordinary payments, each with its own proof, transaction and relayer fee.

## What changed

**Expiry window.** The default `--expiry-window` of `cli_wallet_v2` and `wallet_v2`, and `DEFAULT_EXPIRY_WINDOW_SLOTS` in `web/expiry.js`, rise from 150 to 900 slots. A public devnet run measured 320 to 440 slots between setting the expiry and landing, so 150 slots expired on a slow path. The flag is kept. In the LiteSVM runs below every default-window settlement has an expiry 830 to 835 slots after its settlement slot. `WASM_INTEGRITY` is unchanged: rebuilding the wasm from R13 gives the R12 file, SHA-256 `b717ef30499ec347da42ec71b384fb9b8a695cbcf0c878486fc0b6ad5b69512f`.

**Splitting.** When no single note covers amount plus fee but the notes together do, both wallets send the payment as k ordinary one-input payments.

* Selection rule. A note can pay `value - fee` (notes with `value <= fee` cannot pay). k is the least number of notes whose payable values add up to the amount. The k notes are drawn one at a time, uniformly at random (operating-system or `crypto.getRandomValues` randomness), from the notes that still allow completion in k parts. The last note drawn pays the remainder and keeps the change; every other part pays `value - fee` and leaves no change. Parts are sent in descending order of amount. Every part therefore uses a distinct existing note, and no part waits for the change of another. The rule is implemented twice (`plan_split` in `cli-wallet/src/main.rs`, `planSplit` in `web/split.js`) and both are unit-tested.
* Approval. The whole plan is shown before anything is sent: number of parts, amount and fee of each part, total fees. The CLI prints it (`{"split_plan": ...}` on standard output) and sends nothing unless `--approve-split` is given or `yes` is typed on a terminal; on a pipe without the flag it refuses. `--no-split` and `--note-commitment` keep the single-note behaviour. The browser shows a plan view with a confirm and a cancel button.
* Journal. The plan is stored in the wallet's encrypted store (the CLI store, the browser secret store) with a state per part: planned, submitted, settled. A part is marked submitted just before the existing pending-spend reservation is written. Each part passes through the existing outcome-unknown and may-still-be-settling guards before its note is used.
* Failure. The first part that does not settle stops the plan. The wallet reports which parts settled, which have an unknown outcome and the amount still unsent, and never resends. `split-status` (CLI) and the home-page banner (browser) show an unfinished plan; `resume-split` and Resume scan, mark parts whose input note is spent as settled, show the remaining plan for approval and send only the unsent parts; `abandon-split` and Discard drop the journal. A part with an unknown outcome blocks later parts until a scan shows its note spent.
* Privacy cost. The recipient receives k notes, and an observer of the chain sees k payments close together, which reveals that one payer sent several payments in a short interval. For withdrawals the k withdrawals to the same address appear together. Both wallets say this in the approval view.

**Drain finding (DEVNET6).** The browser withdrawal of leftover SPL notes failed there with a page script error and then "missing proof field". Both messages come from the test harness, not from the wallet: the script error is `window.hiddenBalance` read before the post-step balance refresh had finished (`Cannot read properties of undefined (reading 'notes')`), and "missing proof field" is the harness reading `window.demoResult` after a later balance refresh had replaced the step's result with a balance result that has no `proof_bytes`. The two drain attempts in that run also overlapped on one browser profile, debugging port and stack offset, which produced the "may still be settling" refusals (the intended guard). I reproduced the second symptom locally while writing the split scenario: after a payment the page performs a background refresh, and a test that reads `window.demoResult` once the refresh has run sees the balance result. The page's per-step result is correct. The drain scenario (`V2_SCENARIO=drain`, `v2_wallet_e2e.py`) waits for the refresh instead and passes on an SPL pool: the leftover 326 and 200 units withdraw one note at a time (verify 1,256,244 and 1,252,424 CU), then a 0.4 withdrawal from two 0.2 notes runs as a 2-part split. This is an explanation backed by a local reproduction of the symptom; it is not a wallet bug and no wallet change was made for it. The split code does not rely on `window.demoResult`: the page records each part's `verify_cu` and `proof_bytes` in `window.splitReport.results`.

## Tests

All results are LiteSVM runs on the build host against the PIN-6 ELFs (pool `74863c57`, verifier N `e164995b`); logs and reports are in `wallet13-evidence/`.

| Suite | Result | Wall time |
|---|---|---|
| `cli_wallet_v2` unit tests (`split_tests`, 5 new) | 10 passed | |
| `v2-browser-wallet` lib tests | 52 passed, 2 ignored | |
| `v2-wallet-service` tests | 31 passed | |
| node tests (`test/*.test.mjs`, 10 new in `split-v2.test.mjs`) | 40 passed | |
| `test_cli_split.py` (new) | passed | 254 s |
| `test_cli_wallet_matrix.py` | passed, 8/8 matrix | 455 s |
| `test_cli_keys.py` | passed | 86 s |
| browser signature / random / password | passed | 91 / 95 / 100 s |
| browser `migrate` / `expiry` scenarios | passed | 23 / 25 s |
| browser `split` scenario (new) | passed | 53 s |
| browser `drain` scenario (new) | passed | 123 s |
| `pin_check19.sh` | 6 passed, 0 failed | |
| `pin_check20.sh` | 8 passed, 0 failed | |

`test_cli_split.py` covers, on both the SOL and the SPL pool: a 2-part transfer at fee 37, a 3-part withdrawal at fee 0, a 2-part withdrawal at fee 37 and a 3-part transfer at fee 0; the approval and refusal paths; and, on the SOL pool, an injected failure before part 2 (the plan stops after part 1 with 300 units reported unsent, a new payment is refused while the plan is unfinished, `resume-split` completes), `SIGKILL` after part 1 and `SIGKILL` between reservation and submission in part 1 (both resume and pay once), and `abandon-split`. The browser `split` scenario runs a cancelled plan (nothing sent), a 2-part private payment of 1.5 SOL from two 1.0 notes, an injected failure at part 2 followed by a reload and resume that does not resend part 1, and a 2-part withdrawal. The node tests cover the planner, the journal transitions, crash reconciliation and the wiring of the worker and page (the plan step sends nothing; each part passes the pending-spend guard; the loop stops at the first failure and has no retry; the plan is approved before the first part).

The existing browser suites needed the 900-slot expectations in `v2_wallet_e2e.py` and `test_cli_wallet_matrix.py`; nothing else in them changed. The CLI matrix reports settlement expiry gaps of 331 (the explicit `--expiry-window 400` case) to 834 slots.

## Measured compute units

Verification and settlement CU of each part (measured, LiteSVM; the limit is 1,299,999):

| Case | Pool | Parts (amount) | Verify CU per part |
|---|---|---|---|
| transfer, fee 37 | SOL | 363, 237 | 1,250,712; 1,248,520 |
| withdrawal, fee 0 | SOL | 300, 300, 100 | 1,245,255; 1,247,485; 1,248,978 |
| withdrawal, fee 37 | SOL | 337, 263 | 1,247,023; 1,246,670 |
| transfer, fee 0 | SOL | 200, 200, 100 | 1,246,739; 1,246,235; 1,243,594 |
| transfer, fee 37 | SPL | 363, 237 | 1,256,893; 1,254,007 |
| withdrawal, fee 0 | SPL | 300, 300, 100 | 1,246,799; 1,257,731; 1,251,445 |
| withdrawal, fee 37 | SPL | 337, 263 | 1,258,382; 1,265,556 |
| transfer, fee 0 | SPL | 200, 200, 100 | 1,243,834; 1,247,289; 1,243,310 |
| browser split scenario (SOL) | SOL | payments and withdrawals | 1,247,942; 1,247,760; 1,249,369; 1,250,671; 1,247,190 |
| browser SPL split withdrawal | SPL | 2 parts | 1,252,367; 1,257,398 |

The largest value over all parts is 1,265,556 CU (SPL withdrawal, fee 37), 34,443 CU below the limit; every proof is 65,372 bytes. A part is an ordinary payment, so these figures are those of the single-payment matrix.

## Client-proof closure

`xclient6/closure_check6.py` on the R13 tree (`--manifest-only`) reports "419 closure files agree" with `closure-sources6.sha256`, the list for R12; `pin_check19.sh` (R12 closure in all three modes) passes 6/6. `xclient/closure_check.py`, which compares with the PIN-5 manifest, reports the same 12 files on the R12 and the R13 tree (listed in `wallet13-evidence/closure-check-pin5-delta-files.txt`: eleven `crates/aspis-r1-cost-probe/examples/*.rs` files and `crates/aspis-statement/src/pool_v1/f5w24_types.rs`), and the two reports are byte-identical. They are the files the PIN-6 statement overlay changes; R13 changes none of them and no other file of the four closure crates or the root `Cargo.toml`. The existing wallet proofs therefore carry over to R13 unchanged, and no proof work is needed. The wallet crates (`v2-browser-wallet`, `v2-wallet-service`, `cli-wallet`) are outside the closure.

## Reproduction

`pin20/v2_wallet13.py TREE` takes a client R12 tree, checks the ten R12 inputs against `pin20-client-r12-pre.sha256`, replaces them and adds the three new files from `pin20/files/`, and checks the thirteen outputs against `pin20-client-r13.sha256`. `pin20/pin_check20.sh` runs `pin_check19.sh`, applies the R12 overlay and then the R13 overlay to a copy of the tree, checks the closure and that programs, crates and `Cargo.toml` are unchanged by the R13 step, and checks the 900-slot default and `WASM_INTEGRITY`.

## Corrections to the R12 record

`pin_check19.sh` item 6 (`closure_check6.py --client-apply`) failed on the V2-PIN-6 branch before this change (5 passed, 1 failed). The checker did not copy `docs/v2-128/wallet/litesvm-rpc` into its scratch tree and ran the client overlay without `--wasm-integrity`, so `flow-worker.js` did not match its recorded hash. I fixed both in `closure_check6.py`. The recorded hash of `cli-wallet/test_cli_wallet_matrix.py` in `pin18/pin18-client-r12.sha256` also differed from the overlay output by one trailing comment on line 720 (the file that was run lacked it); the record now carries the overlay output, `7e178f1a…`. No tested behaviour differs.
