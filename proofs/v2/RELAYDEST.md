# Withdrawal-destination reads through the relayer (client R11)

Before this change the browser wallet and both command-line wallets asked the user's RPC provider about the withdrawal destination: whether the account exists, its lamports, its owner and, for an SPL pool, its token-account state. The provider therefore learned who was being paid, from the user's network address, before the relayer submitted anything. [PQZOPEN.md](PQZOPEN.md) section 1.4 lists this as one of the two named exceptions to Z24 (reads independent of secrets). The relayer now answers these reads, and the wallets send the destination to the RPC provider only when the user has opted in.

The change is confined to the relayer service, the client wallets and their test harnesses. The four on-chain programs, the proof format and the formal model are untouched: the pinned ELFs hash as before (`aspis_pool.so` `48502802...`, `aspis_r1_cost_probe_program.so` `72256713...`, `aspis_registry.so` `c0327271...`, `aspis_upload.so` `aea11f3e...`), every proof is 65,372 bytes, and the largest measured verification in these runs is 1,271,591 CU against the 1,299,999 cap. The client candidate is `V2-PIN-5R11`, checked by [pin_check17.sh](pin_check17.sh) (8 of 8) on top of `pin_check5.sh` (38 of 38).

## 1. The endpoint

`relayer_v2` gains `POST /account-facts`. The request body is `{"address":"<base58 pubkey>"}` and nothing else (at most 256 bytes; any other shape returns 400). The address travels in the body so that it does not appear in a URL, which proxies and access logs routinely record. The relayer reads the account once from its own RPC at `finalized` commitment, asking for at most 166 bytes of data, and reads the rent-exempt minimum for a zero-length account. It answers:

| Field | Meaning |
| --- | --- |
| `commitment`, `slot` | `finalized`, and the slot of the read |
| `exists`, `lamports`, `owner`, `executable` | account state; a missing account gives `exists:false`, 0 lamports, null owner |
| `data_len` | `min(actual length, 166)`; the wallet decides only on 0 (plain SOL account) and 165 (token account) |
| `token` | for a legacy SPL token account of exactly 165 bytes: `mint`, `amount`, `state`, `is_native_flag`; otherwise null |
| `rent_exempt_min_0` | rent-exempt minimum for a zero-length account |

The response never contains the address, and error bodies are fixed strings (`rate limited`, `bad address`, `upstream rpc unavailable`), so an upstream error that names the address is not passed on.

Rate limiting is global and has two parts: a fixed one-minute window (`limits.facts_per_minute`, default 120, answering 429 when exhausted) and at most four concurrent upstream reads. The limiter holds a window start and two counters. It keeps no address, peer address or per-request record. The demo front end (`demo_server_v2.py`) additionally limits `/relay/account-facts` per client address and in total per hour (`limits.facts`, default 120 and 5,000), caps its body at 256 bytes and relays it unchanged.

Nothing in the endpoint writes a log line. The handler and the library code it calls sit between `BEGIN account-facts` and `END account-facts` markers in `v2-wallet-service/src/lib.rs` and `src/bin/relayer_v2.rs`, and a unit test fails if either region contains `println!`, `eprintln!`, `print!`, `dbg!`, `log::` or `tracing::`.

## 2. Wallet behaviour

Browser wallet. `web/dest-facts.js` implements the read: a synchronous `POST` to `<relayer>/account-facts`, validation of the reply's shape, and, only if the page passed `rpc_destination_fallback: true`, a fallback to `getAccountInfo` and `getMinimumBalanceForRentExemption` on the user's RPC that produces the same facts object. The page sets that flag from a checkbox ("If the relayer cannot be reached, read the destination from my RPC provider (the provider then sees it)") that is unchecked by default, shown only for public withdrawals, and not stored. Without the flag, a failed relayer read stops the withdrawal with a message that says so. `flow-worker.js` uses the facts for the pre-withdrawal checks (plain SOL account, rent minimum for an empty account, SPL owner, mint and starting balance). The settlement check after the relayer reports `settled` reads the destination balance through the new bridge operation `account_facts` (`rpc_bridge.rs`, `ReadRpc24::destination_native_balance` and `destination_token_amount`). The wasm changed (`rpc_bridge.rs`, `local_payment_v2.rs`), so `WASM_INTEGRITY` in `flow-worker.js` was updated to the new hash.

Command-line wallets. `cli_wallet_v2` and the earlier `wallet_v2` read the destination with `POST <--relayer>/account-facts` before the withdrawal and again after settlement. If the relayer read fails, the command exits with an error that names `--allow-rpc-destination-reads`; with that flag the same facts come from the user's RPC. `wallet_v2` carries a copy of the same code as `cli_wallet_v2`, so the two share one behaviour.

One consequence for the settlement check. The nullifier marker is still read from the chain through the user's RPC, but the destination's balance after the withdrawal is now the relayer's statement, so the final comparison `after == before + amount` is a consistency check against a party that also supplied `before`. It cannot cause a loss: the Pool program enforces the amount and the destination on chain, and the relayer's own preflight checks the destination before it spends anything. A user who wants the independent read passes the opt-in flag (CLI) or checks the box (browser), at the cost of sending the destination to the RPC provider.

## 3. What the relayer, and others, learn

The relayer learns the destination when the wallet queries it, and would learn it at submission anyway. It additionally learns destinations that a user queries and then does not withdraw to. The relayer's own RPC provider already received the destination in the relayer's preflight (`getMultipleAccounts` in `preflight_submission`); it now also receives the facts read, from the relayer's network address and not the user's. The demo front end, when present, forwards the body and does not log it. The destination still becomes public in the settling transaction.

## 4. Audit of every wallet RPC read

Each read below was traced to the source of its arguments. "Not secret" means the argument is a constant, a deployment value, a public address of the connected Solana account, or pool state that every wallet reads in the same way. The table covers the browser wallet (`v2-browser-wallet/web/*.js`, `src/rpc_bridge.rs`, `src/local_payment_v2.rs`), `cli_wallet_v2` (`docs/v2-128/cli-wallet/src/main.rs`) and `wallet_v2`.

| Read | Where | Argument | Verdict |
| --- | --- | --- | --- |
| Withdrawal destination: `getAccountInfo`, `getMinimumBalanceForRentExemption`, `getBalance` or token-account read, before and after settlement | `flow-worker.js`, `rpc_bridge.rs`, `main.rs` (`destination_facts`), `wallet_v2.rs` | User-chosen destination | Secret-dependent. Moved to the relayer; the RPC provider receives it only on opt-in |
| `getAccountInfo` of the checkpoint account | `local_payment_v2.rs` (`ReadRpcTransportAdapter24`) | Checkpoint sequence chosen from pool state (`flow-config` in the browser, `maybe_checkpoint` in the CLI), not from the spent note | Not secret. Shows the provider the time of a spend |
| `getMultipleAccounts` of the eight lanes in fixed order | `local_payment_v2.rs` (`read_all_8_lanes_24`), `main.rs` | Fixed addresses | Not secret; the e2e suite checks that no single-lane read occurs |
| `getProgramAccounts` for lanes and for all `ASNF24V1` markers | `balance.js`, `local_payment_v2.rs`, `main.rs` | Pool program, fixed sizes and magic | Not secret |
| `getProgramAccounts` marker scan after settlement | `local_payment_v2.rs` (`verify_settlement_24`) | Pool program, fixed filter | Not secret; the marker address is checked locally after the bulk read |
| `getSignaturesForAddress` on the pool, with `until` and `before` | `balance.js`, `main.rs` (`cmd_scan_inner`) | Pool address; `until` is the profile's last synchronisation point | Secret-dependent in one respect: the cursor lets a provider recognise a returning profile. Unchanged; this is the remaining Z24 exception |
| `getTransaction` for every pool signature, and for the pool creation signature | `balance.js`, `main.rs` | Pool history, deployment constant | Not secret |
| `pool-index?after=<cursor>` on the page origin | `balance.js`, `rpc_bridge.js` | The same scan cursor | Same as the `until` cursor; goes to the page origin, not the RPC provider |
| `getLatestBlockhash`, `getSlot`, `getFeeForMessage` | `browser_flow_v2.rs`, `main.rs` | None | Not secret |
| `getGenesisHash` | `main.rs` (`verify_genesis`) | None | Not secret |
| `sendTransaction`, `getSignatureStatuses`, `getTransaction` of the wallet's own deposit | `deposit-reconcile.js`, `flow-worker.js`, `main.rs` | Signature of the wallet's own deposit, signed by the connected Solana account | Not secret: the account and the deposit are public on chain, and the provider already received the transaction |
| `getBlockHeight`, `isBlockhashValid` for a pending deposit | `deposit-reconcile.js` | The pending deposit's blockhash | Not secret, same reasoning |
| `getBalance`, `getTokenAccountBalance` of the connected account; `flow-config?wallet=` | `page.js` | The connected public Solana address | Not secret; it is the account that signs the deposit |
| `getTransaction` of the signature in a disclosure package | `main.rs` (`verify-disclosure`) | Signature supplied by whoever runs the verifier | Secret-dependent for the verifier, who chooses which payment to check. Unchanged; run by a third party on a package the user chose to disclose |

No read takes a spending key, viewing key, note commitment, nullifier, marker address or output lane chosen by the payment as its argument. After this change the withdrawal destination is no longer sent to the RPC provider by default. Z24 therefore stays Partial with one named exception, the scan cursor.

## 5. Results

Everything below ran on the build host in `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` scopes with release builds, `-j3`, `--locked --offline`, the four pinned ELFs, signature verification on and the 1,299,999 CU cap. Peak RSS for the Python suites is the driver process. Times and exit codes are in [pin17/runs.tsv](pin17/runs.tsv); swaps were 0 in every row. Source revision: base `4208a7eae78` plus the commits of this branch.

Unit tests (measured):

| Target | Result |
| --- | --- |
| `cargo test -p v2-wallet-service --release` | all pass, including nine new tests for the endpoint: missing, plain, token and capped-length accounts; one sliced `finalized` read and one rent read per request; rate window and concurrency cap; malformed bodies rejected with no upstream call; no address in replies or errors; no logging calls in the marked regions |
| `cargo test -p v2-browser-wallet --release --lib` | 52 passed, 2 ignored (51 before, plus the facts parser) |
| `node v2-browser-wallet/test/*.test.mjs` | 7 of 7, including the new `dest-facts-v2.test.mjs`: relayer success sends one POST whose body holds only the address and never calls the RPC; every relayer failure without the opt-in refuses and never calls the RPC; the opt-in path calls the RPC for the account and the rent minimum |

Signed LiteSVM suites (measured):

| Suite | Result | What it shows about destinations |
| --- | --- | --- |
| Browser, signature mode | PASS, 176 of 176 relayer transactions clean, max 1,255,070 CU | 5 withdrawals to 4 destinations; 187 requests traced at the RPC proxy, 0 name a destination |
| Browser, recovery-phrase mode | PASS, max 1,259,295 CU | 205 requests traced, 0 name a destination |
| Browser, Solflare plus password | PASS, max 1,270,997 CU | 205 requests traced, 0 name a destination |
| Browser migration, signature to phrase | PASS | no withdrawals |
| `cli_wallet_v2` key suite | PASS, max 1,241,781 CU | |
| `cli_wallet_v2` matrix (8 payments, encryption, crash recovery, refusals) | PASS, max 1,271,591 CU | for each pool, the fee-37 withdrawal passes through a tracing proxy in front of the RPC (15 requests, 0 name the destination); a relayer that answers 503 on `/account-facts` makes the fee-0 withdrawal fail without the flag, with an error naming it, and succeed with it, and in that case the traced requests do name the destination, which confirms the trace can see it |

The RPC trace in the browser suite is a test-only facility of the demo server (`V2_DEMO_RPC_TRACE`), unset in every deployment, that appends each proxied RPC request body to a file the suite reads and deletes.

Built artefacts (measured, hashes in [pin17/artifacts.tsv](pin17/artifacts.tsv)): `v2_browser_wallet_bg.wasm` 2,321,328 bytes `85c9efe7...`, `v2_browser_wallet.js` unchanged from client R10, `cli_wallet_v2` `484e5bdb...`, `wallet_v2` `77c8b3eb...`, `relayer_v2` `fceb9c5d...`. A scan of the relayer, CLI and wasm artefacts for `/home/` and the build-host login found no matches.

## 6. Pin status

`pin_check5.sh` passes 38 of 38. `pin_check16.sh` (client R10) hashes eleven of the files changed here and the wasm, so it fails by design on the new tree, as `pin_check15.sh` did after R10. [pin_check17.sh](pin_check17.sh) is the R11 candidate and passes 8 of 8: the 55 unchanged pin16 client files are byte-identical, the 11 changed files and two new ones (`web/dest-facts.js`, `test/dest-facts-v2.test.mjs`) match [pin17/folded-client.sha256](pin17/folded-client.sha256), the two changed relayer sources match [pin17/service.sha256](pin17/service.sha256), 120 other pin7 files and the seven Aeneas prover inputs are untouched, the SRI constant equals the recorded wasm hash, the four ELFs are unchanged, and the evidence files in `pin17/` satisfy the CU, proof-size, leak and destination checks.

## 7. Open items

The scan cursor (`until` in `getSignaturesForAddress`, `after` in `pool-index`) still identifies a returning profile to the provider or index server. The post-settlement balance comparison relies on the relayer unless the user opts in. The relayer is a single party that sees each queried destination together with the requester's network address; hiding that address from the relayer needs a transport layer that this change does not add.
