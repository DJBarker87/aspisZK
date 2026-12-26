# Relayer operation and wallet recovery on V2-PIN-5

The [Python overlay](harden7/overlay.py) connects the relayer and deposit cosigner to a quorum of RPC providers, delegates long-lived signing keys to separate processes and terminates TLS at each listener. The CLI can rebuild a spending wallet from its 24-word seed and finalised chain history. I tested the changes against the PIN-5 verifier and pool in signed LiteSVM. The [source comparison](harden7/check_overlay.py) covers every file under `programs`, `crates` and `v2-browser-wallet`, including all 419 inputs to the client translation.

## What the services accept

Configure `rpc_urls` with 2 to 16 distinct host and port pairs. The default `rpc_threshold` is floor(n/2) + 1 for n endpoints. A larger threshold up to n is valid. The services require HTTPS and reject user information, queries, fragments and redirects. The explicit `allow_loopback_http` option permits local simulation. The old development switch cannot relax these requirements.

Both processes register a quorum at startup. After registration a call to the shared RPC function with an unregistered endpoint fails. At startup the providers must reach the threshold for the genesis hash. The services take the threshold-th highest finalised slot as the lower bound for contextual replies. For each read they send the same JSON-RPC request to all providers and validate the response identifiers. For account, balance and blockhash reads they compare the entire value and report the lowest context slot among agreeing providers. For signature status, simulation and transaction reads they compare the fields consumed by the service, including the outcome. The relayer accepts expiry only when a quorum reports heights above the last valid height. The relayer broadcasts identical signed bytes and checks the returned signature against the payer signature. The keeper and setup tools retain their original transports.

Start a separate `signer_v2` for each role. The signer reads `key_path` from its own configuration and binds an unused absolute `socket_path` in a private directory. Give the relayer `funding_signer_socket` and `funding_pubkey`, and give the deposit cosigner `deposit_sponsor_signer_socket` and `deposit_sponsor_pubkey`. The socket has mode 0600. The signer restricts programs, direct transfers and hourly totals. The client verifies the response digest, exact message and Ed25519 signature. The relayer generates a staging key for each payment and retains the private recovery record after refund. An unresolved sweep leaves the record available for retry.

Both listeners terminate TLS in [rustls](harden7/transport.rs). Under `tls_terminator`, supply a PEM certificate chain in `cert_path`, a private PEM key in `key_path`, `min_tls_version` of `1.3` or `1.2`, `max_body_bytes` up to 262,144, `request_timeout_secs` up to 120 and an empty `trusted_proxy_peers` array. The services admit at most 128 connections each. The read deadline includes the handshake. Direct TCP peer addresses determine the limits, including for health requests. Forwarded headers cannot change the address. The defaults per 60 seconds are 20 POST and 600 GET requests per address, and 300 POST and 6,000 GET requests globally. The services persist POST counters and reject a policy inconsistent with saved counters.

## Recovery from the seed

For a default tree wallet, pipe the backup phrase into `cli_wallet_v2 recover` on standard input. Supply an empty `--store`, a new unlock secret through `--passphrase-env` or `--passphrase-file`, the public deployment arguments from `init`, `--expected-genesis` and `--rpc`. The command refuses terminal echo, conflicting key inputs, invalid phrases and occupied stores. With no identity file argument, `restore` follows the same path.

The wallet scans from slot zero. For public deposit owners and decrypted receiving addresses the wallet derives owners until every candidate matches or all 2²⁰ address indices have been tested. An unrelated deposit can require the full search. Change keys derive from the note salts. The wallet verifies all eight lane counts and roots and compares the set of spent nullifiers from the transactions with the finalised marker accounts before saving a balance. The ordinary incremental scan retains its 20-address gap limit.

Recovery requires complete finalised history and delivery data from a trustworthy RPC source. Only addresses observed on chain contribute to the recovered address counter. Unused addresses, private labels, pending submissions and local proving nonce reservations cannot be reconstructed from finalised transactions. A restored wallet starts a fresh nonce log and requires fresh operating-system entropy. The operator must reconcile outstanding submissions before resuming payments.

## Measured results

The [signed test](harden7/test_services.py) started two loopback RPC front ends to the same LiteSVM instance with signature verification enabled. Each run included three deposits, two private transfers and a fresh recovery of the sender and recipient. After a deposit at address 43 the restored wallet recovered 6,000 units, chose 44 as the next address and spent 3,000 units from the recovered 3,500-unit note. A second restore found 3,000 remaining units. The recipient recovered 3,500 units. The SPL cosigner obtained three sponsor signatures. Each funding signer signed twice.

| Asset | First transfer CU | Restored transfer CU | Sender recovery (s) | Recipient recovery (s) |
|---|---:|---:|---:|---:|
| SOL | 1,240,122 | 1,240,900 | 2.584 | 2.597 |
| Legacy SPL | 1,240,449 | 1,243,795 | 2.574 | 2.598 |

Each CU figure covers verification and settlement in one transaction after staging the 65,372-byte proof. The highest observation left 56,205 CU below 1,300,000.

The relayer returned HTTP 503 when providers disagreed about either destination account data or rent. After the configured three POST requests from one address, a fourth received 429 even after restart. A second address succeeded. The tests also covered plaintext, an untrusted certificate, a TLS 1.2 client against a 1.3 minimum, a stalled request, excessive body length, unsafe signer paths, malformed responses, a missing signer, a signature on a different message, incomplete history, repeated cursors and missing markers. [Rust tests](harden7/checks.rs) check both provider calls for each read method and refusal of a direct endpoint after registration.

| Run | Exit | Wall (s) | Peak RSS (KiB) |
|---|---:|---:|---:|
| Release tests, 54 service and 5 CLI | 0 | 10.36 | 353,276 |
| Release service binaries and CLI, warm caches | 0 | 9.81 | 369,100 |
| Simulator fixture setup binary | 0 | 4.15 | 335,856 |
| Signed SOL | 0 | 31.57 | 43,268 |
| Signed SPL | 0 | 31.95 | 42,964 |
| PIN-5, 38/38 | 0 | 0.27 | 16,592 |
| Pin 20, 8/8 including pin 19, 6/6 | 0 | 23.51 | 112,688 |
| Overlay source comparison | 0 | 1.10 | 23,216 |

The peak RSS figures are process maxima from the time utility. All runs recorded zero swaps. The pin 19 and 20 checks cover the repository's separate R12 and R13 reconstructions. I applied the service overlay only to PIN-5. The two loopback front ends exercise agreement and disagreement. Production requires independently operated providers and operating-system restrictions that prevent the service processes from opening signer key files.

## Reproduction

Start from the PIN-5 release workspace at `5f86b572a7a`, reconstructed from base `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. Run the overlay from this branch against a separate clean copy in `TREE`. The [input hashes](harden7/inputs.sha256) identify the earlier service implementation. The overlay verifies [output hashes](harden7/outputs.sha256). The optional fixture setup binary reads newly generated SPL keys retained in the private run directory. The [binary hashes](harden7/binaries.sha256) identify the measured builds.

Run the release commands in a Linux user scope with `MemoryHigh=6G`, `MemoryMax=8G` and `MemorySwapMax=0`. The CLI has its own workspace. Sharing the service target directory produced incompatible Rust types during compilation, so the commands below separate the caches.

```sh
bash docs/v2-128/pin_check5.sh .
bash docs/v2-128/pin20/pin_check20.sh .
python3 -B docs/v2-128/harden7/check_overlay.py
V="$PWD/docs/v2-128"
python3 -B "$V/harden7/overlay.py" "$TREE" --fixtures
cd "$TREE"
cargo +1.94.1 test --release --locked --offline -j2 -p v2-wallet-service
cargo +1.94.1 build --release --locked --offline -j2 -p v2-wallet-service --bins
for action in test build
do
  cargo +1.94.1 "$action" --manifest-path docs/v2-128/cli-wallet/Cargo.toml \
    --release --locked --offline -j2 --target-dir cli-target
done
```

Place the recorded `v2-litesvm-rpc` executable beside the service binaries. With Python 3, solders 0.27.1, OpenSSL and curl, run the following in the same capped environment. Each run requires a fresh directory. Retain the private fixture directories and their keys.

```sh
for asset in sol spl
do
  python3 -B "$V/harden7/test_services.py" "$RUN/$asset" "$ELF" "$AUX" "$NOOP" \
    target/release cli-target/release/cli_wallet_v2 "$asset"
done
```

`ELF` contains the PIN-5 pool and verifier. `AUX` contains the registry and upload programs. `NOOP` names the SPL no-op binary. The harness checks the four Aspis program hashes before starting LiteSVM.
