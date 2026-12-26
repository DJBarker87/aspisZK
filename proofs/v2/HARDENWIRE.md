# V2 service hardening wiring (H1 to H4)

Status: implemented and tested locally; branch `v2-128-hardenwire`, pin V2-PIN-5. Nothing here is deployed, and no claim about the 128-bit target changes: the security target for the V2 verifier is still established or not by the documents that derive it, not by this service work.

## What this adds

`PARITY3.md` lists four hardening rows (H1 to H4) whose primitives exist in `hardening/` (`rpc_quorum`, `unix_signer`, `execution_journal`, `tls_ratelimit`) but were not used by the service binaries. This change connects them to `relayer_v2` and `cosigner_v2`.

The pinned sources (`v2-wallet-service`, `hardening/`, pin7 and pin15 hashes) are not edited. The wiring is an overlay in `docs/v2-128/hardenwire/`: `overlay.py <tree>` checks that `lib.rs`, `relayer_v2.rs` and `cosigner_v2.rs` in a scratch copy still match their pin7 hashes, then replaces them and adds `hardened.rs` and `bin/signer_v2.rs`. No dependency or lockfile changes were needed. Adopting the overlay into the release tree would be a new pin.

| Row | Wiring |
| --- | --- |
| H1 | Every RPC call of both services goes through an N-endpoint quorum (`rpc_urls`, `rpc_threshold`). |
| H2 | The funding and deposit-sponsor keys live in a separate `signer_v2` process behind a private Unix socket. |
| H3 | The terminal verify-and-settle transaction of the relayer is recorded in the hash-chained execution journal, with a finality join and crash recovery. |
| H4 | Per-IP and global request limits in both services, and a validated TLS-terminator description. |

## H1: RPC quorum

`init_quorum_from_config` reads `rpc_urls` (or one `rpc_url`), `allow_loopback_http` and `rpc_threshold`. Each URL passes `ValidatedRpcUrlV2` (HTTPS only; plain HTTP only to loopback when `allow_loopback_http` is set). The threshold must be a strict majority, so two endpoints require both to agree. The quorum is registered under an internal endpoint string, and `rpc_call` routes that string to the quorum, so the roughly thirty existing call sites are unchanged.

A read is sent to every endpoint, its result is reduced to a per-method normal form (volatile fields such as `context.slot` are dropped), and it is accepted only if at least the threshold of endpoints return the same normal form. Disagreement or too few answers is retried up to five times, then refused with an error. `sendTransaction` is broadcast to all endpoints; it succeeds if at least one provider accepts it and every acceptance returns the same signature. At startup the quorum checks that all endpoints report the same genesis hash and records a startup receipt and a minimum slot. This differs from `TwoProviderRpcQuorumV2`, which requires identical `context.slot` and is too strict for live providers.

Limits: a provider that lags by several slots makes reads fail rather than return stale data; the relayer treats that as a retryable error. Agreement is between endpoints, so independent providers are needed for the property to mean anything. In the local matrix both endpoints are the same simulator reached through two URLs, so the matrix exercises the code path, not provider independence.

## H2: signer process

`signer_v2 <config>` loads one key, binds a socket in a `0700` directory with mode `0600`, and answers framed requests (`ASH2`, checksummed, bound to the startup receipt and a request digest). It parses the message and applies a policy before signing: the key must be the fee payer; every program must be on an allow-list; the key may not fund account creation; a system transfer out of the key is allowed only to another signer of the same message and within a per-transfer, per-hour amount and per-hour count. It returns the wire transaction with only its own signature filled. The service re-parses the reply, checks that the message equals the one it sent, and verifies the signature against the configured public key.

Services take `funding_signer_socket` with `funding_pubkey` (relayer) and `deposit_sponsor_signer_socket` with `deposit_sponsor_pubkey` (cosigner, or relayer with `allow_colocated_cosign`). `*_key_path` is refused unless `ASPIS_V2_DEV_INSECURE=1`. If the socket is absent or the signer refuses, no message is built for sending and no transaction is submitted.

Remaining in-process keys: the per-payment staging key (`base_kp`) is ephemeral, holds at most the staging budget of one payment, and its seed is written to the `0600` recovery record so staging rent can be recovered after a crash. That is unchanged from the pinned relayer and is not covered by H2.

## H3: execution journal

The terminal transaction follows this order, each step durable before the next: blockhash through the quorum; compile and sign; agreed `simulateTransaction` of the exact signed bytes; journal `Simulated`, `Signed`; a pending record (signature, last valid block height, wire bytes); journal `Submitted`; broadcast; poll the agreed `getSignatureStatuses` and `getTransaction` through the finality join until finalized; journal `FinalizedSuccess` or `FinalizedFailure`. The journal key is the nullifier plus an attempt number.

Recovery runs at startup and every five seconds. For each pending record it resolves from agreed chain state only: finalized (journal updated, board entry updated), still pending (the same signed bytes are re-broadcast, which cannot execute twice), or expired once the agreed block height exceeds the last valid height (`ExpiredBeforeLand`, after which a fresh attempt number is allowed). It never signs a second transaction while an attempt is unresolved, and `check_admit` refuses a nullifier that has a finalized or unresolved attempt before anything is funded. A tampered journal stops startup.

The existing `.base` recovery records and their sweep are kept unchanged and still run after journal recovery.

## H4: per-IP limits and TLS terminator

Both services read `tls_terminator` and `rate_limit`. POST and GET have separate per-IP and global limiters (defaults, per 60 s: POST 20 per IP and 300 global; GET 600 per IP and 6000 global; 4096 tracked IPs). `/health` is exempt. A denied request gets HTTP 429. The POST limiter state is persisted so a restart does not reset it.

The services speak plain HTTP and must sit behind a TLS terminator on the same host. `tls_terminator` describes it and is validated at startup (`TlsProxyConfigV2::validate`): `cert_path` and `key_path` (private files), `min_tls_version` of `1.2` or `1.3`, `max_body_bytes` at most 256 KiB, `request_timeout_secs` at most 120, and `trusted_proxy_peers` (the proxy's addresses). It is required unless `ASPIS_V2_DEV_INSECURE=1`. A listener that is not on loopback is refused unless `trusted_proxy_peers` is non-empty.

Expected setup:

1. Bind the service to `127.0.0.1` and list `127.0.0.1` in `trusted_proxy_peers`.
2. Terminate TLS 1.3 (or 1.2) in nginx or Caddy with the certificate named in the config, `client_max_body_size` and timeouts no larger than the config values, and forward to the service.
3. The proxy must set, not append, `X-Forwarded-For` to the connecting client address (`proxy_set_header X-Forwarded-For $remote_addr;`). The service takes the first entry only when the TCP peer is a trusted proxy and ignores requests with several such headers, so an appended header would let a client choose its own limiter key.
4. Do not publish the service port.

## Development switch

`ASPIS_V2_DEV_INSECURE=1` allows one RPC endpoint, `*_key_path` keys and a missing `tls_terminator`, for loopback listeners only, and prints a warning. It exists for local suites. The matrix below runs without it.

## Tests

Measured on a Linux build host, release profile, `cargo test -p v2-wallet-service --release --locked --offline`, exit 0, 0.66 s, peak RSS 119 MB, no swap: 38 tests pass: 14 pre-existing relayer tests, 4 keeper tests, 4 pre-existing hardening-integration tests and 16 new ones (3 in the relayer, 13 in `hardened`), which include the four required scenarios.

- `quorum_disagreement_on_simulation_refuses_to_submit` (relayer, mock providers): providers disagree about the simulation; `sendTransaction` is called zero times and nothing is journaled as pending.
- `signer_socket_down_means_no_submission`: the socket exists but nothing listens; the funding signature fails and `sendTransaction` is called zero times.
- `crash_between_submit_and_finality_recovers_without_double_submit`: broadcast is ambiguous, the attempt is `Submitted`, the same nullifier is refused, recovery reports it unresolved until the chain finalizes it, then marks it `FinalizedSuccess`; the number of `sendTransaction` calls does not rise during the finalizing recovery pass (the earlier unresolved pass re-broadcasts identical bytes by design).
- `hardened::tests`: configuration validation, quorum agreement, one liar outvoted by three, broadcast rules, signer policy theft shapes, signer round trip, forged reply, down socket, key-path refusal, journal admission and tamper detection, five crash-recovery states with zero sends, split-provider finality refusal, per-IP flood rejection and spoofed `X-Forwarded-For`, TLS block validation.

Not tested live: a process kill between submit and finality against the simulator (a `RELAYER_V2_TEST_CRASH_AT` hook exists but was not run), and a flood against a running service. Both are covered only by the unit tests above.

## Payment matrix through the hardened services

The pinned `v2_wallet_e2e.py` is run unmodified against the V2-PIN-5 pool and verifier ELFs (hashes 48502802 and 72256713) with registry c0327271 and upload aea11f3e, on the LiteSVM RPC server (1,299,999 CU limit). `e2e/hw_wrap.py` stands in for `relayer_v2` and `cosigner_v2`, rewrites the script's development configuration into the hardened form (two loopback URLs, threshold 2; `signer_v2` processes; TLS block; high rate limits because every request comes from one address) and starts the real binaries. No development switch is set.

Result: status PASS, 99.7 s wall, peak RSS 102 MB (the e2e driver; the services are separate processes), no swap. 40 of 40 receipts audited, 176 of 176 relayer transactions audited (8 fund, 160 upload-and-close, 8 verify), no receipt secret or user key leaks. The four relayer journals hold 8 attempts, each `Simulated`, `Signed`, `Submitted`, `FinalizedSuccess`, and no pending records remain. The funding signers made 8 signatures, and the sponsor signer made 1, with none refused. Full report: `hardenwire/evidence/e2e-hardened-matrix.json`.

Measured compute units (single run each; proof bytes differ per run, so a few thousand CU of run-to-run variation is normal, as the pinned run shows):

| Operation | Hardened relayer | Pinned run (pin5 evidence) |
| --- | --- | --- |
| SOL transfer, fee 37 | 1,244,334 | 1,244,145 |
| SOL withdraw, fee 37 | 1,245,667 | 1,245,233 |
| SOL withdraw, equal, fee 0 (1st / 2nd) | 1,243,361 / 1,245,169 | 1,243,634 / 1,243,579 |
| SOL transfer, fee 0 | 1,242,554 | 1,240,517 |
| SPL transfer, fee 37 | 1,255,520 | 1,251,751 |
| SPL withdraw, fee 37 | 1,263,912 | 1,261,769 |
| SPL withdraw, fee 0 | 1,252,276 | 1,252,369 |
| SOL shield (1st / 2nd) | 740,028 / 744,594 | 744,541 / 738,550 |
| SPL shield | 748,661 | 748,614 |

The largest verify-and-settle figure is 1,263,912 CU, inside the 1,300,000 CU budget. Proof times were 3.0 to 5.2 s and end-to-end step times 4.9 to 7.1 s per spend. The service changes run off-chain and do not alter on-chain CU; the table shows no regression beyond run-to-run variation. The browser wallet bundle in the scratch tree was the one already built for the pin8 overlay, not the pin15 bundle; the service wiring does not touch it.

## Not covered

The keeper and setup binaries are not wired. The ephemeral staging key stays in process. Quorum agreement is not independence of providers. TLS is terminated outside the services, and its configuration is validated, not enforced, by them. Because the overlay replaces pinned files, release use needs a new pin and the usual pin checks.
