# Relayers and zero-setup payments

A relayer in Aspis is an untrusted fee-paying gateway that submits staged zero-knowledge proofs and settlement transactions on Solana so a user's funding address never signs a private spend. Both the browser wallet and the CLI wallet start in **Automatic** mode with no setup, checkboxes or relayer settings required, querying `/fees` on every endpoint in the user's editable relayer list and picking the cheapest responsive relayer automatically.

For immediate testing, the devnet list includes `https://aspis.djbmaths.uk/relay/devnet` and the post-quantum Edgenet list includes `https://aspis.djbmaths.uk/relay/edgenet`. The mainnet list ships empty (`[]`) with no hardcoded host, and users can add, reorder or replace HTTPS endpoints at any time under **Advanced: submission and relayers** in the browser wallet or with `cli_wallet_v2 relayers --set`.

## What a relayer does and why a relayer cannot steal or link funds

Every Solana transaction needs a public fee-paying account with SOL to cover base transaction fees, advance 175,728,300 lamports (about 0.18 SOL) of temporary refundable rent for the two staging accounts that hold the 65,372-byte Circle STARK proof and verification state, and fund 453,200 lamports of permanent rent for the 48-byte nullifier account. Paying those Solana fees directly from the wallet that funded a deposit would place that public wallet address on the spend transaction. A relayer submits the staging and settlement transactions and advances the Solana rent on the user's behalf, receives its fee directly from the pool vault inside the same atomic settlement transaction, and closes the staging accounts afterwards to reclaim its rent.

A relayer never takes custody of user funds and never learns a spending key, an input note or a remaining balance. The wallet binds the recipient commitment or withdrawal destination, the payment amount, the relayer fee, the relayer's fee-payout address and the expiry slot into the Fiat-Shamir hash transcript of the proof, so altering a single byte causes the on-chain verifier to reject the transaction. Because each published wallet proof stays within 2^-130.24 statistical distance of a simulated transcript, the relayer sees only the same unlinkable proof, nullifier and encrypted note that appear on chain, together with the network request (which can be routed over Tor or a VPN).

## Withdrawing to a brand-new address with zero SOL

Withdrawing to a brand-new 0 SOL address works immediately through any responsive relayer because the pool deducts the relayer's fee from the spent note and transfers the withdrawal amount straight to the empty destination in one atomic transaction.

If every configured relayer is offline during a private transfer inside the pool, Automatic mode falls back to self-submission from the connected Solana wallet and states before sending and on the receipt that the paying address is visible on chain. For a withdrawal, paying the Solana fee from a wallet that previously deposited into the pool would publicly link that depositing wallet to the withdrawal destination, so neither the browser wallet nor the CLI ever self-submits a withdrawal silently. When no relayer responds for a withdrawal, the wallet presents three explicit options.

1. **Wait and retry** once a relayer responds.
2. **Destination pays its own fee**, available whenever the destination address already holds at least 0.18 SOL from an unrelated source such as an exchange. Spend authority comes from the shielded key rather than the depositing Solana address, so the destination funds a fresh ephemeral session keypair (`--destination-pays` on the CLI) that stages the proof, settles the withdrawal, closes the staging accounts and sweeps the refunded rent back to the destination without the depositing wallet ever signing.
3. **Pay from a chosen wallet** after an explicit opt-in (`--allow-withdrawal-self-submit` on the CLI), accompanied by a plain linkage warning whenever that wallet has deposited into the pool.

## Public demo relayers and live measurements

Two public gateways run continuously in front of stock Kora at a 0.010 SOL (10,000,000 lamports) transfer and withdrawal fee, paired with a background sweeper that closes orphaned staging accounts and recycles collected fees from the separate payout account back to the fee-payer account. Following the 1 January 2027 in-place upgrades of the devnet and Edgenet pool and verifier programs, both live gateways and the public browser demo continued serving deposits, transfers and empty-address withdrawals without restarting or reconfiguring any service.

- **Solana devnet** (`https://aspis.djbmaths.uk/relay/devnet`) signs Solana v1 transactions with Ed25519, uploading 19 proof chunks in parallel before single-transaction settlement.
- **Post-quantum Edgenet** (`https://aspis.djbmaths.uk/relay/edgenet`) signs Solana v2 transactions exclusively with **ML-DSA-44** (zero Ed25519 signers), uploading 16 proof chunks in parallel across 8,192-byte v2 packets before single-transaction ML-DSA-44 settlement.

| Flow (1 January 2027 live runs) | Cluster and client | Compute (CU) | Wall time | Verified outcome and transaction |
| :--- | :--- | ---: | :--- | :--- |
| Browser deposit (`0.080 SOL`) | Edgenet browser | 242,285 | 5.078 s | 4,271 B ML-DSA-44 v2 wire, down from 751,833 CU before ([`7fcd05c7…`](https://explorer.solana.com/tx/7fcd05c7b40652c307f54baed44ada68578d2ade199049a6716c2768a633be39?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com)) |
| Automatic transfer (`3.889 s` proof) | Edgenet browser | 1,021,131 | 7.303 s | 16 ML-DSA-44 chunk uploads, 6,397 B v2 wire ([`fc6ed85a…`](https://explorer.solana.com/tx/fc6ed85ac13b718d4c7e024df0944b38210a1af0f0819ceeab3c2ac4ee73bd7c?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com)) |
| Automatic withdrawal to 0 SOL address (`3.229 s` proof) | Edgenet browser | 1,025,312 | 7.198 s | Empty ML-DSA-44 destination credited 20,000,000 lamports, 5,182 B v2 wire ([`444fc191…`](https://explorer.solana.com/tx/444fc1919ee8c2f6fc9722c178fad1f851c5ce210fd0d6e004d6a931956f7da0?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com)) |
| Browser deposit (`0.080 SOL`) | Devnet browser | 240,980 | 7.088 s | Down from 747,459 CU before ([`2Mzczemi…`](https://explorer.solana.com/tx/2MzczemiygXHvbDrbtWJweMwxMKfquuowzoCSd4P4nDrbBJ9wcHfkwaUKTFCsQT3Jkk1asYnVHpDTAn88heqQFkX?cluster=devnet)) |
| Automatic transfer (`3.983 s` proof) | Devnet browser | 1,023,042 | 14.431 s | Live Kora gateway, 19 chunk uploads ([`exofG5gq…`](https://explorer.solana.com/tx/exofG5gqdeGFZmPL5tgiEHTJyd43fmq6Xn7zGSPZJXeaR5gNecM3R4tUaSQbRiGRNATWpfk3Sm9dHa8XZMgR5tw?cluster=devnet)) |
| Automatic withdrawal to 0 SOL address (`3.349 s` proof) | Devnet browser | 1,025,161 | 16.854 s | Empty destination credited 20,000,000 lamports ([`2ESoG5nv…`](https://explorer.solana.com/tx/2ESoG5nvoB5eXBW1xcVQGc5SUAXDNnHTf2YMV1JLbTZaXZ8rB95bty2y7FcDGLANeuW5JJdxpAnRxiyTDdouZ9kf?cluster=devnet)) |
| Relayer SOL transfer and withdrawal | Devnet CLI | 1,022,362 / 1,024,920 | - | Fee-37 relayer settlement ([`4Uw3865M…`](https://explorer.solana.com/tx/4Uw3865MRqWt1mqpsxsunthaxCpxpjGqwoVy4pK4jnhTPDVSrz9xL3n2jmtARGhdr7vLMSq3sbjKpMBUL947ofyE?cluster=devnet), [`4sqHYGZq…`](https://explorer.solana.com/tx/4sqHYGZqNS7RsaMdkwMNNA5VHB6bLQ8LzdfU1kWKFjqgDbbSiNFS2y8zKT6zcAaMCRcC3NRTugCTEEoYVRcE8fyu?cluster=devnet)) |
| Self-submitted SOL transfer and withdrawal | Devnet CLI | 1,022,601 / 1,020,736 | - | Fee-0 direct settlement ([`4zpqCjdE…`](https://explorer.solana.com/tx/4zpqCjdEi7chtn9yTxd7VvNhFh2GwUuNa8AJrMUTzwufTeZL6612HYQLyTNeGJJ5ywgQpdeQ8iduaZYrxceLYqSr?cluster=devnet), [`3FiWmKaC…`](https://explorer.solana.com/tx/3FiWmKaCYZ11PCvR8ocyHAga8zzFaGQRpsFCDGrdjNHkkpjYT4gQb8k739g3pmg7tzSQLtdbRJx2GCR6bdMRH5TN?cluster=devnet)) |
| Relayer SPL transfer and withdrawal | Devnet CLI | 1,029,319 / 1,038,930 | - | Bump-241 SPL pool ([`2btykuVf…`](https://explorer.solana.com/tx/2btykuVfkt12eXPyRo49XrwYxAGEcauQzYxZx74fZApVgkPRHe8S6U2bAEBhoudH6EzAf3thzKUvjXsQvtfH51LN?cluster=devnet), [`5HcF3Dg5…`](https://explorer.solana.com/tx/5HcF3Dg5GRvXWq4vncU1LgiSZDNaHhtiHW7Ly8XaUMjLySkqL9sZLwL3UaP2u68Re1jteURh9HsRM3RsrhnKaiQi?cluster=devnet)) |

Additional 31 December 2026 wallet-mode receipts covering cheapest-endpoint selection across competing fee schedules, relayer-down self-submission fallback, `--destination-pays` session sweeps, `-32001` unpaid-transaction rejection and orphan-staging recovery with the same wallet and gateway binaries live in [committed evidence receipts](../proofs/v2/r17/evidence/).

## Run your own relayer in one command

Anyone with a Solana RPC endpoint and an account holding at least 2 SOL to float temporary staging rent can operate a relayer and earn fees without permission or on-chain registration. Start an unmodified [Solana Foundation Kora v3.1.0](https://github.com/solana-foundation/kora) server on loopback (127.0.0.1:8081) using [`kora.example.toml`](../proofs/v2/r17/kora.example.toml) and [`signers.example.toml`](../proofs/v2/r17/signers.example.toml), or [`kora_mldsa44_signer.rs`](../proofs/v2/r17/kora_mldsa44_signer.rs) on post-quantum Edgenet. Set your fee schedule and a separate `payout_account` distinct from the Kora signer in a copy of [`kora-gateway.example.json`](../proofs/v2/r17/kora-gateway.example.json), and launch the paid-mode gateway and orphan-staging sweeper together in one command.

```sh
ASPIS_RPC_URL=https://your-solana-rpc.example bash proofs/v2/r17/run_kora_gateway.sh /path/to/kora-gateway.json --with-sweeper
```

The gateway serves `/fees` and private `/account-facts` lookups, and verifies that every settlement transaction pays the configured fee to `payout_account` before forwarding to Kora. Unpaid requests fail with JSON-RPC error `-32001`, and the sweeper closes any abandoned staging accounts back to the signer. Operators who prefer a standalone Rust binary without Kora can copy [`relayer.example.json`](../proofs/v2/r17/relayer.example.json) and run [`run_relayer.sh`](../proofs/v2/r17/run_relayer.sh) (see [`RUN-A-RELAYER.md`](../proofs/v2/RUN-A-RELAYER.md)).
