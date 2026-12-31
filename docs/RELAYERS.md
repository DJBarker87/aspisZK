# Relayers and zero-setup payments

Both the browser wallet and the CLI wallet start in **Automatic** mode with no setup, checkboxes or relayer settings required. When you send a private transfer or withdraw from the pool, your wallet queries `/fees` on every endpoint in your editable relayer list and picks the cheapest responsive relayer automatically.

For immediate testing, the devnet list includes `https://aspis.djbmaths.uk/relay/devnet` and the post-quantum Edgenet list includes `https://aspis.djbmaths.uk/relay/edgenet`. The mainnet list ships empty (`[]`) with no hardcoded host, and you can add, reorder or replace HTTPS endpoints at any time under **Advanced: submission and relayers** in the browser wallet or with `cli_wallet_v2 relayers --set`.

## What a relayer does and why a relayer cannot steal or link funds

Every Solana transaction needs a public fee-paying account with SOL to cover base transaction fees, advance `175,728,300` lamports (about `0.18 SOL`) of temporary refundable rent for the two staging accounts that hold the 65,372-byte Circle STARK proof and verification state, and fund `453,200` lamports of permanent rent for the 48-byte nullifier account. Paying those Solana fees directly from the wallet that funded your deposit would place that public wallet address on the spend transaction. A relayer submits the staging and settlement transactions and advances the Solana rent on your behalf, receives its fee directly from the pool vault inside the same atomic settlement transaction, and closes the staging accounts afterwards to reclaim its rent.

A relayer never takes custody of your funds and never learns your spending key, your input note or your remaining balance. Your wallet binds the recipient commitment or withdrawal destination, the payment amount, the relayer fee, the relayer's fee-payout address and the expiry slot into the Fiat-Shamir hash transcript of the proof, so altering a single byte causes the on-chain verifier to reject the transaction. Because each published wallet proof stays within `2^-130.24` statistical distance of a simulated transcript, the relayer sees only the same unlinkable proof, nullifier and encrypted note that appear on chain, together with the network request (which you can route over Tor or a VPN).

## Withdrawing to a brand-new address with zero SOL

Withdrawing to a brand-new `0 SOL` address works immediately through any responsive relayer because the pool deducts the relayer's fee from the spent note and transfers the withdrawal amount straight to the empty destination in one atomic transaction.

If every configured relayer is offline during a private transfer inside the pool, Automatic mode falls back to self-submission from your connected Solana wallet and states before sending and on the receipt that your paying address is visible on chain. For a withdrawal, paying the Solana fee from a wallet that previously deposited into the pool would publicly link that depositing wallet to the withdrawal destination, so neither the browser wallet nor the CLI ever self-submits a withdrawal silently. When no relayer responds for a withdrawal, the wallet presents three explicit options.

1. **Wait and retry** once a relayer responds.
2. **Destination pays its own fee**, available whenever the destination address already holds at least `0.18 SOL` from an unrelated source such as an exchange. Spend authority comes from the shielded key rather than the depositing Solana address, so the destination funds a fresh ephemeral session keypair (`--destination-pays` on the CLI) that stages the proof, settles the withdrawal, closes the staging accounts and sweeps the refunded rent back to the destination without the depositing wallet ever signing.
3. **Pay from a chosen wallet** after an explicit opt-in (`--allow-withdrawal-self-submit` on the CLI), accompanied by a plain linkage warning whenever that wallet has deposited into the pool.

## Public demo relayers and live measurements

Two public gateways run continuously in front of stock Kora at a `0.010 SOL` (`10,000,000` lamports) transfer and withdrawal fee, paired with a background sweeper that closes orphaned staging accounts and recycles collected fees from the separate payout account back to the fee-payer account.

- **Solana devnet** (`https://aspis.djbmaths.uk/relay/devnet`) signs Solana v1 transactions with Ed25519 (`EtyH7jPd…`, fee payout `EB8jeX2o…`), uploading 19 proof chunks in parallel before single-transaction settlement.
- **Post-quantum Edgenet** (`https://aspis.djbmaths.uk/relay/edgenet`) signs Solana v2 transactions exclusively with **ML-DSA-44** (`DfafNtyZ…`, fee payout `HzLb5SPR…`, zero Ed25519 signers), uploading 16 proof chunks in parallel across 8,192-byte v2 packets before single-transaction ML-DSA-44 settlement.

| Flow | Cluster and client | Settlement CU | Wall time | Verified outcome and transaction |
| :--- | :--- | :--- | :--- | :--- |
| Automatic transfer (ML-DSA-44 Kora) | Edgenet browser | 1,153,175 | 9.02 s | 16 parallel ML-DSA-44 chunk uploads, 6,397 B v2 wire ([`3fe219f9…`](https://explorer.solana.com/tx/3fe219f90c936a8c08e95adafc0e1ba92989bc9273da3283288aa8cf7d353ade?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com)) |
| Automatic withdrawal to `0 SOL` address | Edgenet browser | 1,157,590 | 10.02 s | Empty ML-DSA-44 destination `0 → 0.030 SOL`, 5,182 B v2 wire ([`356f8aea…`](https://explorer.solana.com/tx/356f8aeac362552a44b73da169ba3a5cce40a88ff6ee1d07e1f6dec218b04dab?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com)) |
| Relayer-down transfer self-submit | Edgenet browser | 1,153,487 | 10.02 s | 100% ML-DSA-44 v2 fund, stage, settle, close and sweep ([`a1dd1b72…`](https://explorer.solana.com/tx/a1dd1b7243d55d90adcee126cecb66717f7f1979affafc3ade34e861d6e8bea4?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com)) |
| Automatic transfer (`3.28 s` proof) | Devnet browser | 1,158,741 | 17.53 s | Public Kora gateway paid `0.010 SOL` atomically ([`4bg2b21V…`](https://explorer.solana.com/tx/4bg2b21V3LTaUERgbfJKxQDJHXKYTXKM2Yx89G1YkXWugfNZAiGNfQ98MXkeLdfmPKRvqj47mBgYGPwHBfkaRCnP?cluster=devnet)) |
| Automatic withdrawal to `0 SOL` address | Devnet browser | 1,156,934 | 23.04 s | Empty destination `BTeXRJdX…` credited `0 → 0.030 SOL` ([`u7pVq8c9…`](https://explorer.solana.com/tx/u7pVq8c9P1YtFmgjaEX5y5rzvqYRkhC9nekisX97WLGwizQy9Kpkp4Q5ub29t3fZTMwstUA1WhWKYsMkvqBt1Mg?cluster=devnet)) |
| Destination-paid withdrawal (`0.020 SOL`) | Devnet browser | 1,158,535 | 20.03 s | Net `+19,426,800` lamports, depositing wallet absent from signers ([`4i8k1RQ6…`](https://explorer.solana.com/tx/4i8k1RQ6ESiZ6mdS4L1rQvpBq1qDGDmSye6f38vPsYYVpBB1ehpBLvHcYBxpGpKSwzjaPL8znHxSxxQPQ4AVtD8p?cluster=devnet)) |
| Automatic transfer and `0 SOL` withdrawal | Devnet CLI | 1,155,753 / 1,160,743 | 32.31 s / 32.98 s | `0.010 SOL` paid to Kora ([`3AA4xAAL…`](https://explorer.solana.com/tx/3AA4xAALQ6Xw4aGD5zDsfFqC88jUukhZffchZiD9zXow3Nuh9RkX292ADis4N9z56eaF4e9AmJakftaWUCr4Uztg?cluster=devnet)); `0 → 0.030 SOL` ([`4QzEpfyr…`](https://explorer.solana.com/tx/4QzEpfyr74YweEUKWCY2uZUjc7gbvP5ET558AbLH1Wt49A8i7TCgRVPdrLSQ8aTBPynt3KyVPv2ds1VQf6njgrmS?cluster=devnet)) |
| Cheapest-relayer pick and `--destination-pays` | Devnet CLI | 1,159,380 / 1,158,339 | 29.80 s / 35.55 s | Picked `0.010` over `0.025 SOL` ([`5VbyyB34…`](https://explorer.solana.com/tx/5VbyyB34TABZxzrgAeCyaGq6fX3Czqq3wFgbvVvS82ZW8BXvohTJk4h9VBycXtM4L3C9hrqMCqdc4gz3BCSnpQUb?cluster=devnet)); net `+24,426,800` lamports ([`5xYjBmPn…`](https://explorer.solana.com/tx/5xYjBmPnUcRmWWuDZu5WCbDyzUS4sQxGhCD7HrqECTJBrKUygJEdX8vjBHR6fzwiG5tFLtaZxhZgwqAFWo392Rk4?cluster=devnet)) |

Full JSON receipts for these runs, along with negative `-32001` unpaid-transaction rejection and `175,723,300`-lamport orphan-staging recovery (`5uskfEEp…`), live in the [committed evidence receipts](../proofs/v2/r17/evidence/).

## Run your own relayer in one command

Anyone with a Solana RPC endpoint and an account holding at least `2 SOL` to float temporary staging rent can operate a relayer and earn fees without permission or on-chain registration. Start an unmodified [Solana Foundation Kora v3.1.0](https://github.com/solana-foundation/kora) server on loopback (`127.0.0.1:8081`) using [`kora.example.toml`](../proofs/v2/r17/kora.example.toml) and [`signers.example.toml`](../proofs/v2/r17/signers.example.toml) (or [`kora_mldsa44_signer.rs`](../proofs/v2/r17/kora_mldsa44_signer.rs) on post-quantum Edgenet), set your fee schedule and a separate `payout_account` distinct from the Kora signer in a copy of [`kora-gateway.example.json`](../proofs/v2/r17/kora-gateway.example.json), and launch the paid-mode gateway and orphan-staging sweeper together in one command.

```sh
ASPIS_RPC_URL=https://your-solana-rpc.example bash proofs/v2/r17/run_kora_gateway.sh /path/to/kora-gateway.json --with-sweeper
```

The gateway serves `/fees` and private `/account-facts` lookups, verifies that every settlement transaction pays your configured fee to your `payout_account` before forwarding to Kora, rejects unpaid requests with JSON-RPC error `-32001`, and closes any abandoned staging accounts back to your signer. Operators who prefer a standalone Rust binary without Kora can copy [`relayer.example.json`](../proofs/v2/r17/relayer.example.json) and run `bash proofs/v2/r17/run_relayer.sh /path/to/relayer.json` (see [`RUN-A-RELAYER.md`](../proofs/v2/RUN-A-RELAYER.md)).
