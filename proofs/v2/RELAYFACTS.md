# Aspis V2 Relayer Facts

This document records measured behaviour on live Solana devnet against the deployed V2-PIN-9 programs (`DEVNET9.md`, genesis `EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`), together with the on-chain checks and formally proved bounds that govern relayer authority. Every payment below verified a Circle STARK proof and settled shielded pool state in a single atomic Solana Transaction V1 below the 1,300,000 CU ceiling. Measured quantities come from confirmed devnet transactions recorded in `docs/v2-128/relayfacts/evidence/`. Proved quantities come from the Lean 4 replay recorded in `docs/v2-128/REPLAY9.md` (`3,255 / 3,255` modules, 86-name axiom baseline).

## Summary of measured devnet runs

All five private SOL transfers below targeted the live V2-PIN-9 SOL pool (`HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4`, master `9CFPBaMvnLsZwaThsAH44PMZ39RCJqGmTSF5jXvqpxJG`, native vault `FbjH5JQoAgigmAUyA1ZKzUhDQka8vbEX3cWxoHSH8qeP`) without any on-chain program change.

| Mode | Relayer running | Pool fee (SOL) | Settlement signature (devnet) | Settlement CU | Settlement fee payer | Net SOL spent by payer (lamports) |
| --- | --- | --- | --- | --- | --- | --- |
| CLI self-submission | None | 0.000 | [5mGpxVrA...](https://explorer.solana.com/tx/5mGpxVrABDi3ECE2K8M8KpQcgVKZFUEatih1fcSaq1TgEr9SQLCM7chNa4N5MAf914AC1vXGGybgAuugChGNoBnK?cluster=devnet) | 1,151,549 | `4yLmo2qvyJCxgMyiNmniixSmuuNNjeSwzPkPnWwtwV4v` (user key) | 563,200 |
| Browser self-submission | None (`/relay/fees` HTTP 404) | 0.000 | [3FoGYfjp...](https://explorer.solana.com/tx/3FoGYfjpieUG3Vg5z9HWCU1LNCamy7tvHtZ8CjhCKrtKySRpRjPDv9eJfsaPGtPL4CdnUXYFkLknLCTmwu1U32XV?cluster=devnet) | 1,154,969 | `HkfiFxZUCoaaaNFzqxX2ssfkthpyqrvrJ6bx7Qo3iSnL` (browser session key funded by user `98Hn6Bin...`) | 573,200 |
| Relayer instance 1 (`:29611`) | `relayer_v2` #1 | 0.037 | [67qy5vdy...](https://explorer.solana.com/tx/67qy5vdyJgfUYNQ3GHsoqYvSk5xcCuXmtbaK5ChJLs8KTFy4YNnP2n475KBjWc96BYD8aPrNSURMQDcZLkd8k1hL?cluster=devnet) | 1,158,055 | `897r5LRec5muKwHEMQUqBjHZGPcitn1Nu6rgqM1sfrPc` (ephemeral, funded by `5x91iLHv...`) | 573,200 (plus +37,000,000 fee to `42QehiE1...`) |
| Relayer instance 2 (`:29612`) | `relayer_v2` #2 | 0.019 | [5tSZBULQ...](https://explorer.solana.com/tx/5tSZBULQG9mdQrvXTFMHfxxphBRJJnPLxnVScXLe7sGWRV5LUauNT7jZiuWp4fXFcETY5gSnsjUQeB7vuLUBEk8X?cluster=devnet) | 1,157,904 | `5GuDH5JD6ruoiYrEWws8ppPyMyWPnvBGzQkWYNSnNkCS` (ephemeral, funded by `2ZKKL3HB...`) | 573,200 (plus +19,000,000 fee to `7MSLdotr...`) |
| Stock Kora v3.1.0 paymaster | None (generic Kora RPC) | 0.000 | [5SvAGK8j...](https://explorer.solana.com/tx/5SvAGK8jpRyCcGEtQXe2Ue6pTtyQcN9e5pxmbTcLqQcnL45zXtNQ97YhrVrwJVJ8EtmNDcL8iwA5X7iQNwdWUxfe?cluster=devnet) | 1,149,968 | `CCHZik1qEfZ2zYbUTi5F1zkkXi8DtbNyTwYLM56hePuv` (Kora signer) | 563,200 |

Every net lamport cost reconciles to the exact lamport on devnet. Each payment creates one permanent 48-byte nullifier-marker PDA (`453,200` lamports rent exemption on devnet) and closes both temporary staging accounts back to the fee payer. The 22-transaction flows (CLI self-submission and Kora: 1 open, 19 chunk uploads, 1 settlement, 1 close) paid `110,000` lamports in Solana base signature fees plus `453,200` lamports in marker rent, giving `563,200` lamports net. The 24-transaction browser flow (adding one v0 funding transaction and one sweep transaction) and each 23-transaction `relayer_v2` flow (whose funding transaction carries two signatures, costing `10,000` lamports) paid `120,000` lamports in base signature fees plus `453,200` lamports in marker rent, giving `573,200` lamports net.

---

## 1. Self-submission without a relayer

Neither the on-chain Pool program, nor the Circle STARK verifier, nor the chunk-upload program recognises or privileges a relayer. Any Solana keypair with enough SOL to cover transaction fees, temporary refundable rent for the two staging accounts, and permanent rent for the 48-byte nullifier marker can stage a zero-fee payment (`fee_amount = 0`, `fee_payout_token_account = [0; 32]`) and submit the atomic settlement transaction directly to a Solana RPC endpoint.

In pinned client R16 (`V2-PIN-9.md`), both wallets already submitted native SOL deposits directly from the user's key, whereas both wallets required a relayer URL for private transfers and withdrawals (`cli_wallet_v2` enforced `--relayer <URL>` in `cmd_spend`, and `v2-browser-wallet` posted `AS2REL01` requests to `${relay}/submit/async`). To test relayer-free submission end to end without modifying any on-chain program, we added a client-only reproducible overlay (`docs/v2-128/relayfacts/overlay_self_submit.py` and `docs/v2-128/relayfacts/self_submit_v1.rs`) on top of V2-PIN-9 client R16.

### CLI wallet self-submission

With the overlay applied, `cli_wallet_v2 transfer` and `cli_wallet_v2 withdraw` accept `--self-submit --payer <KEYFILE>` in place of `--relayer <URL>`. The CLI proves the payment locally with `fee = 0`, creates the two seed-derived staging accounts owned by the upload program and the verifier, uploads all 19 proof and witness chunks in Solana Transaction V1 messages signed directly by the user's payer key, submits the atomic `[ASC8, ASQ2]` settlement Transaction V1, and closes both staging accounts back to the user's key.

On live devnet, user key `4yLmo2qvyJCxgMyiNmniixSmuuNNjeSwzPkPnWwtwV4v` shielded `0.300 SOL` ([5cE8CBvQ...](https://explorer.solana.com/tx/5cE8CBvQ4zTFsMGuA8rYmnBt1fHoGEdunAdWdopRx6aYZfoZEN3AwwXdAWiF3EWk2MaYHGzrwqkpAEftYGxnguKU?cluster=devnet), `747,408` CU) and then transferred `0.050 SOL` privately to Wallet B with no relayer process running. Proving took `6.202` seconds and the full 22-transaction flow completed in `34.248` seconds. Recipient Wallet B scanned the chain and confirmed a shielded balance of `50` units (`0.050 SOL`).

On chain, the user's key `4yLmo2qvyJCxgMyiNmniixSmuuNNjeSwzPkPnWwtwV4v` appears as the sole signer and fee payer on the open transaction ([3ULihmJc...](https://explorer.solana.com/tx/3ULihmJcZYsdZmeMHm6UFbxaZCvfo2S3nwfY83rTF8ywSqWdxojENosvLSpQCrqH9P119TqZWcerZuBQS5stewtc?cluster=devnet), slot `538865870`, `300` CU), all 19 chunk uploads, the atomic settlement transaction ([5mGpxVrA...](https://explorer.solana.com/tx/5mGpxVrABDi3ECE2K8M8KpQcgVKZFUEatih1fcSaq1TgEr9SQLCM7chNa4N5MAf914AC1vXGGybgAuugChGNoBnK?cluster=devnet), slot `538865926`, `1,151,549` CU), and the close transaction ([5pGtSmTC...](https://explorer.solana.com/tx/5pGtSmTCtmTeG8iQ9XFDpwfUwWhpV4hCnHDbrGnhEMb4b4MDtQAAaUp5eGftDg5X8XcjpxmvTifnpDJiMXcrRueZ?cluster=devnet), slot `538865936`, `2,231` CU). The settlement transaction references 15 accounts and invokes only two top-level programs, `noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV` (`ASC8` encrypted-note carrier) and `HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4` (`ASQ2` Pool settlement, which invokes the verifier via CPI). No relayer address, no fee-payout account, and no Pool vault debit appear in the account list because the transfer is shielded and zero-fee.

| Account index | Public key | Role in CLI self-submission settlement (`5mGpxVrA...`) | Flags |
| --- | --- | --- | --- |
| 0 | `4yLmo2qvyJCxgMyiNmniixSmuuNNjeSwzPkPnWwtwV4v` | User fee payer and nullifier-marker funder | signer, writable |
| 1 | `75BAMEHy15Gx8xgUeFnhdtGGFdhPhsU2EUCCNGsv516S` | Target Pool lane PDA (receives new commitments) | writable |
| 2 | `FCwPhcpRi7cWia3JCJrgsB5zZFnQbeirCPaqCCEuZhuJ` | Target Pool root-page PDA | writable |
| 3 | `Fr1deJB7i1BnzAtpVVTJtM2FEm2CjpWgftcKpV46WbD4` | Permanent 48-byte nullifier-marker PDA | writable |
| 4 | `11111111111111111111111111111111` | System program (creates nullifier-marker PDA) | read-only |
| 5 | `Sysvar1nstructions1111111111111111111111111` | Instructions sysvar (binds `ASC8` carrier) | read-only |
| 6 | `noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV` | SPL Noop program (top-level `ASC8` instruction) | read-only |
| 7 | `5rpEP62W3BVwHyNeWNdSnKwAwmVG3yAAPZ865KRfeQg2` | Staged proof account (closed in `5pGtSmTC...`) | read-only |
| 8 | `6eEgWsFSmdcEtfpbkc1eBnjUdmJbbn3VCCfZQDsFKTQ8` | Staged verifier-scratch account (closed in `5pGtSmTC...`) | read-only |
| 9 | `8FGNfCmoYU3QjMiD9SrWh2SmXLJvFdSevFJ1ssCC7rM4` | Registry V1 state PDA | read-only |
| 10 | `8Q25197nWzJsR5CPNo1hFCW7NG23VohgfJZHwXE1q6FM` | Pool lane-0 / checkpoint reference PDA | read-only |
| 11 | `9CFPBaMvnLsZwaThsAH44PMZ39RCJqGmTSF5jXvqpxJG` | SOL Pool master PDA | read-only |
| 12 | `9FCiuUMGbhSBgMf9F2CstywJUmD7ijjbm97YFxguYgPC` | Spent-note lane root-page PDA | read-only |
| 13 | `Co3qeU1zWaLvAZoqgLuYRv8gnKtu5cFBhWFWWAtSuKS4` | Circle STARK verifier program | read-only |
| 14 | `HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4` | Aspis Pool program | read-only |

### Browser wallet self-submission

Standard browser wallet extensions (such as Solflare) implement Solana Transaction v0 signing rather than Solana Transaction V1, and asking a user to approve 22 separate popups per payment is unusable. The browser overlay therefore handles relayer-free mode (`?relayer=0` or `config.relayer == null` in `demo_server_v2.py`) by generating a fresh ephemeral Ed25519 session keypair inside the browser Web Worker. The user's connected wallet signs exactly one ordinary Transaction v0 transfer that funds the ephemeral session keypair with temporary staging rent, marker rent, a rent-exempt fee-payer floor, and transaction fees. The browser Web Worker then uses the ephemeral session keypair to sign and submit all 22 Transaction V1 operations directly to the RPC endpoint, closes both staging accounts, and sweeps every remaining lamport from the ephemeral session keypair back to the user's connected wallet.

On live devnet in headless Chromium, `demo_server_v2.py` ran with `relayer: null` and returned HTTP `404` on `/relay/fees`. Connected user wallet `98Hn6BinB9AA4Jvr1Qk2kPCZPKQXpZXkBMrWxDXETMKt` shielded `0.150 SOL` ([3bGc9q1d...](https://explorer.solana.com/tx/3bGc9q1dkbmKsyPTEXeEx6GHYTe3K8AtHUPRRwFGovPmZaczYV6hvLBSiapLcFTscpzvvh1rxPZyqHyk6AVHvhDh?cluster=devnet), `747,419` CU) and sent `0.050 SOL` privately to Account 2 with `relayer=0`. Eight-thread WASM proving (`sab-mt`) took `4.182` seconds, and the complete browser payment took `30.484` seconds with `1` provider signature and `0` page exceptions. Switching the wallet to Account 2 and scanning confirmed exact receipt of `50` units (`0.050 SOL`).

On chain, five milestones record the flow:

1. User funding transaction (Transaction v0, [5AmguNCx...](https://explorer.solana.com/tx/5AmguNCxGvabGfSSUVfe4JcLcUNhq1FjVUT4XD5dG7WFt8gSjMNerkN3jvu1AUDebUxEdZ9awkzxUDWRQDsFfpuR?cluster=devnet), slot `538869548`, `150` CU): user `98Hn6BinB9AA4Jvr1Qk2kPCZPKQXpZXkBMrWxDXETMKt` funds in-browser ephemeral session keypair `HkfiFxZUCoaaaNFzqxX2ssfkthpyqrvrJ6bx7Qo3iSnL`.
2. Staging open transaction (Transaction V1, [2FAXTq2r...](https://explorer.solana.com/tx/2FAXTq2rGzAc2WksxWtivbheFtcwwzaSz44gwoMRiHywRuK13fneXBHthRftDdkkYjAFjKrKEkh8Uu8webq8hKDQ?cluster=devnet), slot `538869556`, `300` CU): session keypair `HkfiFxZU...` creates staging accounts `5NXPo195MUVDHu9FEJwq4TBuVenopSs2f5maRgLFb1uL` and `7SKhcL4ZtoE2Lg6u9G9jzZ7183qZdzfPCA8HL7weLyv9`.
3. Upload stage: 19 Transaction V1 chunk uploads signed by `HkfiFxZU...`.
4. Atomic settlement transaction (Transaction V1, [3FoGYfjp...](https://explorer.solana.com/tx/3FoGYfjpieUG3Vg5z9HWCU1LNCamy7tvHtZ8CjhCKrtKySRpRjPDv9eJfsaPGtPL4CdnUXYFkLknLCTmwu1U32XV?cluster=devnet), slot `538869612`, `1,154,969` CU): `HkfiFxZU...` is the sole signer and fee payer over the same 15-account structure as the CLI run (`noopb9bk...` + `HCPGQStV...`, zero fee, no relayer accounts).
5. Close and sweep transactions (Transaction V1, [5waMQw3a...](https://explorer.solana.com/tx/5waMQw3aJEknEqLQsxdsfwY1fkshxS3t17rwnKJTebLRFew9guSdZemq8ViGyjEC27xiFCBkVCZBTspmrf1knnXj?cluster=devnet), `2,231` CU; and [62wNCoBr...](https://explorer.solana.com/tx/62wNCoBrCbW4PmPe2ehp15eYQu5GwPySMrLRnhJ8sDv3vP43xT6iKAyMsKyJzQLmeuFQdfQ9nPTFERPFy9RptEwP?cluster=devnet), `150` CU): `HkfiFxZU...` closes both staging accounts and sweeps all remaining lamports back to `98Hn6Bin...`, leaving a net user cost of `573,200` lamports.

Self-submission removes every relayer intermediary at the cost of exposing the user's SOL-paying key on chain. In the CLI, that key signs the settlement transaction directly; in the browser, that key appears one funding transfer away in `5AmguNCx...`. Routing a payment through a relayer breaks that fee-payer link because the relayer pays Solana fees from its own SOL balance.

---

## 2. Relayer choice and third-party operation

Any party can operate an Aspis V2 relayer without permission from the protocol authors and without any on-chain registration. A `relayer_v2` instance reads a local JSON configuration specifying its listening socket, Solana RPC endpoint, SOL `funding_key_path`, `payout_account`, `fee_table`, recovery directory, and the public program addresses (`pool`, `mint`, `registry_program`, `verifier`, `upload_program`). It advertises its `payout_account` and `fee_table` over `GET /fees`, accepts signed `AS2REL01` requests at `POST /submit/async`, funds a fresh ephemeral keypair per payment, stages and settles the payment, and sweeps unused staging rent back to its own funding key.

Wallets select a relayer purely through client configuration:

- **CLI wallet (`cli_wallet_v2`)**: accepts `--relayer <URL>` on every `transfer`, `withdraw`, and `resume-split` invocation, queries `GET <URL>/fees`, and checks the advertised fee against `--expect-fee` before proving. Pointing at another operator requires changing only the `--relayer` argument.
- **Browser wallet (`v2-browser-wallet`)**: reads `config.relayer` from `/demo/config.json`, which `demo_server_v2.py` populates from its `"relayer"` configuration field and proxies under `/relay/*`. Because the `relayer_v2` Rust HTTP server does not emit `Access-Control-Allow-Origin` headers, direct cross-origin browser calls to a third-party `relayer_v2` require either a same-origin proxy (as `demo_server_v2.py` provides) or CORS headers configured at the third-party relayer's TLS reverse proxy.

To verify relayer interchangeability on live devnet, we started two independent `relayer_v2` processes simultaneously on different ports with distinct funding keys, distinct payout accounts, and distinct fee tables, and sent two sequential `0.040 SOL` private transfers from Wallet A to Wallet B by changing only `--relayer` and `--expect-fee`.

| Metric | Relayer instance 1 (`127.0.0.1:29611`) | Relayer instance 2 (`127.0.0.1:29612`) |
| --- | --- | --- |
| Funding key | `5x91iLHvNAp8MvotyTpsPPvSas55eP9Pa2syVHexaCCi` | `2ZKKL3HBd2H13UPzx5WayvYtAxGBL2PxepRcua6y6eUo` |
| Payout account | `42QehiE1ySmxMuY8XSKjGrATgEjz5gKG1rKndC1ZNbNe` | `7MSLdotrCb6Vdsp9ujqjZV1XUaWANzz6JGNAxNVJNVRw` |
| Advertised and settled fee | `37` units (`0.037 SOL`) | `19` units (`0.019 SOL`) |
| Funding tx (Stage 1) | [3yf6cuwR...](https://explorer.solana.com/tx/3yf6cuwR2Y8fwcbvfSaS5L6D3jgZdsqJEkAP9ohWSPWAYwacPgV3k7dgTWHA5hr1bSafqJaTErcevfKD3Lk7sVht?cluster=devnet) (slot `538866086`) | [2b29CQcb...](https://explorer.solana.com/tx/2b29CQcb5Pi2Frru4hvgL8MnYoELts6T4MvFM66cNoWwaxSWkrrDpweKJnh5HgpK9tt3XpgAjGjQRFzzFFxnErVS?cluster=devnet) (slot `538866204`) |
| Ephemeral settlement fee payer | `897r5LRec5muKwHEMQUqBjHZGPcitn1Nu6rgqM1sfrPc` | `5GuDH5JD6ruoiYrEWws8ppPyMyWPnvBGzQkWYNSnNkCS` |
| Settlement tx (Stage 3) | [67qy5vdy...](https://explorer.solana.com/tx/67qy5vdyJgfUYNQ3GHsoqYvSk5xcCuXmtbaK5ChJLs8KTFy4YNnP2n475KBjWc96BYD8aPrNSURMQDcZLkd8k1hL?cluster=devnet) (slot `538866127`, `1,158,055` CU) | [5tSZBULQ...](https://explorer.solana.com/tx/5tSZBULQG9mdQrvXTFMHfxxphBRJJnPLxnVScXLe7sGWRV5LUauNT7jZiuWp4fXFcETY5gSnsjUQeB7vuLUBEk8X?cluster=devnet) (slot `538866257`, `1,157,904` CU) |
| Payout account delta | `+37,000,000` lamports | `+19,000,000` lamports |
| Funding key net delta | `-573,200` lamports | `-573,200` lamports |
| End-to-end wall time / prove time | `23.377` s / `6.063` s | `25.485` s / `6.021` s |

Both settlements included 17 accounts (adding the native Pool vault `FbjH5JQo...` and the respective payout account `42QehiE1...` or `7MSLdotr...` to the 15-account zero-fee set). After both transfers, Wallet B scanned the chain and confirmed a combined balance of `130` units (`50` from CLI self-submission plus `40` from Relayer 1 plus `40` from Relayer 2).

---

## 3. Custody, fee receipt, and redirect resistance

### Does the relayer ever hold user funds?

No. Shielded principal stays inside the on-chain Pool vault account (`FbjH5JQoAgigmAUyA1ZKzUhDQka8vbEX3cWxoHSH8qeP` for native SOL, or the SPL vault token account controlled by the vault authority PDA for SPL tokens). When a user withdraws funds, the Pool program's custody routine `settle_custody_w24` (`programs/aspis-pool/src/pair_forest_w24.rs:1360-1398`) debits the Pool vault and credits `w.destination_token_account` directly in the same atomic transaction that verifies the Circle STARK proof. The relayer has no signing authority over the Pool vault, no control over any user note secret, and no intermediate custody account for user principal. The only funds the relayer controls are its own SOL balance used to pay Solana network fees, temporary refundable staging rent, and nullifier-marker rent.

### Who receives the fee?

When a user sets `fee_amount > 0`, the Pool program transfers `fee_amount * unit` directly from the Pool vault to the `fee_payout_token_account` encoded inside the 316-byte public statement proved by the user's wallet. In relayed mode, the wallet copies the relayer's advertised `payout_account` from `GET /fees` into that field before proving, so the relayer's designated payout account receives the fee directly from the Pool upon successful settlement. The fee payout account need not match the relayer's SOL `funding_key` (as demonstrated by Relayers 1 and 2 above). When `fee_amount == 0`, the statement encoder and decoder (`crates/aspis-statement/src/pool_v1/f5w24_types.rs:348,365`) enforce `fee_payout_token_account == [0u8; 32]`, and the Pool performs no fee transfer.

### What the relayer cannot do

Every economic field of a payment is packed into the canonical 316-byte `PaymentPublic24` statement (`crates/aspis-statement/src/pool_v1/f5w24_types.rs:61-76, 345-463`): `recipient_commitment` (bytes `164..204` for a private transfer) or `amount` and `destination_token_account` (bytes `164..200` for a withdrawal), `change_commitment` (`204..244`), `fee_amount` (`244..248`), `fee_payout_token_account` (`248..280`), `delivery_digest` (`280..312`), and `expiry_slot` (`312..316`, added in `docs/v2-128/pin18/v2_pin6.py`). The Circle STARK verifier hashes all 316 bytes into the Fiat-Shamir transcript (`crates/aspis-r1-cost-probe/src/f5w24_verify.rs:333-350`) and binds them into the `ASR24V01` return-data digest `binding_24` (`programs/r1-cost-probe/src/r1_pool_adapter_w24.rs:415, 538-559`). Before transferring funds or inserting commitments, the Pool program checks `verify_return_data_w24` (`pair_forest_w24.rs:1403-1449`) and enforces each condition directly on the Solana accounts passed in the transaction:

- **Cannot redirect a withdrawal or private recipient, or alter any amount**: the Pool rejects any transaction whose destination account disagrees with the proved `destination_token_account` (`programs/aspis-pool/src/vault.rs:566` for SPL, `vault.rs:1028` for native SOL, and `pair_forest_w24.rs:1235-1329`), verifies exact post-CPI SPL token balance deltas (`pair_forest_w24.rs:1351-1356`), and inserts only the proved `recipient_commitment` and `change_commitment`.
- **Cannot raise the fee or change the fee recipient**: `fee_amount` and `fee_payout_token_account` are bound in the STARK transcript and checked against the payout account passed to `settle_custody_w24` (`pair_forest_w24.rs:1360-1398`). A relayer cannot alter either field without forging a Circle STARK proof.
- **Cannot tamper with the encrypted note delivery payload**: the Pool reads the adjacent `ASC8` Noop instruction from the Instructions sysvar via `validate_delivery_carrier_w24` (`pair_forest_w24.rs:1596-1618`) and rejects settlement unless the carrier's digest matches the proved `delivery_digest`.
- **Cannot settle an expired payment**: before custody or verifier CPI, the Pool reads the `Clock` sysvar and rejects any payment whose current slot exceeds `expiry_slot` with `PaymentExpired` (`0x4153_203B`, `docs/v2-128/pin18/v2_pin6.py:12-14, 154`).
- **Cannot replay or double-spend a payment**: `prepare_marker_account_24` and `classify_marker_24` (`pair_forest_w24.rs:1075-1201`) derive a permanent `ASNF24V1` marker PDA from the proved nullifier and reject any repeat spend.

In Lean 4, the V2-PIN-9 formal proof (`REPLAY9.md`, `3,255 / 3,255` modules under the 86-name axiom baseline) proves these properties against both the extracted Rust code and the cryptographic model:

- **Code-level Pool and custody theorems** (`docs/v2-128/nkrefine/Single8Code.lean`): `V2.NKRefine.Closeout8.pool8_code`, `native_pool8_code`, `spl_pool8_code`, and `single8_code` prove that the Aeneas-extracted Pool implementation enforces physical custody (`physicalCustody`), staged proof binding (`staged`), nullifier markers (`markers`), slot expiry (`expiry`), and redirect resistance against both external attackers (`redirectExternal`) and attackers holding full viewing keys (`redirectFullViewer`).
- **Split-key redirect bounds** (`docs/v2-128/nkmodel/RedirectNK.lean`): `external_redirect_dichotomy`, `committed_redirect_dichotomy`, `external_redirect_bound_nk`, `external_redirect_single_nk`, `full_viewer_redirect_bound_nk`, and `full_viewer_redirect_single_nk` bound the probability that a relayer or full viewer redirects an accepted payment without the spend key.
- **Adaptive variable-payment redirect bounds** (`docs/v2-128/funds12/VariableRedirect.lean`): `V2.Funds12.variable_redirectOn_le` and `V2.Funds12.variable_redirectOn_level_le` bound redirect probability across adaptive payment schedules.

### What the relayer can do

Outside those cryptographic and on-chain checks, a relayer retains only operational submission powers:

- **Refuse or delay submission**: a relayer may ignore a request or hold it until `expiry_slot` passes. Because the payment never settles without the Pool accepting it, the user's note remains unspent and the user can re-prove for a different relayer or self-submit.
- **Observe network and public-statement metadata**: the relayer sees the submitter's network address (unless routed over Tor or a VPN), the submission timestamp, and the cleartext fields of `PaymentPublic24` (fee, `expiry_slot`, and for withdrawals the destination address and withdrawn amount). For private transfers, the relayer does not learn the recipient's identity or the transferred amount because the recipient and amount appear only as commitments and X-Wing-encrypted `ASC8` ciphertext.
- **Choose Solana submission mechanics**: the relayer chooses its ephemeral fee-payer keypair, RPC endpoint, priority fee, and retry schedule. If a relayer crashes or abandons an upload before closing its staging accounts, only the relayer's own temporary SOL rent is stranded; user funds are unaffected.

---

## 4. Generic fee payers: Kora and Octane

### Kora (Solana Foundation paymaster)

We inspected upstream Kora (`solana-foundation/kora`, v3.1.0, commit `ac3b17f807d4165be11c2f3fb1d142e9b3d14f2b`, 23 December 2026) and tested an unmodified release build against live Solana devnet.

Stock Kora v3.1.0 already supports every wire-format and validation primitive required by Aspis V2:

- **Solana Transaction V1**: `ValidationConfig.allowed_transaction_versions` accepts `["legacy", 0, 1]` (`crates/lib/src/config.rs:278-281`), decoding 4,096-byte `wincode` Transaction V1 messages with explicit compute-unit limits and loaded-account data limits.
- **Program allowlist and staging-account creation**: `allowed_programs` accepts all six programs touched by an Aspis V2 settlement (`System`, `Pool`, `Verifier`, `Registry`, `Upload`, and `SPL Noop`), and Kora's transaction validator explicitly handles `SystemInstruction::CreateAccountWithSeed` when `fee_payer_policy.system.allow_create_account = true` and `max_allowed_lamports` covers the temporary staging rent (`crates/lib/src/validator/transaction_validator.rs:330`). Kora also ships a `starkraft` plugin (`crates/lib/src/plugin/plugin_starkraft.rs`) for multi-transaction staged STARK proofs.

To test Kora on live devnet, we added a `--kora <URL>` flag to `cli_wallet_v2` (client-only) that fetches Kora's fee payer via `getPayerSigner` and submits all 22 unsigned Transaction V1 messages via `signAndSendTransaction` to a locally started stock `kora-cli 3.1.0` server configured with `price.type = "free"` and `max_allowed_lamports = 600000000`. On live devnet, stock Kora v3.1.0 opened both staging accounts ([3bV25Ay2...](https://explorer.solana.com/tx/3bV25Ay2F1cwaJrb3psuppZrxebPf7kwe5jnkL3gPzooLfFyhwXeQTTymdiaXZEHLbgrUhMuu12vN6qnYHjr41fW?cluster=devnet), slot `538866368`, `300` CU), uploaded all 19 chunks, settled the `0.030 SOL` private transfer atomically ([5SvAGK8j...](https://explorer.solana.com/tx/5SvAGK8jpRyCcGEtQXe2Ue6pTtyQcN9e5pxmbTcLqQcnL45zXtNQ97YhrVrwJVJ8EtmNDcL8iwA5X7iQNwdWUxfe?cluster=devnet), slot `538866632`, `1,149,968` CU), and closed both staging accounts back to its signer ([435SP8YZ...](https://explorer.solana.com/tx/435SP8YZrBTHMdM21a3GpdDAkkDyjKThavGx2PiTR9jSYQ7uV1dbf4g2eWS2n8BmJchZDzPfi9JvGabCCoBLg1eQ?cluster=devnet), slot `538866646`, `2,231` CU). Kora's signer `CCHZik1qEfZ2zYbUTi5F1zkkXi8DtbNyTwYLM56hePuv` paid fees on every transaction, spent `563,200` lamports net, and recipient Wallet B scanned the delivered `0.030 SOL` (reaching `160` units total).

Running Aspis V2 through stock Kora differs from running `relayer_v2` in three operational respects:

1. **Orphan staging recovery**: stock Kora is stateless across requests and does not track Aspis staging accounts. If a client disconnects after opening the two staging accounts (`~0.48 SOL` temporary rent), Kora does not sweep that rent back automatically unless paired with an Aspis-specific Kora plugin or recovery worker.
2. **Fee-reimbursement validation**: Kora's paid `margin` and `fixed` pricing modes validate reimbursement through `validate_token_payment`, which checks SPL and Token-2022 transfers (including CPI token transfers from allowlisted programs, compatible in principle with Aspis SPL pool fee payouts) but does not recognise native SOL lamport payouts from the Aspis SOL pool vault. Paid native-SOL operation therefore requires either `price.type = "free"` with external accounting or a custom payment check.
3. **Client orchestration**: Kora expects the client to build and submit 22 Transaction V1 RPC calls sequentially (`85.28` s end-to-end on devnet), whereas `relayer_v2` accepts a single `AS2REL01` HTTP POST and pipelines chunk uploads server-side (`23.38` to `25.49` s).

### Octane

Octane cannot submit Aspis V2 payments. Both historical public repositories (`solana-labs/octane` and `anza-xyz/octane`) are unavailable (`Repository not found`), and Octane's published architecture (`@solana/octane-core`) supported only Legacy Solana transactions bounded at `1,232` bytes per packet. Octane's legacy-only transaction format blocks Aspis V2's `3,600`-byte upload chunks and Transaction V1 atomic settlement, so Octane cannot submit Aspis V2 payments without a rewrite.

---

## Where this comes from

- **Pinned deployment**: V2-PIN-9 devnet programs (`docs/v2-128/V2-PIN-9.md`, `docs/v2-128/DEVNET9.md`, `docs/v2-128/devnet9/evidence/ids.json`): Pool `HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4`, Verifier `Co3qeU1zWaLvAZoqgLuYRv8gnKtu5cFBhWFWWAtSuKS4`, Registry V1 `7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip`, Upload `6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk`.
- **Client overlay and test runners** (on branch `v2-128-relayfacts`, parent commit `12593080d93`):
  - `docs/v2-128/relayfacts/self_submit_v1.rs`
  - `docs/v2-128/relayfacts/overlay_self_submit.py`
  - `docs/v2-128/relayfacts/run_cli_and_relayer_tests.py`
  - `docs/v2-128/relayfacts/run_browser_self_submit.py`
- **Recorded devnet evidence JSON**:
  - `docs/v2-128/relayfacts/evidence/cli_relayer_kora_evidence.json`
  - `docs/v2-128/relayfacts/evidence/browser_self_submit_evidence.json`
- **Measured build and run resources on `BUILD_HOST`** (every Rust build and test runner executed inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, `-j2`, release profile):

| Target | Exit | Wall time | Peak RSS | Swap | Output digest |
| --- | --- | --- | --- | --- | --- |
| `cli_wallet_v2` (release, self-submit + Kora) | 0 | 101.07 s | 561,704 KiB | 0 | SHA-256 `6d5645eb1ecbab19bd6ec81b90ee4c6a827d87f25570b4cacfda4eed6bc4dd1c` |
| `v2_browser_wallet` (`wasm32`, release + vendor patch) | 0 | 80.26 s | 654,812 KiB | 0 | input to `wasm-bindgen` |
| `wasm-bindgen 0.2.130` (`--target web`) | 0 | 0.10 s | 127,436 KiB | 0 | `2,429,917` B, SHA-256 `f40354d59fb4e0183976a739680c32e874976e2eafda073a67a586d7bbf21095`, SRI `sha384-MCfxrsBkTTU5jxvv54Zf4HuS4kCIYx9JVbfaB1e9L62EIXR4HfbjetGvhgZGRADC` |
| `kora-cli 3.1.0` (upstream `ac3b17f8`, release) | 0 | 457.22 s | 1,484,960 KiB | 0 | SHA-256 `a2479cbcb8c0cb723607c0c7b834009d367b310f5b5cc12db4f3ecc193f0ecb6` |
| Devnet CLI self-submit + 2 relayers + Kora suite | 0 | 268.80 s | 43,992 KiB | 0 | `docs/v2-128/relayfacts/evidence/cli_relayer_kora_evidence.json` |
| Devnet browser self-submit suite (headless Chromium) | 0 | 150.88 s | 99,060 KiB | 0 | `docs/v2-128/relayfacts/evidence/browser_self_submit_evidence.json` |
