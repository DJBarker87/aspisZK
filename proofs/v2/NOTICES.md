# Encrypted payment notices

A payer can encrypt the 40-byte recipient commitment in a 1,176-byte X-Wing packet. The recipient’s wallet downloads the same public mailbox page as every other wallet and looks for matching transfers in finalised history. Only the recipient envelope on chain supplies the opening from which the wallet computes ownership and value.

## Sending and receiving

In a browser wallet with a key tree, open **Encrypted payment notices** and choose **Create invoice**. Share the payment address and notice code together over an authenticated channel. The payer enters the address and the optional code in the private payment form. **Poll mailbox** reads the latest page. The optional timer polls once a minute while the page is open and skips busy periods. Use the ordinary refresh for the full balance.

The encrypted command-line wallet accepts the same invoices. With the usual store and unlock arguments, `cli_wallet_v2 invoice` returns `address` and `notice`. Supply the two values to `transfer` as `--to` and `--notice`. Run `poll` with the usual `--relayer` and `--rpc` arguments for a single read, or `scan` for ordinary discovery. Keep invoice arguments out of shared shell histories. The pre-tree wallet and existing viewing-key exports retain ordinary scanning.

For a single payment both wallets construct the packet from the transfer request before submission and post the ciphertext separately after settlement. A failed post leaves the payment settled. The CLI reports `notice_posted` and the browser displays delivery status in the notices panel. A missing notice gives no reason to repeat a payment. The browser split form uses the ordinary scan for discovery.

### Invoice and packet

Each invoice has a fresh random 32-byte handle. The wallet derives the X-Wing seed by expanding the incoming viewing PRK from [the key tree](KEYS.md) with the ASCII label `aspis:v2:notice:1:key` followed by the handle. Appending the handle gives a different HKDF input for every distinct invoice. The wallet retains the existing receiving address at index zero, so people who compare the addresses can link invoices.

The code consists of `an1`, a context digest, the handle and the 1,216-byte X-Wing public key, separated by dots. The binary fields use hexadecimal. For the digest the wallet hashes the ASCII label `aspis:v2:notice:1:invoice`, the pool master account, the deployment domain and the payment address text in order with SHA-256. The digest detects a mix-up. Anyone can generate a replacement code, so the payer must authenticate the entire invoice.

With fresh encapsulation coins the payer computes the [notice packet](DETECT.md#an-encrypted-notice-for-each-payment) as follows. Pool, domain and handle each occupy 32 bytes.

    L         = "aspis:v2:notice:1"
    C, ss     = X-Wing encapsulation under the invoice key
    A         = L || pool || domain || handle || C
    prk       = HKDF-SHA256.Extract(SHA256(A), ss)
    K || iv   = HKDF-SHA256.Expand(prk, L || ":aead", 44)
    packet    = C || ChaCha20-Poly1305.Seal(K, iv, commitment, A)

The encapsulation occupies 1,120 bytes and the authentication tag occupies 16. The relayer accepts the packet alone at `POST /notices/v1`. The proof, carrier and transaction contain no notice data.

## What the relayer learns

Every wallet requests `GET /notices/v1` without a body, cookie, cursor, handle, commitment, nullifier or acknowledgement. The relayer returns a 16-byte process identifier drawn at startup, an eight-byte little-endian count of accepted packets and the last 32 packets in arrival order. Zero padding brings every successful response to 37,656 bytes. Reads leave the feed intact. The relayer limits the feed to 120 writes and 600 reads per minute across clients. The browser proxy also applies its own limits.

The relayer sees the ciphertext, traffic volumes, network peers, request headers, timing and retries. A proxy sees the originating connection. The same operator can associate a post with a recent submission and therefore with a public commitment. Wallet activity on the same connection, the browser’s public history cursor, a distinctive polling schedule and selective delivery followed by a spend can also identify a returning user. The wallets send no match receipt. The privacy calculation below compares assignments with identical visible metadata and excludes inferences from later actions.

A wallet tries at most eight invoice keys against 32 packets per poll. A broadcast feed costs up to 256 decapsulations even when nobody paid the wallet. The trade-off for hiding which invoice the wallet follows is that every client downloads all recent packets. Bulk history reads still grow with chain activity.

## Confirming a payment

Both wallets save the handles and up to 128 distinct candidate commitments in their encrypted stores. A candidate can arrive before settlement. Each poll revisits earlier history, including every occurrence of a matching commitment. The browser reuses its public transaction cache and the CLI replays history in a separate in-memory copy. A notice filters only attempts to decrypt transfer recipient envelopes.

The wallet checks success, the pool and domain, the preceding carrier and delivery digest, then opens the recipient envelope in the original leaf context. It recomputes the commitment and resolves the owner. The existing scans retain the event and output positions, compare all eight lane roots and counts, and read spent markers in bulk. Replays do not create a second output. A sender who knows the public key can encrypt a convincing hint about somebody else’s payment, so successful notice decryption alone never authorises credit.

Filtered totals are provisional and do not replace spendable balances or advance the CLI scan cursor. The wallet falls back to an unfiltered scan on a missing or malformed page, a counter gap beyond the page, a counter rollback, a changed process identifier or local capacity overflow. The ninth invoice displaces the oldest handle. A relayer can suppress packets without revealing a gap. Ordinary scans remain necessary for older, unsolicited or unannounced transfers. Restoring the browser from a phrase or piping the phrase to [CLI recovery](HARDEN7.md#recovery-from-the-seed) reads chain history without relying on the mailbox. Recovery needs finalised history including delivery data and the wallet’s normal address coverage.

## Conditional privacy bound

In [Notice.lean](notices/Notice.lean) I proved that distinct handles give distinct HKDF inputs, separate from the recipient and change labels. I also proved equality of the public poll requests for arbitrary local states and adaptive server replies when the schedule and transport metadata agree. This equality concerns the HTTP requests in the model. Browser scheduling and network anonymity require separate treatment.

I first fixed the public invoice schedule, including the recipient for each packet, and varied the assignment of the 40-byte commitments. In [Packet.lean](notices/Packet.lean) I proved a comparison for an observer of the packets alone. For each assignment I passed the public headers and the challenge secrets through the actual derivation and encryption functions supplied to the model. Under the multi-user X-Wing IND-CCA comparison with no opening queries I replaced the challenge secrets by independent 32-byte values while keeping the public headers. Conditional on each header I used the HKDF comparison to replace the derived keys and nonces by independent 44-byte values, then the cipher comparison to replace the encrypted payloads by uniform 56-byte strings. Both assignments now have the same distribution. I required the composed tests to fit the work budget.

For n encapsulations, d opening attempts and work t including the reductions, write B(x) = x(x−1)/2. I used the [concrete comparisons](unlink/Assumptions.lean#L54-L83) for the shared secret, packet derivation and authenticated encryption.

    K = n(t+d)/2^180 + (t+n+d)/2^256
    R = nt/2^256 + B(n)/2^192 + B(t+n)/2^256
    A = nt/2^256 + 8 × 88 × d/2^106

For the fixed schedule I obtained 2(K + R + A) with d = 0. The factor two accounts for the two assignments. The associated data occupy 78 blocks, the plaintext three and the length field one, within the allowance of 88.

For assignments that can change recipients, secrecy of the shared secret alone says nothing about which public key the payer used. I separately assumed the [recipient-key privacy comparison](UNLINK3.md) with a second term K. For an adaptive observer I bounded the differences in acceptance probabilities between successive experiments on the entire visible trace, excluding disclosure of notice keys and decryption of challenge pairs. I counted every other opening attempt, including retries, against d. Both ideal experiments must agree on their public observations. The handle collision term assumes fresh independent handles. The [seven key-tree comparisons](keysproof/KeyTreePrf.lean) include n notice labels and the two existing children of the incoming viewing key.

    P(q) = t/2^256 + B(q)/2^192 + B(t+q)/2^256
    T    = 4 P(1) + P(2) + P(2^21+1) + P(n+2)
    ε   ≤ 2 [B(n)/2^256 + T + 2K + R + A]

At work 2⁹⁶, t = 2⁹⁶ + 2⁴⁸ and n = d = 2²⁰, I proved that this last expression is below 2⁻⁶⁰. Its numerical value is about 2<sup>−60.415</sup>. I also checked the size of the individual upper bounds in `termsAtBudget`. At this point K exceeds 2⁻⁶⁴, R exceeds 2⁻⁶⁵ and A exceeds 2⁻⁷⁷. Even for one packet and no opening queries, K contains t/2¹⁸⁰, which exceeds 2⁻⁸⁴. These inequalities concern the estimates alone. They imply no lower bound on an observer's actual advantage.

For [one encryption](NOTICE128.md) I proved that work divided by advantage exceeds `2^130` throughout the interval from 1 to `2^96` work under the packet assumptions. At the upper endpoint the adaptive estimate gives a ratio above `2^156`. An advantage below `2^-128` at the same endpoint would require a ratio above `2^224`.

## Signed measurements

I ran the [signed test](notices/signed.py) on the V2-PIN-6 native SOL pool in LiteSVM with signature verification and a fee of 37 units. The browser and CLI each submitted 68,271 bytes to the relayer including the 65,372-byte proof. Verification and settlement took place in a single transaction after staging.

| Transfer | Amount in units | Expiry slot | Measured CU |
|---|---:|---:|---:|
| Browser to CLI | 500 | 1,140 | 1,246,962 |
| CLI to browser | 200 | 1,250 | 1,247,046 |
| CLI to browser, notice POST refused | 100 | 1,348 | 1,243,421 |

After the first transfer the browser held 463 units in change. For each of the first two transfers I altered the page returned by the proxy and compared the recipient’s [reported totals](notices/signed.json).

| Mailbox response | CLI units | Browser units |
|---|---:|---:|
| Empty | 0 | 463 |
| Altered authentication tag | 0 | 463 |
| Valid encryption of an unrelated commitment | 0 | 463 |
| Delayed correct packet | 500 | 663 |
| Packet suppressed after delivery | 500 | 663 |
| Same packet twice | 500 | 663 |
| Counter gap, full scan | 500 | 663 |

For the unrelated commitment I encrypted the browser’s change for the CLI and the first recipient output for the browser. Both wallets authenticated the notice and rejected the suggested credit. Fresh CLI recovery after the first payment found 500 units. The third POST returned HTTP 503. The CLI reported delivery failure, retained 126 units and submitted no further payment. With the mailbox suppressed, a fresh browser restored 763 units from the phrase.

I also ran a [split payment](notices/split.py) with the same binaries. After accepting the first part the proxy returned HTTP 503 instead of the submission receipt. The CLI recorded an unknown outcome and stopped. I checked the finalised balance before resuming, the settled prefix at the next approval and the number of requests seen by the proxy. The second part used 1,249,960 CU. The [two expiry slots](notices/split.json) were 1,334 and 1,537.

## Reproduction

The [overlay](notices/overlay.py) applies to client R13 after pin20. It checks the wallet manifests, applies the CLI recovery and [confirmation changes](KEYS13.md#split-payments) and adds the notice code. I checked all [419 client translation inputs](xclient6/closure-sources6.sha256) before and after the changes. The new wallet and mailbox code lies outside that translation. I reused the [PIN-6 ELFs](notices/artifacts.sha256) without changing the on-chain paths.

Use the folded Rust sources at `4c819c2411d`, based on `43efee80665`. Set `WORK` to a new directory on the Linux host, with setup_v2, keeper_v2 and v2-litesvm-rpc in `build/bins`, the pool and verifier in `elf` and the registry, upload and SPL noop programs in `aux-elf`. The [build](notices/build.sh) uses cached Rust 1.94.1, stable 1.94.1 with the WebAssembly target, wasm-bindgen 0.2.130 and Node. Use Chromium headless shell 1228 and a Python environment with solders and websocket-client. Choose unused loopback ports through V2_RPC_PORT, V2_RELAYER_PORT and V2_DEMO_PORT. Retain the private simulation directories.

```sh
set -euo pipefail
umask 077
V=$PWD/docs/v2-128
N=$V/notices
mkdir "$WORK/build/tree"
git archive 4c819c2411d Cargo.toml Cargo.lock crates programs history/probes/poseidon-pair-probe/program xtask \
  demo-solflare-browser v2-browser-wallet v2-wallet-service docs/v2-128/cli-wallet \
  docs/v2-128/wallet/litesvm-rpc docs/v2-128/hardening | tar -x -C "$WORK/build/tree"
scope=(systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
cd "$WORK/build"
"${scope[@]}" python3 -B "$V/pin18/v2_pin6.py" tree --mode client \
  --wasm-integrity sha256-txfvMEmew0faQuxxs4T7m4ppXLzwyHhIb8C2rVtpUS8=
"${scope[@]}" python3 -B "$V/pin20/v2_wallet13.py" tree
"${scope[@]}" bash "$N/build.sh"
cd tree
export RAYON_NUM_THREADS=2
for case in signed split
do
  "${scope[@]}" /usr/bin/time -v python3 -B "$N/$case.py" "../simulation-$case" ../../elf ../../aux-elf \
    ../../aux-elf/spl_noop.so ../bins v2-browser-wallet/web v2-browser-wallet/demo_server_v2.py "../$case.json"
done
```

The [runtime records](notices/runs.tsv) give elapsed time and peak process RSS with warm build caches. I ran two browser library tests, one mailbox test, six CLI tests and the browser integrity test. The signed rows measure the driver. For the [two Lean checks](notices/runs6.tsv), follow the [focused instructions](KEYS13.md#reproduction) in an independent notices package. The [axiom lists](notices/axioms6.tsv) contain only propositional extensionality, choice and quotient soundness. All cryptographic comparisons enter as hypotheses.
