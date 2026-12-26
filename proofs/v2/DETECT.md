# Finding incoming payments and recognising spends

I recommend an optional encrypted notice for [R28](https://github.com/anthropics/crypto-notes/blob/main/notes/000012-pq-zcash/goals.md#r28). A payer can tell a wallet which commitment to look for without changing a byte of the payment. For [Z7](https://github.com/anthropics/crypto-notes/blob/main/notes/000012-pq-zcash/goals.md#z7) I recommend separating spending authority from nullifier derivation in a new payment relation. I fitted the extra hash into an unused block of the [V2-PIN-5](V2-PIN-5.md) trace in a Python model.

## What the wallet can learn now

A transfer publishes two 40-byte commitments, one for the recipient and one for change. The payer encrypts the recipient's opening under a fresh [X-Wing](../../crates/aspis-pq-notes/src/xwing.rs) shared secret. The 1,248-byte envelope contains a 16-byte header, a 1,120-byte encapsulation and 112 bytes of authenticated ciphertext. The plaintext records the owner, amount, asset and salt. To recognise a payment the [wallet](../../v2-browser-wallet/src/envelope_v2.rs#L384-L454) currently tries X-Wing decapsulation and ChaCha20-Poly1305 authentication on every recipient envelope. Only the 152-byte symmetric change envelope has a one-byte filter. The recipient header requires two zero bytes. A tag derived from the encapsulated secret would still require decapsulation.

A nullifier is the public serial number the pool records when a note is spent. In the current circuit the spender supplies a secret `nk`. The verifier checks both the owner digest derived from `nk` and the nullifier derived from `nk` and the note salt. Giving a viewer this secret would give the viewer spending authority. The [current full viewing key](KEYS.md#124-full-viewing-key) recognises a keyed tag in the change envelope. A spender can omit the tag and still produce a valid spend.

## An encrypted notice for each payment

For each invoice the recipient chooses a fresh random 32-byte mailbox handle and supplies a separate 1,216-byte X-Wing public key alongside the payment address. The handle can serve as the short lookup name for the invoice. I assume the payer authenticates the invoice, including the pool, deployment domain and address, through the channel where the parties agreed the payment. A directory indexed by the handle alone cannot authenticate a payee. The recipient can delegate detection by giving a service the handle and the notice decryption key alone. The wallet derives the 32-byte seed for this key from the incoming viewing root under a separate HKDF label `aspis:v2:notice:1:key`. Reusing the notice public key links invoices to anyone comparing keys.

Once the payer has computed the recipient commitment, the payer can encrypt a notice with fresh randomness and post the packet independently of settlement. The labels below are ASCII and the pool, domain and handle are each 32 bytes.

    C, ss = X-Wing.Encapsulate(notice public key)     (ciphertext first)
    L     = "aspis:v2:notice:1"
    A     = L || pool || domain || handle || C
    prk   = HKDF-SHA256.Extract(SHA256(A), ss)
    K || nonce = HKDF-SHA256.Expand(prk, L || ":aead", 44)
    packet = C || ChaCha20-Poly1305.Seal(K, nonce, recipient commitment, A)

The packet costs 1,120 + 40 + 16 = 1,176 bytes off chain. A detector decrypts the notice and learns which public commitment to follow. Anyone with the public key can send a valid packet. Authenticating the ciphertext protects the contents against alteration, while the wallet decides whether to credit the note from the finalised payment.

The [wallet](../../v2-browser-wallet/src/balance_v2.rs#L365-L530) collects the commitments in a local set and compares each transfer's recipient commitment against the set during its usual bulk history read. An existing local index can instead return every occurrence of a requested commitment. On a match the wallet checks settlement, pool and domain, the preceding carrier and delivery digest, then decrypts the note under the original pool, domain, leaf index and commitment context. It recomputes the commitment and resolves the owner before credit. It retains the eight root and count comparisons and the bulk marker read. A deposit already reveals its owner. The wallet can continue filtering change locally, or select change by matching its own spent inputs once it knows their nullifiers.

A wallet must retain every matching occurrence until validation, deduplicate by finalised event and output position, and revisit late notices against earlier history. An early notice remains pending across a fork. Neither delivery nor a timeout authorises a retry of the payment. Clones may process the same notice independently. If the mailbox drops a notice, the lane roots can still agree because the wallet read every commitment. The balance is then provisional. Run the original full scan on restore, on overflow, for legacy or unsolicited payments without notices and before claiming a complete balance. A wallet that accepts arbitrary payments at a static address cannot infer from an empty mailbox that nobody paid.

With reliable delivery from participating payers, the wallet decrypts only their notices and matching recipient envelopes. Bulk reads still grow with traffic. A mailbox operator can correlate the handle, timing and network endpoints. I would poll at fixed intervals with padded requests and avoid any remote lookup by commitment or nullifier. An untrusted operator can still suppress notifications or flood the inbox. A wallet can limit work per poll and fall back to recovery without sending receipts. I would offer this mode for invoices where the parties already communicate and retain ordinary scanning for public addresses.

### Alternatives

A [diversified Module-LWE KEM](https://github.com/anthropics/crypto-notes/blob/main/notes/000012-pq-zcash/notes/delivery/diversified-kem.md) would let one secret serve unlinkable addresses. Its 1,584-byte encapsulation would add 464 bytes to the current transfer, giving a 2,072-byte carrier with the other fields fixed. The recipient still tries every ciphertext. I would assess diversification separately under R20.

For repeat payers an in-band alternative is to reserve a 32-byte field in a versioned recipient envelope. After the first ordinary payment both wallets derive a channel key by HKDF from the first shared secret with a distinct label, the deployment context and the first commitment. For payment number i publish `HMAC-SHA256(channel, "aspis:v2:next" || u64le(i))`, include the tag in authenticated data and retain an independently encrypted X-Wing note for recovery. The receiver precomputes a window of tags for each channel. First contacts need discovery, so a new channel needs a notice or an identifiable class of first payments. A public class distinguishes initial payments from repeats. A restored sender should start a new channel because concurrent counters or rollback can repeat a tag with certainty. A receiver that misses the window must rescan. This variant adds 32 bytes to give a 1,640-byte carrier and requires new wallet and relayer parsers. I prefer the notice because the payer needs no persistent counter.

A mailbox can also return false positives to obscure the exact handle. For example, route each packet by only the first 12 bits of a fresh handle and give the receiver the entire bucket. With one outstanding handle and a million unrelated independent notices the receiver expects 1,000,000 / 4,096 ≈ 244 extra decapsulations, about 75 ms at the measured miss rate. The full handle remains in the authenticated data so the wallet can reject unrelated packets locally. A sender who knows the prefix can fill the bucket, and fetching several buckets can identify a returning wallet. The 12 bits control traffic and leakage, with no contribution to the cryptographic security level.

## A full viewing key for a new pool

Let P be the pinned 24-word Poseidon2 permutation over the field of order p = 2³¹ − 1. Write H(d,x) for the first ten words of the rate-14 sponge with domain d and length in initial words 14 and 15. For ten-word values a and b define

    Owner(a,b) = P(b || a || 0 || 0 || 0 || 0x41531007)[0:10].

I propose the following derivation for each account and deployment. Start with 32 uniform account bytes. Here sk authorises spending, ak is its hash, and each address or change note has a separate nullifier key nk. The function D converts a seed to ten field words by the wallet's [counter and rejection sampler](../../v2-browser-wallet/src/note_format_v2.rs#L256-L305). Each expansion returns 32 bytes.

    L       = "aspis:v2:split:1"
    prk     = HKDF-SHA256.Extract(L || pool || domain, account seed)
    E(k,s)  = HKDF-SHA256.Expand(k, L || s, 32)
    sk      = D(E(prk, ":auth"))
    ak      = H(0x41530009, sk)
    full    = E(prk, ":full")
    incoming = E(full, ":incoming")
    nk      = D(E(full, label))
    owner   = Owner(ak, nk)
    nf      = H(0x41530002, nk || note salt)

Use `:deposit` or `:issue` followed by a four-byte little-endian index, and `:change` followed by the canonical 40-byte change salt. Reserve deposit index zero for the published address. Separate labels avoid the [current overlap](KEYSPROOF.md#2-key-tree-resolver-and-viewing-keys-item-2) at index 65,536. Derive the note and change encryption seeds from `incoming` under distinct labels. An incoming viewer receives a bounded table of owner images and the recipient and notice keys. The wallet gives the full viewer the change decryption key and withholds the incoming root from recipients of the narrower export. A full viewer receives `ak` and `full` (72 bytes plus version and scope), can derive this table, and can issue addresses. Neither export includes `sk`, the account seed or `prk`.

On receipt the full viewer resolves an address by owner equality or derives the change key from the decrypted salt and verifies the owner. It computes the 40-byte nullifier before the spend, then matches against finalised markers and the nullifier in each successful payment. The viewer can recognise the spend even if the spender supplied no usable change envelope. Preserve unresolved openings and extend both address windows to a fixed point. To certify coverage after restore, bound both ranges explicitly, for example to 2²⁰ indices each, and search the whole issued space if no reliable high-water mark exists. A gap limit of 20 alone cannot give exhaustive recovery.

This guarantee concerns every recovered opening in scope. A viewer cannot reconstruct an arbitrary undisclosed output from its commitment alone. Knowledge of `nk` also reveals both D1 output salts for the spent input, so the full viewer can test candidate recipients given the amount. The incoming viewer must never receive this capability. The old pool retains its existing spend rule. New addresses need a distinct version and pool binding, with the old and new verification profiles kept separate.

### Circuit and cost

In the [common trace](../../crates/aspis-statement/src/pool_v1/f5w24_trace.rs#L272-L340) block 3 already evaluates a fixed permutation. I would initialise block 3 with the authentication domain and length 10, absorb `sk` at row 60 and copy row 59 words 0–9 into row 0 words 10–19. The [terminal verifier](../../crates/aspis-statement/src/pool_v1/f5w24_terminal.rs#L137-L255) must constrain the other initial words of block 0 to zero except for the new tweak in word 23. In block 3 it must constrain all other initial words and the unused absorption suffix to zero. Block 0 absorbs only `nk` at row 12. Its output at row 11 still feeds the input commitment at row 28. The existing equality from row 12 to row 412 binds the same `nk` to blocks 25 and 26. Both transfer and withdrawal need the new equality. The D1 squeezes at blocks 29 and 32 and the B3 occupancy rules retain their present meanings.

I checked the proposed extra link against the [pin generator](pin5/sentinel_v2_pin5.py#L71-L247). The producer and consumer each have slot 0 available. All endpoints avoid free cells, and all 280 mask positions remain copy-inactive.

| Quantity | PIN-5 | Proposed layout, calculated |
|---|---:|---:|
| Permutation blocks, rows, committed columns | 57, 1,024, 30 | 57, 1,024, 30 |
| Copy links, active rows, inactive rows | 138, 213, 811 | 139, 215, 809 |
| Tuple patterns, selector coordinates, pattern coordinates | 12, 29, 45 | 12, 29, 45 |
| Live extension-field samples | 2,643 | 1,023 + 2 × 808 = 2,639 |
| Proof bytes, staged bytes with afterstate | 65,372, 66,220 | 65,372, 66,220 |

The size calculation keeps the same [wire dimensions](../../crates/aspis-r1-cost-probe/src/f5w24_format.rs#L6-L54), degree limit, 21 queries and authentication slots. The two newly active rows change the inactive indicator at coefficient indices 0 and 752. The first available balancing row for D moves from 0 to 960. The prover and verifier need new weights even though the number of distinct masks in coefficient order stays at 12.

The notice adds zero on-chain instructions and zero prover work. For the split key the verifier would process one more link in its [shared loop](../../crates/aspis-statement/src/pool_v1/f5w24_copy.rs#L524-L610), four more five-word additions and two more endpoint contributions to the tag sums, plus changes to initialisation and row selectors. The measured PIN-5 peak was 1,274,148 CU for verification and settlement in one transaction after staging. The [estimated ceiling](V2-PIN-5.md#5-signed-litesvm-cu-matrix-linked-chain-negative-and-mutation-results-measured) of 1,280,171 leaves 19,828 CU under the strict 1,299,999 limit. An increase of 1% on that estimate would fit at about 1,292,973 CU. An increase of 2% would exceed the limit at about 1,305,774 CU. These are sensitivity calculations. The extra link alone gives no reliable compiled CU delta.

The [browser phrase-wallet run](pin16/e2e-phrase.json) took 2.447–2.833 seconds per proof over eight payments. I would budget the same order of time for the split relation because the prover still encodes 30 columns over the same domain. A change in the probability of retrying could matter more than the cost of filling block 3.

## Security calculations

I use classical work W = 2⁹⁶ and report both advantage ε and log₂(W/ε). A 128-bit work-to-advantage ratio at this budget corresponds to ε = 2⁻³². The post-quantum components are [ML-KEM-768](https://csrc.nist.gov/pubs/fips/203/final) in X-Wing and hash-based authorisation. I assign no quantum work estimate to the payment system.

### Notice confidentiality

Compare two assignments of public commitments to honest encrypted notices with the same visible handles, timing, traffic and lengths. Exclude disclosure of the notice keys and receipts that reveal matches. Replacing each shared secret by random, hiding recipient keys, replacing key derivation by random outputs and finally replacing the encrypted payload gives the following estimate under the [envelope game assumptions](UNLINK3.md#1-concrete-envelope-games-fixed-meters-and-proved-reductions) extended to notices. I allow n = 2²⁰ encapsulations, d = 2²⁰ decryption queries excluding challenge pairs, and t = W + 2⁴⁸ per reduction. The overhead is a budget assumption. The notice takes 78 padded 16-byte blocks of associated data, three of plaintext and one for the lengths, within the 88-block allowance.

    K = n(t+d)/2^180 + (t+n+d)/2^256
    R = nt/2^256 + binom(n,2)/2^192 + binom(t+n,2)/2^256
    A = nt/2^256 + 8 × 88 × d/2^106
    ε ≤ 2(2K + R + A) ≈ 2^-61.68,     log₂(W / bound) ≈ 157.68.

The outer factor counts both worlds. The two K terms cover secrecy and key privacy. This calculation assumes independent notice keys and fresh encryption coins. It excludes mailbox metadata and availability. Among n independent handles the probability of any collision is below 2⁻²¹⁷. For n hidden handles the union bound for W guesses is Wn/2²⁵⁶ = 2⁻¹⁴⁰. Published handles provide no protection against spam. The same collision calculation for distinct channel counters requires adding the PRF advantage for the counter tags.

### Spending authority and unique nullifiers

Consider a viewer who knows the openings and full viewing material. Given extraction and historical membership, changing the opened note requires a failure of commitment or tree binding. For the same owner, a different pair `(ak,nk)` gives a collision in Owner. With the original pair the extracted spender must supply a preimage of `ak`. Holding `nk` alone therefore gives no spend under these assumptions. Two spends of the same opening with the same pair give identical nullifiers, so the pool's existing marker rule rejects the second. False spend matches between distinct notes require the D1 salt or nullifier collision analysis as in [FGRED](FGRED.md).

Under the HKDF dual-PRF assumption, replacing the extracted root and its two children by independent strings costs at most twice the [key-tree PRF estimate](KEYSPROOF.md#2-key-tree-resolver-and-viewing-keys-item-2), so the nullifier key reveals nothing usable about the spending key beyond that term.

For the copy check I counted 118 enabled links on transfers and 112 on withdrawals. Following the [B3 argument](B3RANK.md#from-the-copy-lanes-to-the-spend-witness), a broken producer can match an enabled destination on at most 118 × 24 roots. There are 279 denominator factors including empty slots and at most 235 numerator roots. With maximum atom `a = ceil(2^256/p^5)/2^256`, two independent challenge pairs give `(3346a)^2 ≈ 2^-286.58` for a fixed candidate before the draws. This local estimate precedes any union over candidates, repeated queries and submissions.

## Measurements and reproduction

I measured the Python prototypes on an Apple M3 with Python 3.12.0, cryptography 46.0.3 and OpenSSL 4.0.3. The scan combines library ML-KEM-768 and X25519 with the wallet's SHA3-256 combiner, HKDF and ChaCha20-Poly1305. I timed three runs of each operation with expanded keys in memory. The table gives medians.

| Operation | Measured time |
|---|---:|
| Open 1,000 encrypted notices | 0.307083 s |
| Read and test 1,000,000 commitments against 1,000 targets | 0.161591 s |
| Open 1,000 matching recipient envelopes | 0.308025 s |
| Try 4,000 non-matching envelopes | 1.235099 s |
| Derive a nullifier with cached nk, 500 notes | 741 µs per note |
| Derive nk, owner and nullifier, 500 notes | 953 µs per note |

The first three medians sum to 0.777 s for a million transfers with 1,000 matches. Scaling the last decryption batch to a million misses gives an estimated 309 s. Both figures exclude network reads, transaction parsing, forest reconstruction, owner resolution, commitment recomputation and change processing. The scan reads 40 MB of commitments already in memory. The estimates concern this Python implementation. Rust and WebAssembly costs can differ substantially.

I checked a changed mailbox handle, altered ciphertext, wrong context, missing, duplicate and irrelevant notices, and a commitment mismatch. The split-key example computes the markers of a deposit and its change without a spend tag and checks different scopes and incorrect authorisation inputs. From this directory run the following with the path of a local OpenSSL library that supports ML-KEM-768 in `LIBCRYPTO`.

```sh
/usr/bin/time -l python3 -B detect/cap.py detect/scan.py "$LIBCRYPTO"
/usr/bin/time -l python3 -B detect/cap.py detect/view.py
```

On branch `v2-128-detect` the [scan](detect/scan.py) at `7a3522b4e21` exited 0 in 10.98 s at 213,090,304 bytes peak RSS. The [viewing model](detect/view.py) at `169ffccac8d` exited 0 in 2.85 s at 27,721,728 bytes peak RSS. Both reported zero swaps. The [local wrapper](detect/cap.py) limits CPU time and monitors peak RSS at 256 MiB. The SHA-256 digest of the two public commitment and nullifier pairs is `e83f218717f8584f289050dec868d9c69b719efd55f833d53ec99924f96e4d35`.

## Work before adoption

For notices, extend the envelope and key-tree games to the notice key, adaptive mailbox inputs, retries and observable polling. Test dropped, delayed, forged and replayed notices against a full recovery scan in both wallets. No STARK or pool theorem changes if the notice remains external.

For the split key, bind a new version throughout the address, witness, proof transcript and verifier registry. Prove the new owner binding, authorisation preimage and joint privacy games with viewer disclosure, adaptive derivation and the actual sampler. Redo the [payment relation](B3MODEL.md), copy and degree proofs, masking certificates, [balanced retry analysis](COUPLING12.md), extraction, D1 history, redirect resistance and [funds composition](FUNDS12.md). Reconnect the translated client, prover, verifier and pool to the revised relation, audit the axioms and rerun browser proving and signed LiteSVM settlement at the worst case. For each changed on-chain path map every release check to its source line and reject one signed violation per check with state unchanged, including independent changes to the two new key bindings.

