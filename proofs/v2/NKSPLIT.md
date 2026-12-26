# Spend detection with a separate nullifier key

I recommend the split key for a new pool if a full viewer must recognise every spend of a recovered note. In [PIN-6](V2-PIN-6.md) a viewer who knows the secret needed to predict a nullifier can also spend the note. A spender can omit the [wallet’s change tag](DETECT.md#what-the-wallet-can-learn-now). In the prototype the viewer can compute the nullifier before the payment, while the spender must also supply a preimage of a separate authentication digest.

I measured a peak of 1,281,143 CU for signed verification and settlement in a single transaction after staging. The proof occupies 65,372 bytes. The median browser proving time over eight payments was 7.916 seconds. I would keep the current pool on PIN-6 because existing owners committed to the original spending rule.

## What the viewer receives

Let P denote the width-24 Poseidon2 permutation over the field of order 2³¹ − 1. H(d,x) denotes the first ten words of the existing rate-14 sponge, with domain d and input length in initial words 14 and 15. D expands 32 bytes to ten canonical field words by the [wallet rejection sampler](../../v2-browser-wallet/src/note_format_v2.rs#L256-L305). For each account start with 32 independent uniform bytes. The pool address and deployment domain each occupy 32 bytes.

    L        = "aspis:v2:split:1"
    prk      = HKDF-SHA256.Extract(L || pool || domain, account)
    E(k,s)   = HKDF-SHA256.Expand(k, L || s, 32)
    sk       = D(E(prk, ":auth"))
    ak       = H(0x41530009, sk)
    full     = E(prk, ":full")
    incoming = E(full, ":incoming")
    nk       = D(E(full, label))
    owner    = P(nk || ak || 0 || 0 || 0 || 0x41531007)[0:10]
    nf       = H(0x41530002, nk || salt)

The full viewing key consists of the 40-byte encoding of ak and the 32 bytes of full, plus version, pool and domain. The spending wallet keeps the account seed, prk and sk private. An address publishes the owner and recipient encryption key. The label for a deposit or an issued address is respectively `:deposit` or `:issue` followed by the little-endian four-byte index. The label for change is `:change` followed by the 40-byte change salt. Each digest occupies ten little-endian four-byte words. Separate labels remove the [index overlap](KEYSPROOF.md#2-key-tree-resolver-and-viewing-keys-item-2) at 65,536.

Derive the X-Wing seed as E(incoming, ":xwing") and the symmetric change key as E(full, ":change-aead"). Give an incoming viewer only the recipient decryption seed and a bounded table of owner images. The full viewer can also issue addresses, decrypt change and compute the two D1 output salts from the nullifier sponge state. The viewer can therefore test guesses about an outgoing recipient and amount. Anyone given full retains this visibility for future payments in scope.

For each finalised opening, verify the pool, domain, delivery and commitment, then match the owner against the address tables or recompute the change owner from its salt. Compute nf locally and match the finalised marker and successful payment. No change envelope is needed to detect consumption. The guarantee begins with a recovered opening. A commitment alone need not reveal an undisclosed output. For recovery I would bound each address family to 2²⁰ indices, revisit unresolved openings as the tables grow and exhaust both ranges in the absence of a reliable issuance record. A gap of twenty alone cannot certify coverage.

## Circuit and signed rejection tests

The spender supplies sk and nk as separate ten-word witnesses. I replaced the fixed permutation in block 3 by the authentication hash. Block 0 absorbs nk and starts with ak in words 10–19. Its output still enters the input note commitment. Blocks 25 and 26 absorb nk and the note salt. The output salts, occupancy bit, path, value and append constraints retain their PIN-6 definitions. The transcript domain ends in `q21-nk1`.

The [overlay](nksplit/overlay.py) adds an unconditional copy from row 59 to row 0. The 138 existing links retain their slots and tags. The new schedule has 215 active rows, 809 inactive rows and the original 30 columns over 1,024 rows. In coefficient order, indices 0 and 752 become active. The first available balancing row for D moves to 960. I regenerated both the copy selectors and the inactive opening weights.

I kept the program entry points, adapter and settlement code unchanged. The [Pool](../../programs/aspis-pool/src/pair_forest_w24.rs#L1679) still checks expiry at PIN-6 lines 1705–1707. The [adapter](../../programs/r1-cost-probe/src/r1_pool_adapter_w24.rs#L527) calls the same verifier entry. Line numbers refer to the PIN-6 sources before applying the overlay. In each [native test](nksplit/matrix.py) I varied one equality by one field unit, recomputed the dependent values and generated a proof against the corresponding altered host relation. The signed transactions all called the same split SBF verifier.

| Test numbers | Equality tested on transfer and withdrawal | PIN-6 source |
|---|---|---|
| 1 | Row 59 words 0–9 equal row 0 words 10–19 | New link after the [copy table](../../crates/aspis-statement/src/pool_v1/f5w24_copy.rs#L53-L191), evaluated at lines 524–655 |
| 2, 3 | Row 12 equals row 412 on the key, row 11 equals row 28 on the owner | [Copy links 5 and 4](../../crates/aspis-statement/src/pool_v1/f5w24_copy.rs#L57-L58) |
| 4–7 | Block 3 has the authentication domain, length 10, zero initial padding and zero absorption suffix | [Initial schedule](../../crates/aspis-statement/src/pool_v1/f5w24_terminal.rs#L144-L216) and [absorption](../../crates/aspis-statement/src/pool_v1/f5w24_terminal.rs#L218-L258) |
| 8–11 | Block 0 has the owner tweak, zero initial words 0–9 and 20–22, and zero absorption suffix | [Packed lanes](../../crates/aspis-statement/src/pool_v1/f5w24_terminal.rs#L175-L258) |

For each zero range I changed its first word. All 22 fee-37 SPL transactions reached the verifier and failed with invalid instruction data. I compared the master, checkpoint, lane, root page, marker, vault, fee and destination accounts and staged proof before and after each rejection. All matched, with the transaction fee payer excluded from the comparison.

## Measurements

I ran the signed LiteSVM lifecycle from initialisation with clock slot 150 and expiry 300. Each payment had a signed limit of 1,299,999 CU. The 848-byte afterstate brings staged data to 66,220 bytes. The two CU columns below include Pool operations and settlement. I matched the SHA-256 digest of each browser proof to the digest recorded during signed settlement. Both matrices also passed replay rejection, expiry at the boundary and rejection after expiry or alteration of the proved expiry.

| Payment | Fee | Native proof CU | Browser proof CU | Browser seconds |
|---|---:|---:|---:|---:|
| SOL transfer | 0 | 1,242,886 | 1,245,720 | 7.829 |
| SOL transfer | 37 | 1,250,770 | 1,244,671 | 8.630 |
| SOL withdrawal | 0 | 1,245,368 | 1,251,107 | 8.606 |
| SOL withdrawal | 37 | 1,243,031 | 1,250,235 | 8.175 |
| SPL transfer | 0 | 1,247,116 | 1,242,177 | 8.003 |
| SPL transfer | 37 | 1,259,637 | 1,261,074 | 7.289 |
| SPL withdrawal | 0 | 1,256,665 | 1,255,544 | 7.141 |
| SPL withdrawal | 37 | 1,268,183 | 1,267,874 | 7.148 |

I timed one call per prepared trace in headless Chrome 149.0.7827.55 with the R13 WebAssembly prover, SIMD128, a single thread, fresh randomness and an in-memory nonce set. All eight succeeded on the first attempt. The interval includes decoding the supplied statement and trace and returning the proof. Scanning, preparing the witness, durable nonce storage and settlement lie outside the interval. The [benchmark entry](nksplit/browser.py) disables ordinary single-secret preparation. The [viewer check](nksplit/check.py) reproduced all eight input nullifiers from synthetic viewing material, deposit labels and positions. The fixtures use a fixed test scope and repeat the address vectors across assets.

For the CU stress test I sampled 1,500,000 candidate query sets per layout with the existing measurement harness. All eight Pool cases fit. The peak occurred at a page rollover with a prefunded marker, 347, 347 and 307 siblings, 1,061 parents and 558 odd siblings. The measured margin was 18,856 CU below the signed limit. The PIN-6 search peaked at 1,280,107 CU on a different proof. Neither peak bounds every query set. The search selects costly test fixtures only. Payment generation and the security calculation require no grinding.

## Security argument and assumptions

For a fixed candidate with a broken copy, at most 118 links are enabled on transfer and 112 on withdrawal. Multiplying the differences between a broken producer and each enabled destination gives a nonzero polynomial of degree at most 118 × 24 by distinct tags. Exclude 279 denominator roots including empty slots and 235 roots of the cleared numerator. With p = 2³¹ − 1 and a = ⌈2²⁵⁶/p⁵⌉/2²⁵⁶, two fresh independent pairs and a list of at most 469 candidates cost at most 469(3346a)², about `2^(-277.71)`. This fits the [existing allowance](lean436/Sound/Charges.lean#L23-L44) of 469(3724a)². The new initialisation terms multiply a multilinear selector by at most one state word. The additional link fits an existing slot, so the product of copy denominators has the same degree bound and the sumcheck limit remains 27.

Conditional on the same list, transcript and extraction arguments for the new rows, the [per-proof calculation](SOUNDNESS-V2.md) therefore retains `Q · 2^(-133.6) + k · 2^(-133.5)` for Q caller reads and k submissions, plus the separate SHA-256 binding term (binom(s,2) + s(s+1))/2²⁵⁶ at s = Q + 1369k total reads. Additional shared reads must enter the budget. SHA-256 has the standard 128-bit birthday scale.

Consider a full viewer who knows the opening and tries to spend without the account holder’s authorisation. Exclude failed extraction, unauthorised replay or redirection and failure of historical tree or note binding. A different pair (ak,nk) for that owner gives a compression collision with a witnessed authentication preimage on both sides. For the original pair the viewer must recover a preimage of ak. The same nk and salt give the same nullifier, so a second settlement fails at the marker. Distinct notes with a common marker still require the [D1 history argument](FGRED.md).

I would require 128-bit classical resistance for the new witnessed compression and authentication preimage games under joint exposure of the viewing material. These extend the [fixed Poseidon2 assumptions](TRUST-V2.md#cryptographic-assumptions). The compression fixes only four input words, so counting ten output words alone cannot justify collision resistance. The computed ak on each side supplies the additional condition as in the [witnessed node argument](PROOF128.md#poseidon2-assumptions-and-generic-bounds). The preimage game must cover the actual 32-byte seed sampler, multiple targets and prior proofs. Replacing the extracted root and its two labelled children costs two HKDF dual-PRF/PRF hops. Using the [key-tree estimate](KEYSPROOF.md#2-key-tree-resolver-and-viewing-keys-item-2) at work 2⁹⁶, overhead 2⁴⁰ per hop and two children gives log₂(work/loss) ≈ 160 for those hops alone. The full viewer can compute all descendants of full, so the comparison retains those descendants.

For privacy compare the real record with a simulation given the same public data and authorised viewing material. The viewer learns spend links by design. An outsider or incoming viewer additionally needs joint pseudorandomness of undisclosed nullifiers and salts given owner images, plus the existing envelope assumptions. In particular the full viewer cannot serve as the hidden-key adversary in the old nullifier game.

I computed the following ranks by optimised finite-field elimination at the [B3 test points](B3RANK.md#the-four-matrices). The helper loses two columns. The new layout has 1,023 + 2 × 808 = 2,639 independent extension-field samples.

| Matrix | Dimensions | Measured rank |
|---|---:|---:|
| Trace | 119 × 220 | 119 |
| Mask | 92 × 744 | 91 |
| Helper | 254 × 809 | 209 |
| D | 416 × 744 | 319 |

If the balanced translation, oracle coupling and retry hypotheses extend to these matrices, the [seeded calculation](COUPLING12.md#from-the-rank-decision-to-the-shared-oracle) with 29,599 base draws and 151,520,128 calls as allowances, miss bound 0.0897443, eight attempts, 2²⁰ payments and 2⁹⁶ external reads gives distance below 620901/10⁴⁵ + 2⁻²¹¹, about `2^(-130.24)`. This conditional estimate covers the proof record. It excludes the computational costs of hiding wallet keys, envelopes and network metadata.

## Work before adoption

I estimate 190–310 job-hours, counting one hour of work by one worker as a job-hour. The ranges assume reuse of the circle arithmetic, coding bounds, Pool execution proofs and proof generators. They include integration and review of the changed statements. They exclude an independent audit and deployment.

| Work | Estimated job-hours |
|---|---:|
| Implement scoped exports, recovery and change in both wallets. Version addresses, witness, transcript, pool and registry together. Test restoration and disclosure. | 26–42 |
| Rebuild the [payment relation](B3MODEL.md), packed selectors, copy and degree proofs, completeness and extractor with revised cost. | 34–54 |
| Certify the four minors, balanced masking, sampler and [retry coupling](closeout/Retry6.lean) through the actual prover. | 36–60 |
| Prove the key-tree and viewer games, D1 history, unique consumption and [redirect resistance](closeout/Redirect6.lean) with the new primitive assumptions. | 36–62 |
| Re-emit and refine verifier, prover, client and [browser](closeout/Browser6.lean), check Pool compatibility and recompose [native_pool6 and spl_pool6](closeout/Pool6.lean). | 42–68 |
| Repeat the release gates, worst-case CU analysis, linked spends, mutations and [axiom audit](auditfix/axioms-pin6.tsv). | 16–24 |

## Reproduction

The [receipt](nksplit/receipt.json) records the hashes, signed CU, proof timings, ranks and GNU time measurements. On branch `v2-128-nksplit` the experimental source is at `f8e6ae56bc2`. I used the [PIN-6](V2-PIN-6.md#reproduction) N verifier source and signed harness from the pinned Rust base, the original Pool ELF and the [R13 overlay](pin20/v2_wallet13.py). The simulator retains the PIN-6 registry identifiers. The prototype verifier is for LiteSVM only.

In an empty sibling of the prepared PIN-6 workspace, with the pinned tools on PATH, run the following command. The [script](nksplit/run.sh) collects the individual commands used for the measurements. It requires the prepared workspace’s source trees, Cargo caches, auxiliary ELFs and harness build script. Each heavy command runs in a separate 6/8 GiB scope with swap disabled.

```sh
bash "$REPO/docs/v2-128/nksplit/run.sh" "$PIN6_WORKSPACE" "$CHROME_HEADLESS"
```
