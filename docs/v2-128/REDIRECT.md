# Withdrawal destinations and disclosed proofs

When a wallet withdraws funds, it names the receiving account in the payment. The pool compares that account key with the destination in the payment before invoking the verifier. For a nonzero fee the pool also checks the payout account. The verifier hashes the payment, both tree states and the first commitment before sampling the first challenge.

I proved that a withdrawal to a new destination requires acceptance on fresh public bytes. I also proved that, apart from the campaign extraction error, one can recover a key and salt for the disclosed nullifier from the simulated log and the submitted offers. For recovery of the original key and salt I could justify only the general probability bound of one.

## What the verifier hashes

In the rewritten tree, the adapter decodes the request, checks the accounts and passes three slices to the verifier. The payment occupies bytes [113, 429) of the request. The live tree starts at byte 80 of the lane account and the candidate tree occupies the first 848 bytes of the staged buffer. The 65,372 proof bytes follow the candidate tree.

Write H for SHA-256 and use juxtaposition for byte concatenation. The initial state is H(domain tag 00 LE32(2037) public C1). Here domain is the 42-byte string `UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2`, tag is `v2-f5h-a2t-gaff-b21-q21`, 00 is one zero byte and C1 is the 32-byte commitment at proof offset 16. The public bytes consist of `ASF24V01`, the 316-byte payment, the output lane, two little-endian 64-bit sequences for the checkpoint and live lane, then the two 848-byte trees. The verifier then hashes the initial state followed by bytes 00 a0 and the first five-byte record. The first sample comes from hashing this last digest followed by byte 01.

The offsets below are half-open intervals within the payment. Add eight to obtain offsets within the public bytes. The references in the last column are to `pair_forest_w24.rs` unless another file is named.

| Payment bytes | Meaning | Comparison or use by the pool |
|---|---|---|
| [0, 8) | Transfer or withdrawal magic | Decode the tagged payment and select custody operations (959–991, 649–659). |
| [8, 40), [40, 72), [80, 84) | Master account, deployment domain, asset identifier | Authenticate the master address derived from the mint and compare all three values (415–431, 494–497). |
| [72, 80), [84, 124) | Anchor sequence and root | Authenticate the checkpoint and compare the sequence and global root (440–466, 499–503). |
| [124, 164) | Nullifier | Derive the output lane and reserve the marker for the master and canonical nullifier (434–438, 516–578, 1047–1058). |
| [164, 204) on transfer | Recipient note commitment | The verifier checks the private output in the tree transition. There is no public recipient account or public transfer amount. |
| [164, 168), [168, 200) on withdrawal | Amount and destination account | Plan the transfer for the specified amount and compare the destination key (659–686, `vault.rs` 566–568 and 1028–1037). Bytes [200, 204) are zero. |
| [204, 244) | Change commitment | The verifier checks the output in the transition. The pool installs the returned tree (853–946). |
| [244, 248), [248, 280) | Fee and payout account | A zero fee requires a zero payout key. For a positive fee the pool plans a second transfer and checks the specified key (650–651, 691–725 and the same vault checks). |
| [280, 312), [312, 316) | Delivery digest and four zero bytes | Compare the delivery digest with the instruction carrier (1013–1028). The pool checks padding when decoding the payment. |

The mint public key is implicit in the master account. The verifier adapter and pool both derive the master address from the stored mint, bump and pool program. For SPL the pool compares the mint account key and the mint fields of the vault and destination with the stored mint (`vault.rs` 531–545, 587–592). For SOL the pool checks the native identity and lamport vault (75–78, 1008–1046). The pool converts the public amounts to base units. The pool authenticates the verifier, passes the original request, checks the return program, settles custody and checks the returned binding and next index within the same transaction (1060–1139, 853–877). A failed check rolls back settlement.

## A fresh withdrawal can have a witness

Consider an adaptive client that requests honest proofs and then submits a withdrawal with a nullifier from one of those requests. Suppose that the destination differs from every withdrawal destination requested for that nullifier. I proved in [Lean](redirect/Fresh.lean) that the first hash input differs from every requested initial input, even if the commitments differ. A comparison with just one request would miss the possibility that the client asked for a second payment to the new destination. The statement of freshness concerns the public bytes. It entails neither inequality of the proof strings nor inequality of the hash outputs.

In the [P16 experiment](lean436/Priv/P16/SimSound.lean#L2375) I obtained the following inequality, where the simulated event requires a valid extracted witness for a fresh withdrawal satisfying the destination predicate.

    Pr[real fresh acceptance with changed destination]
      ≤ Pr[simulated extraction] + simSoundBound(n, Q, Q, 0, 0).

I allowed any matching payment in the family on the right. There is no guessing factor for the target or the submission. I charged all calls outside honest proving, including verification, to Q. The two zeros avoid adding another verification or preprocessing allowance.

To discard the simulated probability by [witness-free soundness](lean436/Priv/P16/SimSound.lean#L2334), one would have to exclude every valid witness. The destination enters the Fiat–Shamir input but a change of destination alone leaves the algebraic spend relation unchanged. For the [withdrawal of 100 with a fee of 37](campaign/Checks.lean#L34), I proved that the changed payment is valid, satisfies the freshness condition and has the original spend witness. Applying P16 a second time would still leave the case of successful extraction.

## What can be recovered

For the [campaign](CAMPAIGN-SOUND.md) I used the ordered verifier with scaled leaves. Let R denote fresh acceptance with the same nullifier and a different destination from at least one requested withdrawal. This includes the case above. Let E denote failure of the campaign condition on repeat witnesses and simultaneous extraction. I kept the original quantifiers over clients, observations, batches and submissions.

In the simulation I indexed the pure oracle log once and applied the batch extractor to all k submissions, retaining at most one twenty-word input per submission. The algorithm uses the client's observation to select the submissions. It needs neither the honest witnesses nor a list of successful submissions. Let W be the event that at least one of these inputs gives the nullifier of a requested payment.

To justify that test I proved a [uniqueness result for the permutation rows](redirect/Permutation.lean). The packed equations determine the intermediate cells in each group of four partial rounds, since the entries lie in the base field. I then [derived the nullifier](redirect/Opening.lean) from an arbitrary valid spend witness. The copy equations identify the first ten words with the key at row 12 and the next ten with the salt at rows 28 and 44. In blocks 25 and 26 the prover absorbs fourteen words and then six, with eight zero words of padding. The first ten output words equal the public nullifier.

Write K for recovery of the original key and salt together, and C for recovery of a different input with the same nullifier. For this withdrawal predicate I proved [the reduction](redirect/RedirectReduction.lean) and [all three campaign conclusions](redirect/Composition.lean), including the comparison for arbitrary tests of the observed data. With Δ as in the campaign and probabilities of W, K and C taken in the simulation, I obtained

    Δ ≤ Pr[W] ≤ Pr[K] + Pr[C]
    Pr[E] ≤ min(1, A)
    Pr[E ∪ R] ≤ min(1, A + Pr[W]).

I used one simulation for the union. This avoids charging a separate semantic term for histories or for unexposed owners. The inclusion in W holds for every choice of recorded game violations in Δ. It uses equality of nullifiers and does not extend to arbitrary redirect predicates.

The [owner preimage assumption](PROOF128.md#L221) excludes the disclosed nullifier. Even after replacing the honest proofs by simulated proofs, the client still knows that nullifier. The campaign also fixes the honest data before quantifying over clients and imposes no independence between a client and a particular key. A numerical bound on K needs a distribution of secret keys, a restriction on the information initially available to the client and an authorisation argument allowing the actual public disclosures. For C one would need to relate the two base-field blocks to the fixed permutation game and account for the work of producing and comparing candidates, including unsuccessful submissions. I used neither assumption in the inequalities above.

## Numerical evaluation

I used the [same grid](redirect/grid.csv) as the campaign, with n = 2<sup>20</sup> honest requests and k equal to 1, 2<sup>20</sup> or 2<sup>40</sup>. Let L denote the campaign privacy cost and H the per-read loss. With M = 2<sup>256</sup> I obtained

    s = Q + 1124n
    A = L + 1369ns/M + sH + (3s² + s)/(2M)
    simSoundBound(n, Q, Q, 0, 0) = A + s²/M.

I proved the last equality in Lean. The campaign already accounts for separation of competing state producers on the clean log. I used exact rational arithmetic for both costs and rounded only the logarithms. The first two numerical columns give −log₂ of the uncapped losses. Every row applies to each of the three submission counts because Q includes verification. The last column gives a probability bound with Pr[W] ≤ 1.

| log₂ Q | Campaign A | P16 loss | Upper bound on Pr[E ∪ R] |
|---:|---:|---:|---:|
| 64 | 69.601649630 | 69.601649630 | 1 |
| 96 | 37.601649605 | 37.601649589 | 1 |
| 128 | −0.604634766 | −1.333763614 | 1 |

At Q = 2<sup>128</sup> even the birthday contribution to A exceeds one. Dividing the full bound by Q yields the reciprocal of Q in each row, independently of the protocol.

## Interleaved verification and positive probability

I proved a [conditional connection to the translated verifier](redirect/Interleaved.lean). For a successful recorded call on fresh public bytes, suppose that every request is an initial absorption, a Merkle request or a successor of a recorded request with the right parent digest. The successor uses offset 34 for a 66-byte reseed and offset zero otherwise. On the good simulation event I proved by induction that the simulator did not program any of these keys. Hence I could use the corresponding entries of the pure log in the translated verifier argument. Except with probability at most min(1, A), one supported tape suffices for every such batch of up to k calls. I retained the validation, input agreement, statement agreement and vector reservation hypotheses of the [forward argument](campaign/Forward.lean).

I checked the parent condition in the [public withdrawal replay](redirect/fixture.py). The 1,254 distinct requests comprised one initial absorption, 188 other transcript successors, one reseed, 63 leaves and 1,001 branches. I reproduced the ordered request digest, both folds and all 33 semantic lanes. For a uniform byte oracle the probability of these exact answers at these fixed keys is 2<sup>−321024</sup>. This calculation concerns the public fixture of 700 with a fee of 37, separate from the witness example of 100 above.

In Lean I proved that [any consistent finite log has positive probability](redirect/Positive.lean) for a client that requests the same honest payment any number of times, ignores the responses and then makes the prescribed reads. I constructed [private tapes](redirect/Support.lean) on which the background oracle remains unchanged. Given acceptance on such a log I obtained positive probability of acceptance in the real campaign. Ignoring the responses allows failed honest requests as well as successful ones.

Target not yet established. In addition to the disclosed-owner and work obligations above, I still need to derive the parent condition for all successful translated executions and certify an accepting log in Lean, including successful disclosure for a claim about seeing an honest proof. The [implementation obligations](V2-PIN.md) include prover refinement, wallet entropy and correspondence through compilation, the runtime and settlement. I made no implementation change or new CU measurement. The objective remains more than 128 classical bits without grinding and at most 1,300,000 CU for verification and settlement in one transaction after staging.

## Where this comes from

I checked the V2-PIN-1 verifier ELF `86bd5702`, pool ELF `a0f5175f`, raw `AspisV2/Funs.lean` `d43f8547` and the [rewritten source hashes](extract/rewritten.sha256). The account comparisons above come from source inspection. For the verifier, the corresponding translated calls are at lines 51743–51999, 39610–39635, 39459–39475 and 38690–38781 of `Funs.lean`. The domain constant starts at line 20251.

| Reconstructed source | Lines |
|---|---|
| `programs/r1-cost-probe/src/r1_pool_adapter_w24.rs` | 247–273, 294–317, 383–403, 459–535 |
| `crates/aspis-statement/src/pool_v1/f5w24_types.rs` | 334–466, 550–597, 612–645 |
| `crates/aspis-r1-cost-probe/src/f5w24_verify.rs` | 339–388, 537–578 |
| `programs/aspis-pool/src/pair_forest_w24.rs` | 395–511, 516–629, 638–818, 843–1140 |
| `programs/aspis-pool/src/vault.rs` | 505–675, 997–1061 |

The [Lean serialisation](lean436/P10/Public.lean#L35) has the same field order. Equality of the public bytes implies agreement on the applicable fields by [P16 binding](lean436/Priv/P16/Binding.lean#L163). Distinct inputs need not have distinct hash outputs.

The main statement is [V2.Redirect.sound](redirect/Composition.lean) on `v2-128-redirect` at `7f8bdb37f90`. I compiled the [ten targets](redirect/runs.tsv) individually with Lean 4.36.0-rc2. All exited with status zero in 23.46 seconds in total, with peak RSS of 4,538,200 KiB and zero swaps. Each scope had MemoryHigh = 6 GiB, MemoryMax = 8 GiB and MemorySwapMax = 0. In earlier attempts Lean reached its internal memory limit while reducing the payment schedule. I kept the schedule symbolic by first proving the support lemmas for arbitrary games. The generated extract from P15 retains the original deprecated names for two conditional lemmas.

Of the [23 axiom checks](redirect/axioms.tsv), 21 used only propositional extensionality, classical choice and quotient soundness. For the two results about translated calls I also used the three hash and two allocation declarations from the forward argument.

From the repository root, check the sources, the public fixture and both grids with

    bash docs/v2-128/redirect/replay.sh --check

To print the reduced hexadecimal fractions, run

    python3 -B docs/v2-128/redirect/evaluate.py --exact

The grid includes SHA-256 digests of the two uncapped losses. I encoded each reduced fraction as lower-case hexadecimal numerator and denominator separated by a slash. For a Lean replay, use [the script](redirect/replay.sh) without arguments from an empty build directory with the [campaign cache settings](CAMPAIGN-SOUND.md#where-this-comes-from). Set CAMPAIGN to the directory containing the eight campaign sources and compiled modules.
