# The soundness theorem for Aspis V2

I bound the probability that the Aspis V2 verifier accepts a proof for which a straight-line extractor fails to recover a valid spend witness. In the exact-field random-oracle model without grinding, for an attacker making `Q` SHA-256 queries and submitting `k` proofs, the per-proof STARK soundness error is bounded by

    Q · 2^-133.6 + k · 2^-133.5

aside from SHA-256 collisions at the standard 128-bit birthday scale. Every correlated-agreement step in the two-fold opening proof uses BCH+25 Theorem 4.6, proved in Lean 4 from ArkLib over the decic challenge field `G` with no unproven coding-theory conjectures. Lean proves pointwise equivalence between the translated Rust verifier and the mathematical model, and extends the soundness guarantee through the translated Rust pool program for both native SOL and legacy SPL pools from a real pool initialisation.

## The setting

Aspis V2 operates over the Mersenne prime field `M` of order `p = 2^31 - 1 = 2,147,483,647`. Every element of `M` fits in one 32-bit machine word, and because `2^31` leaves remainder `1` modulo `p`, a 62-bit product `h · 2^31 + l` is congruent to `h + l` modulo `p`, so reduction takes a shift, an addition, and at most one subtraction of `p`. The trace evaluates 30 columns of length 1,024 over `2^23 = 8,388,608` points of the circle `x^2 + y^2 = 1` over `M`, grouped into `N = 2^21 = 2,097,152` four-point fibres at rate `2^-13`.

The verifier draws semantic, copy-check, and out-of-domain challenges from the quintic extension `F = M[X]/(X^5 - X - 6)` of order `p^5 ≈ 2^155`, and samples three simultaneous out-of-domain points in `C(F) \ C(M)`. For affine batching across all 30 columns and both Circle STARK folds, the verifier extends to the decic field `G = F[Y]/(Y^2 + 1)` of order `p^10 ≈ 2^310`. Because `p ≡ 3 (mod 4)` and degree 5 is odd, `-1` is a non-square in `F`, so `Y^2 + 1` is irreducible over `F`.

I model SHA-256 as a single classical random oracle. Every new byte string receives an independent uniform 256-bit digest, and repeated queries return the original digest. The attacker makes at most `Q` SHA-256 queries and submits `k` proofs (at least one) adaptively; after each submission the attacker learns whether the verifier accepted and chooses subsequent queries and submissions from everything observed so far. The verifier evaluates SHA-256 at most 1,369 times per submitted proof (at most 245 transcript calls, 63 leaf calls, and `367 + 367 + 327 = 1,061` internal parent calls across the three 21-level binary Merkle trees). The verifier's SHA-256 calls are charged through `k` and through the single-log SHA-256 binding term `J(s) = (C(s, 2) + s(s + 1)) / 2^256`; the binding term counts both collisions between distinct inputs and advance references to an output before the corresponding input is queried.

## The statement and the extractor

I construct a straight-line extractor that reads the public statement, the proof, and the ordered SHA-256 query log through verification. The extractor makes no new oracle queries and never rewinds the prover. A valid spend witness for an Aspis V2 payment consists of:

- a spent note with a 10-limb spending key, a 10-limb salt, a value below `2^30`, and an asset identifier,
- a 24-level Merkle path from the note's commitment through a domain-separated pair leaf (`0x4153_1006`, with the explicit second-slot occupancy bit in lane 22) to the checkpointed anchor root named in the statement,
- the public nullifier computed from the spending key and input salt via width-24 Poseidon2 (`0x4153_0002`),
- the outputs, comprising the change note (whose salt is derived inside the circuit by the parallel Poseidon2 squeeze `0x4153_0007`) and either the recipient note (with salt squeezed under `0x4153_0008` on a private transfer) or the strictly positive public withdrawal amount, satisfying exact integer balance `input = payment + change + fee` with every value below `2^30` so no sum can wrap modulo `p`,
- and the live-lane append transition updating the lane root and Merkle frontier.

To recover the witness, the extractor scans fibre indices in the query log, decodes the authenticated leaves with zero completion for unqueried subtrees, and tests both folding equations against the verifier's actual affine coefficients, fold challenges, and 64 final coefficients. Outside the charged failure events, acceptance guarantees at least 25,488 good fibres, so the extractor collects 256 distinct successes, inverts the four-point circle transform on each of the 27 base columns, solves the `256 × 256` evaluation system over `M` by Gauss-Jordan elimination to recover all 1,024 coefficients of every base column, undoes the row permutation, reads the witness, and checks the spend relation directly.

The extractor has an explicit polynomial cost bound proved in Lean ([`Cost3/Proved.lean`](lean436/Cost3/Proved.lean#L76-L86)). In the deterministic worst case, scanning, elimination, and witness checking take at most `985,435,588` mixed field operations (or `187,300,613,572` base-field operations in `M`), and sampling random indices before falling back to an ordered scan lowers the expected arithmetic cost below `57,519,257` mixed operations with zero added error.

## Where the 133 bits come from

The opening proof reduces 30 circle columns through two four-to-one folds onto a 64-coefficient final polynomial. The soundness proof tracks three Reed-Solomon codes strictly inside the Johnson radius, with required agreement `T_0 = ceil(1.1 √(n_0 d_0))` on the circle and `T_{i+1} = ceil(T_i / 4)` on each fold.

| Code | Length `n` | Degree bound `d` | Required agreement `T` | Maximum list size `L` | Exceptional cap in `G` |
| --- | ---: | ---: | ---: | ---: | ---: |
| Circle in rational coordinates | 8,388,608 | 1,024 | 101,951 | 469 | 529,212,457,110,552,515 |
| First folded line | 2,097,152 | 255 | 25,488 | 460 | 399,246,391,137,247,107 |
| Second folded line | 524,288 | 63 | 6,372 | 436 | 101,599,241,861,691,146 |

At each folding and affine-batching step, I apply BCH+25 Theorem 4.6 over `G` ([`Proximity.lean`](bchlink/BCHLink/Proximity.lean#L9-L28)), proved in Lean 4 from ArkLib. Outside the single exceptional challenge set bounded in the last column, any subset of at least `T` positions where the combined word agrees with a low-degree polynomial lifts to low-degree interpolants for every constituent word on the exact same subset. Because `|G| = p^10 ≈ 2^310`, the three correlated-agreement charges and the circle subspace charge together sit below `2^-246.2`.

In transcript order, the dominant term is the 21-query fibre opening step. If fewer than 25,488 fibres satisfy both fold checks, drawing 21 distinct indices out of `2,097,152` without replacement hits the bad set with probability at most

    H = C(25487, 21) / C(2097152, 21) < 2^-133.62

with `-log2 H = 133.624793`. Every other round in the transcript is substantially smaller, as verified in exact rational arithmetic in [`Charges.lean`](lean436/Sound/Charges.lean#L23-L44):

| Transcript step | Error formula | `-log2` (rounded) |
| --- | --- | ---: |
| 21 fibre queries without replacement | `H = C(25487, 21) / C(2097152, 21)` | 133.62 |
| 10 semantic sumcheck rounds (degree 27, list `L = 469`) | `270 L a` | 138.05 |
| Row batching, equality, helper, mask, and inactive checks (`θ`, `eq`, `μ`, `η`, `κ`) | `32 L a`, `10 L a`, `4 L a`, `L a`, `7 L a` | 141.13 to 146.13 |
| Residual check and 6-round final sumcheck (`ρ`, `λ`, 6 quadratic rounds) | `40 a`, `a`, `12 a` | 149.68 to 155.00 |
| Affine batching and both folds over `G` | `(29 K_0(1) + 2 L) b`, `(K_1(3) + 6 L) b`, `(K_2(3) + 6 L) b` | 246.27 to 253.50 |
| Copy checks (two independent tests) and 3 out-of-domain points | `L (3724 a)^2`, `C(L, 2) (1024 c)^3` | 277.40 and 418.26 |

Here `a = ceil(2^256 / p^5) / 2^256 ≈ 2^-155` bounds the largest atom of the `F` sampler, `b = a^2 ≈ 2^-310` bounds the largest atom of the `G` sampler, and `c = a / (1 - p a)` accounts for rejecting base-field parameters during out-of-domain sampling. Summing every round error across one submission gives `R < 2^-133.54` (`-log2 R = 133.546341`), proved in Lean as `R ≤ (7 / 10) · 2^-133 < 2^-133.5`. Each single fresh oracle query starts at most one test group and incurs error at most `H ≤ (659 / 1000) · 2^-133`, and after multiplying by the byte-sampler correction factor (which is below `1 + 2^-95`) the per-query error stays strictly below `2^-133.6` ([`SoundPerProof.lean`](compose/SoundPerProof.lean#L104-L138)). No grinding enters any term.

## From the Rust verifier and pool to end-to-end soundness

The on-chain verifier and shielded pool are written in Rust and translated into Lean 4 (`AspisV2` and `AspisV2Pool`) using Charon and Aeneas. Both crates share one unified set of external definitions so cross-crate external agreement holds by reflexivity. Directly against the verifier translation, Lean proves the pointwise equivalence theorem `verify_iff_model_recorded_pure` ([`TopIff.lean`](refine/iff/TopIff.lean#L120-L128)): on every clean recorded trace, under caller agreement and the explicit verifier allocation premise (`VerifierAllocations`, for the three exact reservations of 120, 64, and 60 quintics), the translated Rust verifier accepts if and only if the mathematical model accepts.

Because a verifier that rejected every input would satisfy soundness vacuously, Lean also instantiates the biconditional on the real 65,372-byte recorded withdrawal ([`AcceptingFixture.lean`](refine/iff/AcceptingFixture.lean#L73-L77)). Both caller agreement and trace cleanliness are discharged unconditionally for the recorded 1,263-query trace, both sides of the equivalence evaluate to true under `VerifierAllocations`, and flipping byte 16 in the first commitment root causes both the translated verifier and the model to reject ([`AcceptingFixture.lean`](refine/iff/AcceptingFixture.lean#L284-L289)). Independently, the Lean model verifier replays and accepts both recorded linked-chain proofs unconditionally ([`LinkedReplay.lean`](b3replay/LinkedReplay.lean#L30)).

Combining verifier equivalence with the translated pool program establishes end-to-end soundness for both native SOL and legacy SPL pools (`v2_theoremA5_pin5`, `v2_theoremA5_pin5_call`, `v2_theoremB6_pin5`, and `v2_theoremB6_pin5_level` in [`funds12/ComposedSoundness.lean`](funds12/ComposedSoundness.lean#L138-L233)). The theorems start from a real pool initialisation (`AS2I`) executed through the translated pool entrypoint on a freshly deployed pool program ([`as2i_genesis_derives_all`](funds11/OrderedHistory.lean#L10695)), and derive the initial vault invariants, absence of forged checkpoints, empty lane state, cross-transaction checkpoint authenticity, persistence of the eight 928-byte lane accounts across interleaved non-pool transactions, SPL mint-decimals preservation, and verifier cross-program return-data attribution inside Lean. Across any finite sequence of pool initialisations, deposits, checkpoints, spends, and interleaved non-pool transactions, the theorems prove no double spend (every nullifier is accepted at most once), no theft (any strict vault decrease requires an authorised spend accepted by the translated verifier), and no created funds (both vault balance conservation and chronological UTXO note conservation), both with an attacker acting alone and with honest users present.

The soundness theorems depend only on adopted Solana and legacy SPL Token runtime facts, standard named cryptographic assumptions (SHA-256 as a random oracle and Poseidon2), the standard random-oracle modelling of the verifier's hash calls (`VerifierRoLogged24`, proved equivalent to oracle-trace containment and un-derivable from the fixed external hash symbol alone), the security-game submission and work-accounting boundaries, and `VerifierAllocations`. Independent audits accepted each step. Every assumption is listed in [Trust](TRUST-V2.md).

## Historical notes, Faerie Gold, and redirect resistance

Knowledge extraction guarantees that an accepted proof comes from a witness satisfying the deterministic Poseidon2 and balance equations. Linking the extracted witness back to a historical note created by a prior deposit or spend compares the extracted Merkle path against the authenticated pool history under the standard 128-bit width-24 Poseidon2 assumptions (8 full rounds, 22 partial rounds, rate 14, capacity 10, 40-byte digests), including witnessed-child collision and zero-preimage resistance for domain-separated pair leaves (`0x4153_1006`, [Trust](TRUST-V2.md#cryptographic-assumptions)).

To prevent Faerie Gold duplicate-nullifier attacks, the pool derives every deposit salt on chain from `(lane_id, expected_leaf_index)` under `0x4153_0006`, and the spend circuit derives both change and recipient output salts via two parallel domain-separated Poseidon2 squeezes (`0x4153_0007` and `0x4153_0008`) from the spent note's private nullifier state. Lean proves that any repeated `(owner, salt)` pair or duplicate nullifier in a valid extracted ledger reduces to a collision in the salt family or nullifier function ([`Reduction.lean`](fgred/Reduction.lean#L129-L132)).

The initial Fiat-Shamir absorption hashes all 2,037 bytes of the public payment statement and settlement envelope before any challenge is squeezed. Changing the recipient, withdrawal destination, delivery address, amount, fee, payout account, asset, or nullifier alters the 2,037-byte input and forces a fresh initial hash, so any attempt to redirect an observed honest proof reduces to extraction failure, a nullifier collision, or spending-key recovery ([`SimSound.lean`](lean436/Priv/P16/SimSound.lean#L2146-L2159), [`ComposedSoundness.lean`](funds12/ComposedSoundness.lean#L199-L233)).

## Where to find it

The ArkLib proximity theorem is `V2.Sound.Geom.v2_proximity` in [`bchlink/BCHLink/Proximity.lean`](bchlink/BCHLink/Proximity.lean#L9-L28). The interactive and online byte-oracle bounds are `V2.Sound.Geom.v2_payment_interactive_proved` and `V2.Sound.Geom.v2_online_byteOracle_proved` in [`bchlink/BCHLink/Soundness.lean`](bchlink/BCHLink/Soundness.lean#L32-L70), and the rounded per-proof inequalities are in [`compose/SoundPerProof.lean`](compose/SoundPerProof.lean#L76-L138). The pointwise Rust verifier equivalence is `V2.Refine.Iff.verify_iff_model_recorded_pure` in [`refine/iff/TopIff.lean`](refine/iff/TopIff.lean#L120-L128), and the genesis-initialised end-to-end soundness theorems for native SOL and legacy SPL pools are `V2.Funds12.v2_theoremA5_pin5`, `v2_theoremA5_pin5_call`, `v2_theoremB6_pin5`, and `v2_theoremB6_pin5_level` in [`funds12/ComposedSoundness.lean`](funds12/ComposedSoundness.lean#L138-L233). For the full theorem table, assumptions, and verification steps see [Coverage](COVERAGE-V2.md), [Trust](TRUST-V2.md), [Fifteen-minute reviewer guide](REVIEWERS-V2.md), and [Reproducing the checks](REVIEW-V2.md).
