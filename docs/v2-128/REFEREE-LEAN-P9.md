# Independent Referee Audit of Lean Pass 9

## Executive summary

I audited all 55 new Lean 4.32.0 modules in Pass 9 (`docs/v2-128/lean/P9/*.lean`), confirming zero edits to Passes 1 through 8 and verifying all 233 file digests in `docs/v2-128/lean/P9.sha256`. I checked every Pass 9 claim directly against the residual gaps in [REFEREE-LEAN-P8.md](REFEREE-LEAN-P8.md), the analytical protocol documents [PROOF128.md](PROOF128.md) and [ZK128.md](ZK128.md), and the V2 Rust source overlays (`bincu_gaff.py`, `bincu_opt6_transcript_slices.py`, `domain2_scale.py`, `f5h_privacy.py`, `v2_zkfix_seed.py`, and `v2_zkfix_reject.py`), without relying on the classifications in [LEAN-P9.md](LEAN-P9.md). I independently recompiled all 229 targets in the Pass 9 dependency closure (174 local imports and all 55 Pass 9 modules) sequentially one file at a time (`lake env lean -M6144 -j1`) into a clean object cache, followed by `Sound/FreshCampaign.lean`, `Referee/SoundGeometry.lean`, and 10 new joint-satisfiability and exact-verification probes in [Referee/P9Probe.lean](lean/Referee/P9Probe.lean). Every target exited with status `0`, zero swaps, zero `sorry`, and `#print axioms` output restricted to subsets of `[propext, Classical.choice, Quot.sound]`.

Pass 9 genuinely closes four major mathematical obligations from Pass 8. First, `Sequential.paymentBound` and `Sequential.byteOracle` (`P9/Bound.lean`, `P9/Wire.lean`) remove the external `registration` premise in the byte-oracle soundness model by decoding all round bodies from the absorbed byte log and reconstructing the unique linear and fourth-degree coefficients sequentially. Second, `Dependence.unrestrictedUpper`, `Dependence.helperUpper`, and `Dependence.maskUpper` (`P9/Upper.lean`, `P9/Minors.lean`) prove unconditionally that the unrestricted, helper, and mask-projection ranks are at most `209`, `209`, and `91` for every challenge tuple `Points`, while `Node.lean` through `Publication.lean` supply the concrete injective circle-line node across all `2,097,152` lines and all three prediction laws (`18` extension values, `65` base coordinates, and `21` line nodes). Third, `Extended` and `Schedule` (`P9/Tagged.lean` through `P9/Joint.lean`) construct a single causal `151,520,064`-slot byte program covering the `0x7e`/`0x7f` tags, all 24 derived-seed Merkle trees, all 522,672 expander blocks, and all 1,960 transcript queries, proving global domain separation and the stopped joint-view bound `Campaign.jointView`. Fourth, `Campaign.Stopped.repeated` (`P9/Repeated.lean`) composes repeated adaptive stopped calls with state-dependent histories.

On the key privacy question, `Schedule.incompatible` (`P9/Split.lean`) reflects a modelling choice in Pass 8 and Pass 9's `Circuit.split = alloc`, because `alloc` places the 80 derivation words of `PrivateDraws.Row` (including the master seed) on the fixed observer side `Draw` rather than the hidden label side. It does not reflect a privacy weakness of V2's real prover. Under the production overlays (`v2_zkfix_seed.py`, `v2_zkfix_reject.py`), the prover draws a fresh 32-byte master seed from platform cryptographic randomness, derives retry seeds via domain-separated SHA-256 hashes, omits both the retry key and the attempt index from the 65,372-byte wire format, and produces an identical conditional proof distribution across all passing attempts.

Target not yet established. Classical attack-work security above 128 bits without grinding for Aspis V2 verification and pool settlement in one Solana transaction within 1,300,000 CU remains open across the unclosed obligations listed in Section 7.2, namely deriving `Read ∧ ordered` and Merkle/hint decoding from an accepting verifier execution, proving the four concrete F9 polynomial witnesses and nonzero minors (`119`, `209`, `91`), constructing a privacy split that keeps private seeds on the hidden label side with online payloads and shared-cache continuation, closing F6 extraction cost metering, unifying the Lean 4.36 ArkLib BCH+25 discharge with Lean 4.32, constructing concrete `Geometry`/`Codes D`, proving Poseidon2 spend semantics, and proving source-to-model refinement.

---

## 1. Audit of F5: sequential byte reader, V2 wire format, and remaining hypotheses

### 1.1 Absence of any registration hypothesis in `Sequential.byteOracle`

In Pass 7 (`P7/Transfer.lean:82-94`), `Strict.paymentBound` required the caller to supply an external `parseMessages` callback, an unconstrained `aux : Auxiliary D (Raw (v2 e))` table callback, and a universal `registration` theorem proving `Tables` for every decoded path record. In Pass 9, `Sequential.paymentBound` (`P9/Bound.lean:72-82`) and `Sequential.byteOracle` (`P9/Wire.lean:147-154`) carry no `registration` premise, no `parseMessages` parameter, and no `aux` parameter:

```lean
theorem byteOracle (C₀ : Codes D) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => wireFailure e D layout packing p scan Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧ factor - 1 < 1/(2:ℚ)^95 ∧ factor * readLimit < R
```

Here `factor = λ = max(1, (af)^58, (c(f - p))^3)` satisfies `λ - 1 ≈ 2.287678 × 10^-29 < 2^-95` (`-log₂(λ - 1) = 95.142031`, recomputed in exact rational arithmetic) and `λ · (659/1000) · 2^-133 ≈ 2^-133.601650 < R < 2^-133`.

Pass 9 eliminates the Pass 8 `ReaderGap` obstruction by binding `claim.messages` directly to `messages D layout ⟨bodies t r.script, r.leaves, r.w⟩` (`P9/Bound.lean:28-32`), where `bodies t b j n` extracts the payload bytes directly from `input t (b j n).pos` (`P9/History.lean:34-35`). In each semantic sumcheck round (`d = 26`) and final quadratic round (`d = 1`), `IOP.Sequential.restore` (`P9/Rounds.lean:11-39`) reconstructs the omitted linear coefficient uniquely as `b - q(0) - q(1)` (`uniqueLinear`), and in each cubic fold round (`P9/Packet.lean:16-19`, `P9/Absorption.lean:45-58`), `foldRound` reconstructs the omitted fourth coefficient uniquely as `b/4 - c_0` (`uniqueFourth`). Defining `aux` internally via `guide` on the prefix packet `inspect` (`P9/Registration.lean:55-56`), `agreement` (`P9/Agreement.lean:52-68`) proves prefix equality at every active absorption under `Read e D packing t c` and `ordered t c.script`, `registration` (`P9/Registration.lean:62-76`) proves `Tables`, and `restore` (`P9/Bound.lean:54-66`) feeds `transportWin` directly.

### 1.2 Verification of `Sequential.parseProof` against V2's real 65,372-byte wire format

I checked every offset, frame tag, length, canonicality test, absorption key, squeeze suffix, advance suffix, reseed key, and opening preimage in `P9/Wire.lean`, `P9/Absorption.lean`, `P9/Binding.lean`, and `P5/Grammar.lean` against [PROOF128.md](PROOF128.md) (`lines 75-95, 129`) and the V2 verifier overlays (`bincu_gaff.py:275-445, 892-1007, 1117-1290, 1618-1635, 1720-1785`, `bincu_opt6_transcript_slices.py:102-241`, and `domain2_scale.py:121-228`):

| Wire component | Lean definition (`P9/Wire.lean`, `P5/Grammar.lean`) | V2 Rust overlay (`bincu_gaff.py`, `domain2_scale.py`, `opt6`) | Match |
|---|---|---|---|
| Total length and magic | `x.length = 65372`, `"ASPIS5BG" ++ [2] ++ [0; 7]` (`Wire.lean:37-38`) | `PROOF_BYTES = 65372`, `MAGIC = b"ASPIS5BG"`, `Variant::S2.tag() = 2`, 7 zero bytes (`bincu_gaff.py:282, 386-395`, `domain2_scale.py:126-127, 178-179`) | Exact |
| Initial absorption | `header ++ pubBytes (2037 B) ++ slice x 16 32` (`Wire.lean:105-108`, `Grammar.lean:7-9`: 65-byte domain + `[0, 245, 7, 0, 0]`) | `r1_wire::DOMAIN ∥ "v2-f5h-a2t-gaff-b21-q21" ∥ [0] ∥ LE32(2037) ∥ public_bytes ∥ c1_root` (`bincu_gaff.py:1127-1134`, `domain2_scale.py:128`) | Exact |
| 41 absorbed frames | `rows = 0..27 ++ 30..35 ++ 49..55` (`Wire.lean:102`, length `41`); `recordOffset` gives `c2_root` at `73`, `mask_sum` at `165`, round 0 at `190`, OOD at `8040`, inactive at `9840`, round0 at `9880`, folded_root+round1 at `10120`, final at `10392`, certificate at `64472` (`Wire.lean:11-23, 42-46`) | Semantic rows `0..27` with 5-byte `[tag, LE32(n)]` headers (`bincu_gaff.py:345-368, 1139-1188`); opening rows `30..35` and final rows `49..55` with `[0, 0xa0+r, LE32(n), payload]` (`bincu_gaff.py:905-912, 1263-1275, 1625-1632, 1739`) | Exact |
| Squeezes, advances, and reseed | Rows `0..26, 31, 35, 49..55`: `[1]` then `[2]`; row `27`: `[1, i, n]` (`n ≤ stops.outside i`), `[2, c0, c1, c2]`, then `reseed ++ next`; row `30`: `[1, 1..29, 0..1]` then `[2]`; rows `32, 33`: `[1, 0..1]` then `[2]`; row `34`: `stops.scan + 1` iterations of `[1]`/`[2]` (`Wire.lean:60-79`) | `read_state_f5`, `sample_ood_f_simul`, `TranscriptF5::new` (`"UNPROVED:V2:F5G:PRIVATE-SALTED:P3" ∥ [2]`), `sample_affine_g`, `scalar_g`, `queries` (`bincu_gaff.py:893-1007`, `opt6:103-241`) | Exact |
| Canonical word checks | All frames `r ≠ 4` (`r = 33` skips 32-byte `folded_root`), plus `C1+C2` (672 B) and `folded` (160 B) per opening (`Wire.lean:25-40`) | `canonical_scan_f5`, `decode_f_slice`, `wide_round_f5`, `final_rounds_g` (`bincu_gaff.py:398-445, 1010-1064, 1627-1628`) | Exact on parsed fields |
| Opening preimages | 21 records at `12952 + 928*j`; `[0x10, 0x71] ∥ C1(512) ∥ salt(32)`, `[0x10, 0xf1] ∥ C2(160) ∥ salt(32)`, `[0x10, 0x72] ∥ fold(160) ∥ salt(32)` up to a permutation `order : Fin 21 ≃ Fin 21` (`Wire.lean:127-136`) | `OPENING_BYTES = 928`, `batch_leaf_f5` (`bincu_gaff.py:302-309, 1755-1785`) | Exact |

Two regions of the 65,372-byte wire format are not yet parsed by `parseProof`: the 32,032-byte Merkle node area (`32,440..64,472`, including zero-padding checks on unused sibling slots) and the 420-byte geometry-hint area (`64,952..65,372`, including canonical M31 checks on the five inverse hints per query). In addition, `wireFailure` quantifies existentially over `pubBytes : Bytes` of length `2,037` without linking `pubBytes` to `p : Payment.Public`.

### 1.3 Status of the strict draw tests (`Read`) and ordered producer-path check (`ordered`)

Two structural observations govern what remains in F5.

First, inspect `Sequential.byteOracle`'s proof (`P9/Wire.lean:147-155`): `wireFailure` retains `readsProof e D layout packing z a` (which is `Read e D packing z c ∧ ordered z a.script`, `P9/Bound.lean:36`) as an explicit conjunct alongside `parseProof ≠ none`, `openedBytes`, and the `claims` equalities, and `byteOracle` proves `wireFailure → failure` simply by discarding `parseProof`, `openedBytes`, and the `claims` equalities. Thus `parseProof ≠ none` does not yet imply `Read` or `ordered` in Lean.

Second, mathematically, neither `Read` nor `ordered` is an extra cryptographic assumption. On any collision-free and target-hit-free byte-oracle trace (that is, outside the bad event `J(Q)` already paid for inside `byteOracle`), every accepting sequential verifier execution, whether produced by an honest prover or an arbitrary adaptive adversary, satisfies both `Read` and `ordered`:

1. Every transcript absorption in an accepting verifier run has a unique first producer (`producerAt`) in the trace, and tracing `previousState` backwards deterministically follows the unique linear chain through all 41 frames, advances, and reseed back to `.ask .copy 0` (`header ++ pubBytes ++ c1_root`), with chain length at most `89 < 246`.
2. Because no target hit occurred, every absorption state was produced before any squeeze or advance referencing it. I verified `locate` and `back` in `P5/Reserve.lean:18-48`: `back` walks rows `0..3` to `.ask .copy 0` and rows `5..14` to row `5` (`.ask .equality 0`), and `locate` with `fuel = 8` (`P6/Route.lean:41`) walks up to 7 `[2]`-advances back to row `34`, covering all 8 scan blocks `0..7`. Hence `assignment` routes every verifier squeeze to its exact absorption producer `(b i k).pos`.
3. For fixed-count draws (`.copy`, `.theta`, `.equality`, `.mu`, `.eta`, `.masked j`, `.affineBatch`, `.kappa`, `.fold₀`, `.fold₁`, `.residual`, `.finalBatch`, `.finalRounds j`), every block of the group is queried and constrained by `agrees`. For early-stopping draws (`.ood` stopping at first `∉ M` per stream, `.queries` stopping once 21 distinct 21-bit indices are collected, including the extra scan iteration when completion lands on word 7 of a block as in `bincu_opt6_transcript_slices.py:205-235`), every completion of the unread suffix yields the identical `sample i x = some w`, satisfying `draw` (`P7/Reader.lean:18-24`).
4. Walking the unique producer chain backwards from `(b i k).pos` encounters every earlier active stage `(j, n)` with `prior i k j n` once at `(b j n).pos`, satisfying `ordered` (`P9/History.lean:27-29`).

Consequently, `Read` and `ordered` are consequences of accepting sequential verification outside `J(Q)`. What remains is an unproved Lean theorem deriving `∃ a stops, parseProof ≠ none ∧ Read ∧ ordered ∧ opened ∧ Accept` from an independent sequential verifier execution on a clean trace, together with binding `pubBytes` to `p` and decoding the Merkle node and hint areas.

---

## 2. Key question (privacy): `Split.incompatible` vs V2's real retry-key derivation

### 2.1 Diagnosis of `Split.incompatible`: purely a Lean allocation artefact

`Schedule.incompatible` (`P9/Split.lean:32-44`) proves that for any `Circuit` whose underlying program is `Schedule.program` and whose split equivalence is `Schedule.alloc`, the type `Wiring c z` is empty for every `z : Observer.Draw`.

Inspecting `P5/Session.lean:46-70`, `P8/Observer.lean:15-49`, `P8/Allocation.lean:10-12`, `P9/Allocation.lean:52-69`, and `P9/Split.lean:11-44` shows that this obstruction is **purely a modelling artefact of how Pass 8 and Pass 9 partitioned the tape**, not a privacy weakness of V2's prover:

1. In `P5/Session.lean:46-69`, `Circuit` splits the `151,520,064` words into `B × Labels n U`, fixes `b : B` first, and requires `Wiring c b` to assign every active oracle call `i` a protecting coordinate `pin i : Fin n` on the remaining `Labels` side such that `field i k = x (pin i)` (`protects`).
2. Pass 8 defined `Observer.Draw = Bundle × High` with `Sample = PrivateDraws.Row × Expansion × Trial.Pool` (`P8/Observer.lean:15-16`, `P8/Allocation.lean:11`), placing all 80 words of `Fin 8 × Fin 10` (`PrivateDraws.Row`) on the fixed `B = Draw` side. Yet `Observer.observe` (`P8/Observer.lean:30-48`) reads only the three zero-check words `a.1 1 = 0`, `a.1 2 = 0`, `a.1 3 = 0` (nonce, entropy, secret) and never inspects the master seed `a.1 0` or words `4..9` at all.
3. Because `Schedule.alloc` maps the master seed slot `prior (old 0)` to `((alloc x).1.1 0).1 0` inside `Draw` (`P9/Allocation.lean:56-57`), fixing `z : Draw` freezes the attempt-1 retry input `"UNPROVED:V2:F5W24:RETRY" ∥ master_seed ∥ [1]` identically for all `x : Labels remainingSlots radix` (`fixedRetry`, `P9/Split.lean:23-30`). Applying `Wiring.protects` to the constant assignments `x ≡ 0` and `x ≡ 1` forces `0 = 1`.
4. The identical split defect affects every downstream key protected by a word in `PrivateDraws.Row` (all 7 retry seeds, all 24 nonce/entropy/secret calls, precommit, binding, the `0x7d`/`0x7e`/`0x7f` seeds, legacy/source seeds, tree seeds, and all `24 · 2²¹` leaf-salt derivations).
5. By contrast, `Schedule.full`, `Schedule.wiring`, and `Schedule.afterQueries` (`P9/Session.lean:30-62`, `P9/Visible.lean:11-31`) already construct a valid `Wiring` and prove the post-query cache comparison for the **exact same 151,520,064-slot `Schedule.program`** when all 80 derivation words, 16 tag words, and 40 seed words remain on the `Labels` side (`split = (Equiv.punitProd AllWords).symm`). In [Referee/P9Probe.lean](lean/Referee/P9Probe.lean#L397-L412), `privacy_session_vs_split_incompatible_probe` proves both facts side by side on the same program instance.

Fixing this in Lean requires separating the private seed hierarchy from the observer's fixed draw side (for example, keeping all private seeds on the `Labels` side and performing the oracle-to-independent-tape replacement before the algebraic simulation, matching the hybrid order in `ZK128.md:171-183`).

### 2.2 Real V2 prover retry-key derivation and what an observer can learn

I verified the real V2 prover implementation across `v2_zkfix_seed.py:114-163, 288-360`, `v2_zkfix_reject.py:94-220`, `f5h_privacy.py:365-399`, `bincu_gaff.py:282-328, 386-395`, and `ZK128.md:11, 141-153, 224`:

- **Retry-key derivation:** On every production call, `prove_f5w24_with_ranks` / `prove_f5w24` (`v2_zkfix_seed.py:144-163`) samples a fresh 32-byte `master_seed` from `getrandom::fill` (backed by `crypto.getRandomValues` on `wasm32`, copied via a non-shared temporary buffer that is zeroed in `finally`, `v2_zkfix_seed.py:316-339`). Inside `prove_f5w24_with_master_seed` (`v2_zkfix_seed.py:127-138`), attempt `0` uses `seed = *master_seed`, and attempt `i ∈ {1, …, 7}` uses `seed = SHA256("UNPROVED:V2:F5W24:RETRY" ∥ master_seed ∥ [i])`. Each attempt then hashes `seed` with three domain-separated fixture tags (`nonce`, `entropy`, `secret`), derives `pre` and `binding`, derives the three tagged seeds `0x7e` (trace noise), `0x7f` (private `F` columns using two-try rejection sampling below `U - R` in `v2_zkfix_reject.py:135-147`), and `0x7d` (leaf salts), derives the three tree seeds `k_t` (`0x71`, `0xf1`, `0x72`), and hashes `H(k_t ∥ LE32(u))` for leaf salts. Deterministic test seeding is compile-time gated off on `wasm32`, `solana`, and non-`prover` targets (`v2_zkfix_seed.py:61-68, 170-198`).
- **Can an observer of published proofs learn anything about the retry key?** No, beyond guessing a uniform 256-bit preimage against the random oracle (probability at most `O(B₀(Q + 1)/2²⁵⁶)`). None of `master_seed`, any `seed_i`, `nonce`, `entropy`, `secret`, `pre`, `binding`, `0x7d`/`0x7e`/`0x7f`, or any tree seed `k_t` is ever written into the 65,372-byte proof. The only per-leaf randomness transmitted on the wire consists of the `21 × 3 = 63` opened 32-byte leaf salts `H(k_t ∥ LE32(u))`, each separated from `master_seed` by a chain of five domain-separated SHA-256 calls through hidden 256-bit seeds.
- **Can an observer of published proofs learn anything about the attempt index?** From the 65,372-byte wire proof alone, no. The wire format (`bincu_gaff.py:282-328, 386-395`, `PROOF128.md:95`, `ZK128.md:11`) contains no attempt-index field. Because `master_seed` is fresh and `P8/SeedLaw.lean:75-87` proves that all 8 attempt seeds are within `(56 + 80(a + 1))/2²⁵⁶` of independent uniform 256-bit strings, every passing attempt `i ∈ {0, …, 7}` induces the identical conditional distribution on published proofs. Two operational boundaries remain worth recording explicitly: `prove_f5w24_with_ranks` returns `attempt : u8` in its local Rust return tuple (`v2_zkfix_seed.py:149`, and `speed_wasm_lib.rs:34, 168, 244` stores `LAST_ATTEMPT` locally in WASM memory, while `prove_f5w24` strips it), and local execution timing (proportional to `attempt + 1`) is outside the random-oracle model (`ZK128.md:11`). Even if an observer is given the attempt index explicitly (as in `ZK128.md:11`), the retry predicate depends only on public challenges and rare field-sampling rejections, not on the witness, and still discloses nothing about the retry key.

---

## 3. Audit of F9: rank upper bounds, concrete node, predictions, and remaining witnesses

### 3.1 Proved upper bounds, circle node, and prediction laws

Pass 9 genuinely proves all three rank upper bounds unconditionally for every `p : Points` (`P9/Channels.lean`, `P9/Folds.lean`, `P9/Projection.lean`, `P9/Upper.lean`, `P9/Minors.lean`):

- **Unrestricted rank `≤ 209` (`Dependence.unrestrictedUpper`, `P9/Upper.lean:39-42`):** Across the 254 rows of `unrestricted p` over `G`, `Channels.lean` proves 42 linear identities (`firstLine` and `secondLine` for each `q : Fin 21`), and `Folds.lean` proves 3 fold identities (`firstBoundary`, `secondBoundary`, `finalEvaluation`). `Projection.lean` retains 209 coordinates (8 weights, 63 non-constant original channels, 64 final entries, 63 non-constant folded channels, 6 coefficients of `C`, and 5 coefficients of `E`, choosing `E 1` when `p.beta = 0` and `E 0` when `p.beta ≠ 0` so no division by `p.beta` occurs) and proves injectivity of `project : U p →ₗ[G] (Fin 209 → G)`. Hence `(unrestricted p).rank ≤ 209` unconditionally.
- **Helper rank `≤ 209` (`Dependence.helperUpper`, `P9/Minors.lean:11-14`):** Immediate from restricting columns of `unrestricted p` to the 817 inactive columns.
- **Mask-projection rank `≤ 91` (`Dependence.maskUpper`, `P9/Minors.lean:16-37`):** Row 4 (`T(D)`) vanishes on all 744 spare columns (`zeroWeight`), so projecting `Fin 92 → F` onto the other 91 coordinates is injective on `range (maskW p).mulVecLin`.
- **Exact rank equality conditional on minors (`Dependence.exactRanks`, `P9/Minors.lean:49-53`):** Given `Minor (traceMatrix p) 119`, `Minor (helperMatrix p) 209`, and `Minor (maskW p) 91`, Lean proves `(traceMatrix p).rank = 119 ∧ (helperMatrix p).rank = 209 ∧ (maskW p).rank = 91`, and `Dependence.interval` (`P9/Upper.lean:44-48`) yields `509 ≤ finrank F (range (blocks p).spare)`, `(jointMatrix p).rank ≤ 510`, and `(blocks p).Pass`.
- **Concrete circle-line node (`P9/Node.lean`, `P9/Order.lean`, `P9/Nodes.lean`):** Defines `Domain.node i = 2 · (factored (line i)).1² - 1` with `g = (2, 1268011823)`, proves `unit g`, equivalence with `power (2 * (128 + 512 * rev 21 u))`, exact order `2^31` via 30 verified squaring steps (`power (2^30) = (-1, 0)` and `power (2^31) = (1, 0)`), and global injectivity `Domain.injective` on all `2,097,152` lines.
- **Three prediction laws (`P9/Circles.lean` through `P9/Fibre.lean`):** Proves `Sampling.predict18` (`18` extension values at bound `c = accepted`), `Sampling.predict65` (`65` base coordinates across 13 `F` draws at bound `(af)^10 (cf)^3 / p`), and `Lines.predict21` (`21` line nodes in reverse order of first occurrence at bound `1 / (2,097,152 - 20)`). `Trial.fromPolynomials` (`P9/Publication.lean:31-89`) then constructs all four screens and chains via `Lines.rootCost` and `Lines.varying`, yielding one-attempt publication probability `> 9,387,089 / 10,000,000` (exact recomputed value `0.938708913936`) and eight-attempt failure probability `< 1,992 / 10^13` (exact recomputed value `1.991491862384 × 10^-10`).

### 3.2 What remains in F9

All four polynomial witnesses and all three concrete nonzero minors remain unproved hypotheses of `Trial.fromPolynomials` (`P9/Publication.lean:31-37`):

1. `trace : MvPolynomial (Fin 65) M` with `trace ≠ 0` and `totalDegree ≤ 15,870`, linked to `Minor (traceMatrix p) 119`.
2. `helper : MvPolynomial (Fin 18) F` with `helper ≠ 0` and `totalDegree ≤ 47,770`, linked to `Minor (helperMatrix p) 209`.
3. `mask : MvPolynomial (Fin 18) F` with `mask ≠ 0` and `totalDegree ≤ 70,386`, linked to `Minor (maskW p) 91`.
4. Per-fibre line polynomials `f : MvPolynomial (Fin 21) M` (for every `y : Lines.Other`) with `f ≠ 0`, `totalDegree ≤ 128,520`, and `∀ v, residual ... (apart.symm (v, y)) → eval (Lines.values v) f = 0`.

Closing `fromPolynomials` still requires clearing denominators in the rational circle and fold entries, certifying nonzero determinants of sizes `119 × 119`, `209 × 209`, and `91 × 91`, proving their total-degree bounds, bridging reverse-first-occurrence `Lines.values` (`P9/Sequence.lean:68`) to sorted `pointsOf.node` (`P7/Points.lean:67`) by row permutation, and proving the vanishing implication `cert`.

---

## 4. Audit of Campaign privacy and `Campaign.Stopped.repeated`

### 4.1 Full statement and exact arithmetic recomputation

`Campaign.Stopped.repeated` (`P9/Repeated.lean:59-65`) states:

```lean
theorem repeated [Fintype S] (plan : Plan S I View) (n q k p : ℕ) (start : PMF S)
    (calls : ∀ i x, Pair S (reads n q k p) (plan.real i x) (plan.sim i x)) :
    Close (start.bind (Campaign.run plan plan.real n 0))
      (start.bind (Campaign.run plan plan.sim n 0))
      (bound n q k p radix orderF)
```

Each transition pair `(plan.real i x, plan.sim i x)` is witnessed by `Pair.payment` (`P9/Repeated.lean:19-33`), which supplies a history `h : History Bytes radix a` with `budget : a ≤ Q` and compares `experiment (Schedule.runView (observe ...) view pub b frames h)` against the simulated stopped payment paired with an independent uniform `ForestTape` passed to `view : ForestTape → Z → PMF S`.

Let `p = 2^31 - 1`, `f = p^5 = 45,671,926,060,252,476,630,107,084,286,792,841,360,213,803,007`, `U = 2^256`, `r = U mod f = 381,116,250,383,543,610,507,298,442,165,971,595,567,872`, and `a = ⌈U/f⌉ / U = 2,535,301,206,359,416,914,826,800,145,153 / 2^256`. Then:

- `Q = reads n q k p₀ = q + 1369 · k + 2^28 · (p₀ + (n - 1))` (with truncated natural subtraction `n - 1 = max(0, n - 1)`).
- `L` is the per-proof stopped non-oracle privacy floor (`samplingCost + 8 · 272 · a`, `P9/Joint.lean:46`, `P8/Crossings.lean:22-24`):

$$L = 8\Bigl(\frac{3}{2^{256}} + \frac{29595}{2^{496}}\Bigr) + 24576\Bigl(\frac{r}{2^{256}}\Bigr)^2 + 2176 a.$$

Recomputing each component of `L` in exact rational arithmetic (`fractions.Fraction`):
- `8 · (3/2^256 + 29595/2^496) = 2.072680 × 10^-76` (`-log₂ = 251.415037`, zero-check aborts plus legacy/trace rejection-block truncation).
- `24576 · (r/2^256)^2 = 2.662370 × 10^-67` (`-log₂ = 221.156471`, `8 × 3072` two-try `F`-rejection failures).
- `2176 · a = 4.764415 × 10^-44` (`-log₂ = 143.912537`, `8 × 272 · a` per-attempt basis and `η`-pencil exceptional events).
- Total `L = 4.764414789797 × 10^-44` (`-log₂ L = 143.912537`), dominated by `2176 a`.

The proved bound `bound n q k p₀ U f = min{1, n · ((2^56 + 2^29(Q + 1))/2^256 + L)}` matches `Campaign.exactFormula` (`P8/Crossings.lean:20-33`) identically, with exact recomputed crossings:

| `q` | `n` | `k, p₀` | Exact `bound` (`2^28` cap) | `-log₂` (`2^28` cap) | `-log₂` (`2B`, `B = 151,520,064`) | `-log₂` (`1B` stopped) |
|---:|---:|---:|---:|---:|---:|---:|
| `2^96` | `1` | `0, 0` | `3.673896287799 × 10^-40` | `130.999813` | `131.824735` | `132.824404` |
| `2^96` | `7` | `0, 0` | `2.571727401459 × 10^-39` | `128.192458` | `129.017380` | `130.017049` |
| `2^96` | `8` | `0, 0` | `2.939117030239 × 10^-39` | `127.999813` | `128.824735` | `129.824404` |
| `2^96` | `14` | `0, 0` | `5.143454802919 × 10^-39` | `127.192458` | `128.017380` | `129.017049` |
| `2^96` | `15` | `0, 0` | `5.510844431699 × 10^-39` | `127.092922` | `127.917844` | `128.917513` |
| `2^96` | `28` | `0, 0` | `1.028690960584 × 10^-38` | `126.192458` | `127.017380` | `128.017049` |
| `2^96` | `29` | `0, 0` | `1.065429923462 × 10^-38` | `126.141832` | `126.966754` | `127.966423` |
| `0` | `61,680` | `0, 0` | `2.938691042352 × 10^-39` | `128.000022` | `128.000022` | `128.000022` |
| `0` | `61,681` | `0, 0` | `2.938738686500 × 10^-39` | `127.999999` | `127.999999` | `127.999999` |

### 4.2 Is the `2^28` per-proof term right for the `151,520,064`-slot program?

Yes as a valid conservative upper bound, with two important qualifications:

1. **Exact slot accounting (`P9/Schedule.lean:53-54`):** The causal program `Schedule.program` has `m = 80 + 16 + 24 · (3 · 2^21 - 1) = 150,995,016` seed/tag/tree slots, plus `40` extra seed slots (`8 × 5`), `522,672` expander block slots (`8 × (2 · 21,345 + 2 · 8,250 + 2 · 3,072)`), `1,960` transcript slots (`8 × 245`), and `376` unused padding slots (`8 × 47`), giving `internal = 151,520,064` slots (at most `151,519,687` active calls plus `1` prefetched public-digest lookup = `151,519,688` SHA-256 calls, and even adding `1,369` verifier replay reads yields `151,521,057`). Since `151,521,057 < 268,435,456 = 2^28` (`internal / 2^28 = 0.564456`), `2^28` safely upper-bounds both the per-proof history growth inside `Q` and `Schedule.cost a = B(B + a + 1)/U ≤ (2^56 + 2^29(Q + 1))/U` (`Stopped.budget`, `P9/Repeated.lean:37-50`). Using exact `B = 151,520,064` would relax the `q = 2^96` crossing from `n = 7` vs `8` to `n = 14` vs `15` (with `2B(Q + 1)`) or `n = 28` vs `29` (with `1B(Q + 1)`), while leaving `q = 0` unchanged at `61,680` vs `61,681`.
2. **Semantic scope of `Schedule.program` and `Campaign.Stopped.repeated`:** Three real modelling gaps remain open:
   - `Schedule.program` computes all 24 trees before the remaining seeds, expanders, and transcript, taking all leaf payloads `b : Payload`, proof bytes, derived claims, and stopping counters `f : Fin 8 → Frames` as pre-supplied inputs rather than generating them online from earlier oracle answers.
   - `Campaign.Stopped.repeated` passes only `(ForestTape, Z)` into the next state `S`; it does not thread the prover's private oracle cache across calls or allow post-call adaptive oracle queries `q` against the shared cache, and `budget : a ≤ Q` is an explicit premise on each supplied history rather than proved from prior state transitions.
   - `Session.afterQueries` (`P9/Session.lean:53-62`) proves a post-query cache comparison only on the `Unit` observer split (exposing all expander, tree, and transcript answers), so it cannot yet be composed with the stopped payment simulator `Campaign.jointView` to instantiate `Campaign.many`.

---

## 5. Before-and-after comparison and joint satisfiability probes

### 5.1 Before-and-after comparison of Pass 9 claimed discharges

| Area | Before (Pass 8) | After (Pass 9) | Independent referee assessment |
|---|---|---|---|
| **F5: byte-oracle registration and sequential wire reader** (`P9/Rounds`..`Binding`) | `Strict.paymentBound` (`P7/Transfer.lean:82-94`) required external `parseMessages`, `aux`, and universal `registration`; `ReaderGap.lean` showed `aux` was unconstrained at `.masked`. | `Sequential.paymentBound` and `Sequential.byteOracle` (`P9/Bound.lean`, `P9/Wire.lean`) remove `registration`, `parseMessages`, and `aux`; `parseProof` checks the 65,372-byte / 41-frame layout and `boundBody`/`claimBytes` bind payloads to frame bytes. | **Genuine discharge of `registration` in `Sequential.byteOracle`; wire layout matches V2 on all 41 frames.** Derivation of `Read ∧ ordered` from an accepting verifier run, `pubBytes`-to-`p` binding, Merkle/hint parsing, concrete `Geometry`/`Codes`, Lean 4.36 BCH+25 unification, spend semantics, and `J(2^128) > 1` remain open. |
| **F9: rank upper bounds, circle node, predictions, `fromPolynomials`** (`P9/Channels`..`Publication`) | `(unrestricted p).rank ≤ 209`, `(helperMatrix p).rank ≤ 209`, `(maskW p).rank ≤ 91`, `node : Line₁ → M`, all four `Screen`s/`Chain`s, and `Predict` for 18, 65, and 21 variables were open hypotheses of `Trial.fromRanks`. | `unrestrictedUpper` (`≤ 209`), `helperUpper` (`≤ 209`), `maskUpper` (`≤ 91`), `exactRanks`, concrete injective `Domain.node` (order `2^31`), `predict18`, `predict65`, `predict21`, and `Trial.fromPolynomials` proved. | **Genuine closure of all three upper bounds, circle node, and all three prediction laws.** The four concrete polynomial witnesses, denominator clearing, sorted-vs-reverse-order permutation bridge, and concrete nonzero minors `119`, `209`, and `91` remain open. |
| **F8 / Schedule: 151,520,064-slot causal program and `jointView`** (`P9/Tagged`..`Joint`) | `Derivation` omitted `0x7e`/`0x7f`; `cachedStopped` ignored the 24 derived tree seeds; 525,144 non-tree sites lacked byte keys and domain separation; `seedComparison` was disconnected from `paymentContext`. | `0x7e`/`0x7f` tags, 24 derived-seed trees, 40 extra seeds, 522,672 expander blocks, and 1,960 transcript calls unified in causal `Schedule.program` (`151,520,064` slots) with proved `distinctKeys`, explicit `alloc`, `paymentForest`, and `Campaign.jointView`. | **Genuine closure of unified 151,520,064-slot causality, domain separation, and stopped joint-view bound.** Leaf payloads, proof bytes, claims, and stopping counters remain pre-supplied inputs rather than generated online. |
| **Privacy split, post-query session, and repeated campaign** (`P9/Visible`..`Repeated`) | `paymentContext` (`P8/Context.lean`) left `pg`, query-aligned `alloc`, `Wiring`, `session`, and `Campaign.many` uninstantiated. | `Session.afterQueries` proves `Wiring` on `Schedule.full` (`Unit` split); `Split.incompatible` proves `IsEmpty (Wiring c z)` for `split = alloc`; `Campaign.Stopped.repeated` composes adaptive stopped calls under `Pair`. | **`Split.incompatible` is a Lean modelling artefact (`PrivateDraws.Row` on `Draw` side), not a real V2 prover flaw.** `Campaign.Stopped.repeated` genuinely composes stopped calls, but omits the shared private cache across calls and takes `a ≤ Q` as a premise; `Campaign.many` remains uninstantiated. |
| **F6 & ArkLib BCH+25** | F6 metering/computability open; `BCH25_Theorem_4_6` discharged in Lean 4.36 only. | Unchanged in Pass 9. | **Unchanged; all F6 and Lean 4.32/4.36 toolchain-split gaps remain open.** |

### 5.2 Joint satisfiability probes (`Referee/P9Probe.lean`)

To verify that every new Pass 9 theorem and structure is jointly satisfiable and non-degenerate over `(M, F, G)`, `probeGeometry`, `probeCodes`, and concrete `Public`/`Payload`/`History`/`Plan` instances, I wrote 10 probes in [docs/v2-128/lean/Referee/P9Probe.lean](lean/Referee/P9Probe.lean):

- `f5_sequential_offsets_and_round_restore_probe` (`L150-L176`): `Sequential.offsets`, `rows.length = 41`, `uniqueLinear`, `uniqueFourth`, `Sequential.folds`, and `Sequential.semantic`.
- `f5_parseProof_allFrames_and_claimBytes_probe` (`L179-L188`): `Sequential.claimBytes` and `Sequential.boundBody` at rows `16`, `34`, and `49`.
- `f5_byteOracle_no_registration_probe` (`L192-L204`): joint `Sequential.paymentBound` and `Sequential.byteOracle` over `probeGeometry` and `probeCodes` with no registration premise.
- `f9_rank_upper_bounds_both_beta_probe` (`L251-L276`): `unrestrictedUpper`, `helperUpper`, `maskUpper`, `exactRanks`, and `interval` on both `p.beta = 0` and `p.beta = 1`.
- `f9_circle_node_order_and_injective_probe` (`L281-L293`): `Domain.generator`, `Domain.half`, `Domain.full`, `Domain.injective`, and explicit distinctness of two `Domain.node` images.
- `f9_three_predictions_and_fromPolynomials_probe` (`L298-L320`): joint `predict18`, `predict65`, `predict21`, and `Trial.fromPolynomials` on nonzero constant witnesses conditional on `cert`.
- `f8_extended_forest_and_paymentForest_probe` (`L330-L353`): `Extended.extraLength` (`138`) and `Campaign.paymentForest` on a concrete length-2 history.
- `f8_schedule_program_distinct_and_jointView_probe` (`L358-L382`): `Schedule.counts` (`150,995,016` / `525,144` / `151,520,064`), `Schedule.distinctKeys`, and `Campaign.jointView`.
- `privacy_session_vs_split_incompatible_probe` (`L397-L412`): simultaneous witness on the same 151,520,064-slot `Schedule.program` that `Schedule.full` satisfies `Wiring` and `afterQueries` (`q = 5`) while `c.split = Schedule.alloc` has `IsEmpty (Wiring c z)`.
- `campaign_stopped_repeated_probe` (`L417-L449`): concrete 2-state adaptive `Plan` over `Bool` instantiating `Campaign.Stopped.repeated` for `n = 7, q = 2^96, k = 0, p = 0` with `< dy 128`.

All 10 probes compiled with exit `0`, zero warnings, zero swaps, and strictly `[propext, Classical.choice, Quot.sound]`.

---

## 6. Independent compile receipts

I compiled all 229 targets from `docs/v2-128/lean/P9-dependencies.tsv` and `docs/v2-128/lean/P9-receipts.tsv` in topological dependency order into a fresh `.olean` cache, followed by `Sound/FreshCampaign.lean`, `Referee/SoundGeometry.lean`, and `Referee/P9Probe.lean`, one file at a time under Lean 4.32.0 from `AspisFormal` using `/usr/bin/time -l lake env lean -M6144 -j1 --root=<lean-dir> -o <cache>/<mod>.olean <abs-file>` at base commit `4a5832c8011` (`v2-128-lean-ref7`). Every target exited `0` with `0` swaps and standard axioms only. Independently parsing the full `#print axioms` output of `P9/Audit.lean` confirmed all `254` declarations (`242` with `[Classical.choice, Quot.sound, propext]`, `8` with `[Quot.sound, propext]`, `3` with `[propext]`, `1` with no axioms, and `0` nonstandard axioms).

- **All 229 Pass 9 + dependency targets:** `229/229` exit `0`, `0` swaps, sum of wall times `654.12 s`, highest peak RSS `3,838,722,048` bytes (`3.58 GiB` on `P6/Noise.lean`).
- **All 55 new `P9/*.lean` targets:** `55/55` exit `0`, `0` swaps, sum of wall times `166.40 s`, highest peak RSS `3,098,673,152` bytes (`2.89 GiB` on `P9/Frames.lean`).
- **Referee support and probes (`Sound/FreshCampaign`, `Referee/SoundGeometry`, `Referee/P9Probe`):** `3/3` exit `0`, `0` swaps, highest peak RSS `3,073,441,792` bytes (`2.86 GiB`).

Selected key targets from this independent run:

| Target | Exit | Wall (s) | Peak RSS (bytes) | Swaps | `#print axioms` (union) |
|---|---:|---:|---:|---:|---|
| `docs/v2-128/lean/P9/Rounds.lean` | `0` | `1.88` | `1,807,302,656` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Packet.lean` | `0` | `2.42` | `2,777,251,840` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/History.lean` | `0` | `3.40` | `3,054,403,584` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Agreement.lean` | `0` | `3.02` | `3,032,940,544` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Guide.lean` | `0` | `4.55` | `3,073,998,848` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Registration.lean` | `0` | `3.14` | `3,043,934,208` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Bound.lean` | `0` | `3.23` | `3,045,900,288` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Wire.lean` | `0` | `2.71` | `3,038,167,040` | `0` | `(none), Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Absorption.lean` | `0` | `2.64` | `3,031,875,584` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Binding.lean` | `0` | `2.51` | `3,036,135,424` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Channels.lean` | `0` | `3.44` | `3,060,105,216` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Folds.lean` | `0` | `6.69` | `3,060,908,032` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Projection.lean` | `0` | `4.94` | `3,064,823,808` | `0` | `Classical.choice, Quot.sound, propext` (via `P9/Audit.lean`) |
| `docs/v2-128/lean/P9/Upper.lean` | `0` | `2.90` | `3,034,988,544` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Minors.lean` | `0` | `2.63` | `3,032,481,792` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Node.lean` | `0` | `2.67` | `3,048,865,792` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Order.lean` | `0` | `2.65` | `3,029,942,272` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Nodes.lean` | `0` | `2.78` | `3,032,219,648` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Predict.lean` | `0` | `2.52` | `3,033,628,672` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Trace.lean` | `0` | `2.65` | `3,044,458,496` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Lines.lean` | `0` | `2.57` | `3,030,253,568` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Publication.lean` | `0` | `3.31` | `3,066,986,496` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Payment.lean` | `0` | `2.76` | `3,044,261,888` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Program.lean` | `0` | `2.45` | `3,045,687,296` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Distinct.lean` | `0` | `3.15` | `3,082,764,288` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Allocation.lean` | `0` | `2.56` | `3,044,016,128` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Joint.lean` | `0` | `3.04` | `3,064,250,368` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Session.lean` | `0` | `2.45` | `3,050,389,504` | `0` | `Classical.choice, Quot.sound, propext` (via `P9/Audit.lean`) |
| `docs/v2-128/lean/P9/Split.lean` | `0` | `2.43` | `3,046,047,744` | `0` | `Classical.choice, Quot.sound, propext` (via `P9/Audit.lean`) |
| `docs/v2-128/lean/P9/Repeated.lean` | `0` | `2.64` | `3,056,304,128` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P9/Audit.lean` | `0` | `2.98` | `2,994,257,920` | `0` | `254/254` standard (`242`/`8`/`3`/`1`) |
| `docs/v2-128/lean/Sound/FreshCampaign.lean` | `0` | `2.53` | `1,804,746,752` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/Referee/SoundGeometry.lean` | `0` | `5.81` | `2,862,055,424` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/Referee/P9Probe.lean` | `0` | `2.83` | `3,073,441,792` | `0` | `Classical.choice, Quot.sound, propext` |

---

## 7. Classified findings and verdict

### 7.1 Findings summary

| ID | Classification | Scope | Citation | Finding |
|---|---|---|---|---|
| P9-F5a | **NOT AN ISSUE** | F5 (registration-free `Sequential.byteOracle` and 41-frame / 65,372-byte wire reader) | `P9/Wire.lean:11-155`, `P9/Rounds.lean:11-63`, `P9/Packet.lean:16-101`, `P9/Registration.lean:55-76`, `P9/Bound.lean:28-82`, `P9/Absorption.lean:27-73`, `P9/Binding.lean:35-54`, `bincu_gaff.py:275-445, 892-1290`, `bincu_opt6_transcript_slices.py:102-241`, `domain2_scale.py:121-228` | `Sequential.byteOracle` and `Sequential.paymentBound` have no registration premise; `parseProof` matches V2's 65,372-byte, 41-frame layout, absorption order, canonical checks, squeezes, reseed, and opening preimages. |
| P9-F5b | **CONFIRMED** | F5 (unproved derivation of `Read ∧ ordered` from verifier execution; unparsed Merkle/hint areas and `pubBytes` link) | `P9/Wire.lean:138-155`, `P9/Bound.lean:36-45`, `P9/History.lean:27-29`, `P7/Reader.lean:18-50`, `P5/Reserve.lean:18-48` | Mathematically, every accepting sequential verifier execution satisfies `Read ∧ ordered` outside `J(Q)` (so neither is an extra cryptographic assumption), but Lean does not yet prove that implication: `wireFailure` retains `readsProof` explicitly and `byteOracle` drops `parseProof`. Parsing the 32,032-byte Merkle node area and 420-byte geometry hints, linking `pubBytes` to `p`, concrete `Geometry`/`Codes`, Lean 4.36 BCH+25 unification, spend semantics, and `J(2^128) > 1` remain open. |
| P9-PRIVa | **NOT AN ISSUE** (real V2 prover) / **CONFIRMED** (Lean `Circuit.split = alloc` modelling defect) | Privacy (`Split.incompatible` vs real V2 retry-key derivation) | `P9/Split.lean:11-44`, `P9/Session.lean:30-62`, `P9/Allocation.lean:52-57`, `P8/Observer.lean:15-48`, `P5/Session.lean:46-69`, `v2_zkfix_seed.py:114-163, 316-339`, `v2_zkfix_reject.py:135-218`, `f5h_privacy.py:365-399`, `ZK128.md:11, 141-153, 224` | `Split.incompatible` is purely a modelling artefact of placing `PrivateDraws.Row` (including the master seed) on the fixed `Draw` side of `alloc`; `Schedule.full` wires the exact same 151,520,064-slot program when seeds stay on the `Labels` side. In the real V2 prover, `master_seed` comes from CSPRNG, retry keys are SHA-256 derived and never published, and the 65,372-byte wire proof carries no attempt index and has identical distribution across passing attempts. |
| P9-F9a | **NOT AN ISSUE** | F9 (unconditional rank upper bounds `209`/`209`/`91`, concrete circle node, three prediction laws, `fromPolynomials`) | `P9/Channels.lean:98-114`, `P9/Folds.lean:62-99`, `P9/Projection.lean:13-130`, `P9/Upper.lean:12-53`, `P9/Minors.lean:11-53`, `P9/Node.lean:57-80`, `P9/Order.lean:14-73`, `P9/Nodes.lean:45-71`, `P9/Predict.lean:71-78`, `P9/Trace.lean:82-86`, `P9/Lines.lean:12-44`, `P9/Publication.lean:31-89` | All three upper bounds (`unrestricted ≤ 209`, `helper ≤ 209`, `maskW ≤ 91`) are proved unconditionally (including `p.beta = 0`), `Domain.node` is proved injective of order `2^31`, and all three prediction laws and `fromPolynomials` (`> 0.9387089`, `< 1992/10^13`) are proved. |
| P9-F9b | **CONFIRMED** | F9 (four remaining polynomial witnesses and concrete nonzero minors `119`, `209`, `91`) | `P9/Publication.lean:20-37`, `P9/Sequence.lean:68-79`, `P7/Points.lean:64-67` | Concrete `trace` (`M`, 65 vars, deg `≤ 15,870`), `helper` (`F`, 18 vars, deg `≤ 47,770`), `mask` (`F`, 18 vars, deg `≤ 70,386`), and per-fibre `f` (`M`, 21 vars, deg `≤ 128,520`), together with denominator clearing, sorted-vs-reverse-order row-permutation bridge, and concrete nonzero minors `119`, `209`, and `91`, remain unproved. |
| P9-CAMPa | **NOT AN ISSUE** | F8 / Campaign (151,520,064-slot causal schedule, domain separation, `jointView`, `2^28` per-proof cap, `Stopped.repeated`) | `P9/Tagged.lean:8-66`, `P9/Schedule.lean:53-54`, `P9/Program.lean:10-61`, `P9/Distinct.lean:13-69`, `P9/Joint.lean:41-56`, `P9/Repeated.lean:19-65`, `P8/Crossings.lean:20-41` | All 151,520,064 slots (including `0x7e`/`0x7f` and 24 derived-seed trees) are causally scheduled and domain-separated; `2^28 = 268,435,456` is a valid conservative upper bound over `151,520,064 + 1` (and even `+ 1,369`); `Campaign.Stopped.repeated` matches `bound` and exact crossings (`n = 7` vs `8` at `q = 2^96`; `61,680` vs `61,681` at `q = 0`). |
| P9-CAMPb | **CONFIRMED** | F8 / Campaign (pre-supplied payloads/frames, unthreaded private cache across calls, uninstantiated `Campaign.many`) | `P9/Program.lean:8-15`, `P9/Session.lean:30-62`, `P9/Repeated.lean:17-33, 59-65`, `P7/Contexts.lean:42-48` | `Schedule.program` takes pre-supplied `Payload` and `Frames` rather than generating them online; `Campaign.Stopped.repeated` omits the shared private oracle cache across transitions and takes `a ≤ Q` as a premise; `Session.afterQueries` uses the `Unit` split and cannot yet be composed with `jointView` to instantiate `Campaign.many`. |
| P9-F6 | **CONFIRMED** | F6 (extraction cost unchanged) | `P6/Run.lean:39-48`, `P6/Data.lean:27-38`, `P6/Win.lean:5-19, 69-79` | Pass 9 made no changes to F6; single-unit arithmetic metering, linear-time Merkle trie, computable extractor assembly, and byte-oracle wiring remain open. |

### 7.2 Verdict

**Now proved (kernel-checked in Lean 4.32.0 under `[propext, Classical.choice, Quot.sound]`):**

1. **Registration-free byte-oracle soundness and 41-frame sequential reader (`P9/Rounds`..`Binding`):** `Sequential.paymentBound` and `Sequential.byteOracle` bound `failure` and `wireFailure` by `Q · λ · (659/1000) · 2^-133 + J(Q)` (`λ - 1 < 2^-95`) without any external `registration` premise; `parseProof`, `allFrames`, `boundBody`, and `claimBytes` bind the 41 frames and 65,372-byte wire offsets to the absorbed byte log.
2. **Unconditional F9 rank upper bounds, concrete line node, and three prediction laws (`P9/Channels`..`Publication`):** `(unrestricted p).rank ≤ 209`, `(helperMatrix p).rank ≤ 209`, `(maskW p).rank ≤ 91`, `exactRanks`, injective `Domain.node` of order `2^31`, `predict18`, `predict65`, `predict21`, and `Trial.fromPolynomials` (`> 0.9387089` per attempt, `< 1,992 / 10^13` over 8 attempts).
3. **Unified 151,520,064-slot causal byte schedule, cache session, split obstruction, and repeated stopped campaign (`P9/Tagged`..`Repeated`):** Causality and domain separation across all `151,520,064` slots (including `0x7e`/`0x7f` and all 24 derived-seed trees), `Campaign.paymentForest`, `Campaign.jointView`, `Schedule.afterQueries` on `Schedule.full`, `Schedule.incompatible` for `split = alloc`, and `Campaign.Stopped.repeated` under `bound n q k p₀`.

**Still remaining before >128-bit classical security for Aspis V2 is established:**

1. **F5 (byte-oracle soundness):** Derive `Read ∧ ordered` and Merkle/hint decoding from an accepting sequential verifier execution outside `J(Q)`; bind `pubBytes` to `p : Payment.Public`; prove Poseidon2 commitment, nullifier, Merkle-membership, and append spend semantics; construct concrete `Geometry` and `Codes D`; unify the Lean 4.36 ArkLib BCH+25 discharge with Lean 4.32; and account for SHA-256 collision margin (`J(2^128) > 1`) and Poseidon2 assumptions.
2. **F8 and campaign privacy:** Replace `alloc` with a split that keeps all private derivation/seed words on the hidden `Labels` side; generate leaf payloads, proof frames, derived claims, and stopping counters online from earlier oracle answers; connect `Trial.Family` to transcript execution; thread the shared oracle cache and post-call adaptive queries across repeated calls to instantiate `Campaign.many`; and tighten the bilinear `2^28` crossing (`n = 7` vs `8` at `q = 2^96`).
3. **F9 (publication lower-rank certificates):** Construct and verify the four concrete polynomial witnesses (`trace`, `helper`, `mask`, per-fibre `f`), denominator clearing, sorted-vs-reverse-order permutation bridge, and concrete nonzero minors `119`, `209`, and `91`.
4. **F6 (effective extraction cost):** Meter single-unit `M` operations, linear-time Merkle trie lookup, computable extractor assembly, and byte-oracle wiring.
5. **Source-to-model refinement:** Connect the Lean models to the compiled SBF v3 verifier and pool settlement ELFs.
