# Explicit Challenge Decoders and Stereographically Scaled Wire Leaves in Lean 4.36.0-rc2

Status: **Target not yet established.** We have closed all three scope limits documented in `docs/v2-128/REFEREE-GEOM.md` for `V2-PIN-1`: we replaced the `Classical.choice` challenge bijections `v2EquivF` and `v2Packing` with explicit computable decoders matching the pinned verifier's byte-to-field decoding and 15-stage challenge packing, extended the byte-oracle layout and leaf-filling layer to V2's stereographically scaled C1/C2 wire leaves ($(1 + t_{u,s}^2)^{512}$), proved concrete non-vacuity instances on real V2 SHA-256 digests, circle fibre data, withdrawal statement, and stateful oracle callers, and corrected the four-decimal bit rounding in `docs/v2-128/GEOM.md` (`133.6016`). Overall classical security above 128 bits for the deployed verifier remains unestablished because the remaining obligations outside decoder and wire-leaf modelling (listed in Section 6) stay open.

## 1. Scope, Pin, and Module Layout

All work targets `V2-PIN-1` (`docs/v2-128/V2-PIN.md`), whose verifier of record is the rewritten SBF ELF `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d` (`1,751,744` bytes) with Charon/Aeneas emission `AspisV2/Funs.lean` (`d43f8547`) compiled from the pinned Rust base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` and record overlays. The earlier record ELF `26413556` is superseded. Running `bash docs/v2-128/pin_check.sh .` in this worktree verified all 28 pinned artefacts (`28 passed, 0 failed`).

The earlier geometry development (`docs/v2-128/lean436/Geom/*`) left three scope limits identified in `docs/v2-128/REFEREE-GEOM.md`:

1. `Geom/Soundness.lean` instantiated `RO.Layout` with unscaled C1/C2 leaf reads (`v2Layout`), whereas `v2Geometry.inv₀` divides by $(1 + t_{u,s}^2)^{512}$ to cancel the stereographic denominator cleared in `circleBasis`. On V2's real unscaled wire leaves, `v2Layout` therefore differed from `fold::phi` by the non-unit factor $(1 + t_{u,s}^2)^{512}$.
2. `Geom/Soundness.lean` defined `v2EquivF` via `(Fintype.equivFin F).symm` and `v2Packing` via `(RO.encodable v2EquivF v2Geometry).some`, both of which use `Classical.choice` rather than the pinned verifier's base-$p$ carry chain (`ordinary_sample_f`), pair-to-decic lift (`ordinary_sample_g`), and per-stage transcript unpacking.
3. `docs/v2-128/GEOM.md` rounded $-\log_2(\tfrac{659}{1000}\cdot 2^{-133}) = 133.601649629654\dots$ up to `133.6017` instead of `133.6016` (and propagated the same 1-ulp rounding error to `factor * readLimit`, the $Q = 2^{96}$ bound, and the $Q = 2^{128}$ linear STARK term).

Without modifying `Geom/*`, `P4/*`–`P10/*`, `refine/*`, `lean/P15`, `lean/P16`, or `funds/*`, we added four Lean 4.36.0-rc2 modules under `docs/v2-128/lean436/GeomDec/`:

- `docs/v2-128/lean436/GeomDec/Decoder.lean`: computable canonical little-endian byte-to-field decoders and strict non-canonical rejection (`CanonicalM31`, `CanonicalFBytes`, `CanonicalGBytes`, `m31BytesEquiv`, `fBytesEquiv`, `gBytesEquiv`, `fWireEquiv`, `gWireEquiv`, `decodeM31Strict`, `decodeFStrict`, `decodeGStrict`, `decodeC1LeafStrict`, `decodeC2LeafStrict`, `decodeFoldLeafStrict`), exact base-$p$ five-digit equivalence `baseP5Equiv : Fin (p^5) ≃ (Fin 5 → M)`, exact carry-chain implementation `ordinarySampleFCarry` matching `quintic.rs:611-650`, computable `v2EquivFDec : Fin RO.orderF ≃ F`, `pairToG : (F × F) ≃ G`, and the explicit 15-stage challenge packing `v2PackingDec`.
- `docs/v2-128/lean436/GeomDec/ScaledLayout.lean`: fibre-indexed `ScaledLayout B E K P` generalising `RO.Layout` so C1 and C2 decoders depend on the queried fibre `u : Line₁`, full byte-oracle pipeline (`scaledFill`, `scaledReplace`, `scaledExtractable`, `scaledTransportWin`, `scaledDecodeWire`, `scaledRegistration`, `scaledSequentialPaymentBound`, `scaledSequentialByteOracle`, `scaledRunByteOracle`, `scaledOnlineByteOracle`), concrete `v2ScaledLayout` scaling C1 and C2 lanes by `dFactor u s = (1 + tNode (u, s)^2)^512`, exact cancellation theorem `v2ScaledLayout_U_eq_raw_phi`, and honest unscaled codeword round-trips `v2ScaledLayout_honest_c1` and `v2ScaledLayout_honest_c2`.
- `docs/v2-128/lean436/GeomDec/Soundness.lean`: re-instantiation of the sequential, strict-run, and online byte-oracle soundness theorems on `v2Geometry` with `v2EquivFDec`, `v2PackingDec`, and `v2ScaledLayout` (`v2_scaled_sequential_paymentBound`, `v2_scaled_sequential_byteOracle`, `v2_scaled_run_byteOracle`, `v2_scaled_online_byteOracle`, plus specialisations at $Q = 2^{96}$ and $Q = 2^{127}$), direct re-instantiation of the unscaled `P9`/`P10` theorems with `v2EquivFDec` and `v2PackingDec` (`v2_dec_*`), and the rational power bracket `v2_readLimit_bracket`.
- `docs/v2-128/lean436/GeomDec/NonVacuity.lean`: concrete non-vacuity witnesses on real SHA-256 digests, real circle fibre `u = (0, 0)`, honest canonical 546-byte C1 and 194-byte C2 wire leaves with real 32-byte salts, a valid fee-37 V2 withdrawal (`realWithdrawal`) with 2,037-byte public encoding, and a stateful history-dependent V2 byte-oracle caller (`realV2User`) instantiating every headline theorem.

## 2. Explicit Computable Decoders and Challenge Packing

In `GeomDec/Decoder.lean`, we define little-endian 32-bit word decoding `u32Le` and its four-byte inverse `encodeU32Le` directly on `List UInt8`, prove `u32Le_eq_word` (exact equality with `Exchange.Payload.word`), and carve out the canonical byte subsets:

- `CanonicalM31`: four-byte lists with `u32Le bs 0 < p` ($p = 2^{31} - 1$).
- `CanonicalFBytes`: 20-byte lists with each of the five 4-byte limbs strictly below $p$.
- `CanonicalGBytes`: 40-byte lists with each of the two 20-byte quintic halves canonical.

We prove explicit computable bijections `m31BytesEquiv : CanonicalM31 ≃ M`, `fBytesEquiv : CanonicalFBytes ≃ (Fin 5 → M)`, and `gBytesEquiv : CanonicalGBytes ≃ (Fin 2 → Fin 5 → M)`, and lift them through `Exchange.Payload.quinticBasis` and `Exchange.Payload.limbs` to `fWireEquiv : CanonicalFBytes ≃ F` and `gWireEquiv : CanonicalGBytes ≃ G`. The option-returning strict decoders `decodeM31Strict`, `decodeFStrict`, `decodeGStrict`, `decodeC1LeafStrict` (546 bytes, tag `[0x10, 0x71]`), `decodeC2LeafStrict` (194 bytes, tag `[0x10, 0xf1]`), and `decodeFoldLeafStrict` (194 bytes, tag `[0x10, 0x72]`) return `none` on any truncated slice, wrong tag, or non-canonical limb $\ge p$ (`decodeM31Strict_reject_noncanonical`, `decodeFStrict_reject_noncanonical`, `decodeGStrict_reject_noncanonical`) and invert `encodeC1Leaf`, `encodeC2Leaf`, and `encodeFoldLeaf` on every canonical input.

For transcript challenge sampling, the pinned Rust verifier (`quintic.rs:611-650`, `ordinary_sample_f`) reads eight little-endian 32-bit words $w_0, \dots, w_7$ from a 256-bit SHA-256 block and reduces them from $w_7$ down to $w_0$ using $2^{32} = 2(p + 1)$ to produce five base-$p$ limbs in $M^5$. We implement this exact carry chain as `ordinarySampleFCarry`, construct the computable base-$p$ equivalence `baseP5Equiv : Fin (p^5) ≃ (Fin 5 → M)` via `natToDigits5` and `digits5ToNat`, and prove `ordinarySampleFCarry_eq_natToDigits5`: for every 256-bit `d : RO.Digest`, `ordinarySampleFCarry d` equals the little-endian base-$p$ expansion of `d.val % p^5`. Composing `baseP5Equiv` with `Exchange.Payload.quinticBasis.symm` yields `v2EquivFDec : Fin RO.orderF ≃ F`, and `reduce_v2EquivFDec_eq_ordinarySampleF` proves that `Exchange.Payload.quinticBasis (RO.reduce v2EquivFDec d) = ordinarySampleFCarry d` for all $2^{256}$ blocks.

For decic challenges (`decic.rs:226-231`, `ordinary_sample_g`), we define `pairToG : (F × F) ≃ G` mapping `(lo, hi)` to the unique element of $G$ whose limb halves are `quinticBasis lo` and `quinticBasis hi`, and prove `ordinarySampleG_spec`. We then assemble `v2PackingDec : RO.Packing (RO.v2 v2EquivFDec) (IOP.Game v2Geometry Record.excluded)` stage by stage without `Classical.choice`:

| Stage (`Test`) | Stream arity | Explicit equivalence in `v2PackingDec` | Pinned verifier source |
| --- | --- | --- | --- |
| `.copy` | `Fin 4 → F` | `copyEquiv`: `(v 0, v 1), (v 2, v 3)` | `f5w24_copy.rs:515-562` (`wide[13..16]`) |
| `.theta`, `.mu`, `.eta`, `.kappa`, `.residual`, `.finalBatch` | `Fin 1 → F` | `Equiv.funUnique (Fin 1) F` | `f5w24_verify.rs` (single `sample_f`) |
| `.equality` | `Fin 10 → F` | `Equiv.refl` | `f5w24_verify.rs` (10 `sample_f`) |
| `.masked` | `Fin 10 → F` | `Equiv.refl` | `f5w24_verify.rs` (10 sumcheck rounds) |
| `.ood` | `Subtype (∉ excluded) × ...` | `oodEquiv`: 3 accepted draws $\mapsto \mathrm{Triple}\,F$ | `f5w24_verify.rs` (3 `sample_ood_point_f`) |
| `.affineBatch` | `Fin 58 → F` | `affineBatchEquiv`: $j \mapsto \mathrm{pairToG}(v(2j), v(2j+1))$ | `f5w24_one_tx.rs` (`g[1..29]`, 29 `sample_g`) |
| `.fold₀`, `.fold₁` | `Fin 2 → F` | `foldEquiv`: $\mathrm{pairToG}(v(0), v(1))$ | `f5w24_one_tx.rs` (`sample_g`) |
| `.queries` | `Finset Line₁` (card 21) | `Equiv.refl` | `f5w24_verify.rs` (21 distinct fibres) |
| `.finalRounds` | `Fin 6 → F` | `Equiv.refl` | `f5w24_terminal.rs` (6 terminal challenges) |

Because `.masked` and `.finalRounds` are `Equiv.refl`, `inRounds_v2PackingDec` holds by definitional equality (`Run.inRounds ... v2PackingDec = v2PackingDec`), so `Run.Online` preserves `v2PackingDec` identically.

## 3. Stereographically Scaled Wire Leaves (`v2ScaledLayout`)

In `GeomDec/ScaledLayout.lean`, we define `ScaledLayout B E K P` by indexing `c1` and `c2` by the fibre `u : Line₁`, leaving Merkle path structure (`pathsLayout : RO.Layout B E K P`) identical to `RO.Layout`. We define `dFactor (u : Line₁) (s : Lane) : M := (1 + Geom.tNode (u, s) ^ 2) ^ 512`, prove `dFactor_ne_zero` and `dFactor_ne_one` symbolically across all $2^{21}$ fibres and 4 lanes (without enumerating the domain), and define `v2ScaledLayout : ScaledLayout M F G Bytes` by multiplying each raw decoded C1 base/mask entry and C2 helper entry at fibre `u`, lane `s` by `dFactor u s` (respectively `Geom.bHom (dFactor u s)`), while keeping folded `G` leaves unscaled.

The seam between real unscaled wire leaves and `v2Geometry` closes algebraically through three theorems:

1. `v2ScaledLayout_Bword_eq`: for every fibre `u` and lane `s`, the $G$-affine batched word `IOP.Bword v2Geometry ... (scaledFill v2ScaledLayout T leaves) w (u, s)` equals $(1 + t_{u,s}^2)^{512} \cdot \mathrm{rawBword}(\mathrm{leaves}, w, (u, s))$, where `rawBword` reads the unscaled C1/C2 leaf bytes directly.
2. `v2ScaledLayout_U_eq_raw_phi`: applying `v2Geometry.inv₀` to `scaledFill v2ScaledLayout` cancels $(1 + t_{u,s}^2)^{512}$ identically on every lane and equals `rawFoldPhi u (fun s => rawBword leaves w (u, s)) j`, matching the pinned verifier's `fold::phi` (`fold.rs:15-26`, `f5w24_one_tx.rs:84-90,118-125`, `AspisV2/Funs.lean:24256`) on raw wire bytes.
3. `v2ScaledLayout_honest_c1` and `v2ScaledLayout_honest_c2`: encoding honest unscaled circle codewords (`honestCircleWireVal`, dividing `circleBasis` evaluations by `dFactor u s`) into canonical 546-byte C1 and 194-byte C2 leaves and reading through `v2ScaledLayout` recovers the exact cleared `circleBasis` polynomial evaluations.

We lift the full sequential, strict-run, and online byte-oracle soundness pipeline (`scaledSequentialPaymentBound`, `scaledSequentialByteOracle`, `scaledRunByteOracle`, `scaledOnlineByteOracle`) to any `ScaledLayout` by reusing the transport, exchange, Merkle-wiring, and online-execution theorems of `P4`–`P10` without modifying those files, and instantiate every theorem in `GeomDec/Soundness.lean` at `v2Geometry`, `v2EquivFDec`, `v2PackingDec`, and `v2ScaledLayout` with both `v2ScaledLayout_paths` and `v2Codes` discharged.

## 4. Non-Vacuity Witnesses on Real V2 Data

In `GeomDec/NonVacuity.lean`, we construct concrete witnesses on real Aspis V2 data (no empty histories, no toy hashes, no trivial constant oracles):

- **Real SHA-256 challenge vectors (`nonvacuity_ordinarySampleF_real_digests`, `nonvacuity_canonical_and_rejection`).** Using the 256-bit digests `realDigest0 = SHA-256("ASPIS5BG:v2-f5h-a2t-gaff-b21-q21:sample0")` and `realDigest1 = SHA-256("ASPIS5BG:v2-f5h-a2t-gaff-b21-q21:sample1")`, we prove exact limb equality `ordinarySampleFCarry realDigest0 = [188997650, 246961915, 1611287387, 1904597255, 1900803278]` and `ordinarySampleFCarry realDigest1 = [392597061, 732089500, 284732449, 757704577, 799093530]`, exact agreement with `RO.reduce v2EquivFDec` and `v2PackingDec .fold₀`, canonical round-trip on `expectedLimbs0`, and strict rejection at the non-canonical boundaries `0x7fffffff` ($= p$), `0x80000000` ($= 2^{31}$), and `0xffffffff` ($= 2^{32}-1$).
- **Real fibre `u = (0, 0)` and honest scaled wire leaves (`fibrePt_zero_exact`, `dFactor_zero_exact`, `nonvacuity_scaled_wire_leaves`).** Through seven explicit circle doublings (`power_128_exact`), we prove `Geom.fibrePt (0, 0) = (212706801, 1223819887)`, stereographic coordinates `tNode (0, 0) = [718532093, 1428951554, 87791409, 2059692238]`, and exact stereographic factors `dFactor (0, 0) = [1056646027, 1056646027, 140877289, 140877289]`. Encoding nonzero honest circle codewords into canonical 546-byte C1 and 194-byte C2 leaves with real 32-byte SHA-256 salts (`realSaltC1`, `realSaltC2`), we prove both leaves pass strict canonical decoding, recover exact `circleBasis` evaluations through `v2ScaledLayout`, and strictly differ on lane 0 from the superseded unscaled `Geom.v2Layout`.
- **Real valid withdrawal and stateful byte-oracle caller (`realWithdrawal_valid`, `realPublicBytes_length`, `realV2User_nontrivial`).** `realWithdrawal` is a valid fee-37 V2 withdrawal (`transfer = false`, `amount = 1_000_000`, `fee = 37`, nonzero pool/domain/payout/destination addresses derived from real 32-byte hashes, transitioning `appendIndex = 0 -> 1`) satisfying `Payment.validate realWithdrawal = some realWithdrawal.toStatement` with `(Run.publicBytes realWithdrawal realEnvelope).length = 2037`. The caller `realV2User` opens with the framed initial absorption `header ++ publicBytes realWithdrawal realEnvelope ++ octets realDigest0` (length `header.length + 2037 + 32`) and on subsequent steps chains adaptively off the previous oracle digest `d` via `octets d ++ [1]`, `octets d ++ [2]`, and `realC1Leaf`. Every headline theorem (`v2_scaled_sequential_paymentBound`, `v2_scaled_sequential_byteOracle`, `v2_scaled_run_byteOracle`, `v2_scaled_online_byteOracle`, and the direct unscaled `v2_dec_*` family) is instantiated on `realWithdrawal`, `realEnvelope`, and `realV2User` with `BCH25_Theorem_4_6 G` as the sole remaining assumption.

## 5. Re-Derived Exact Rational and Bit Bounds

We distinguish **proved** rational inequalities in Lean (`Geom/Soundness.lean` and `GeomDec/Soundness.lean`) from **computed** base-2 logarithms evaluated to 100-digit decimal precision from exact `Fraction` values in Python. We also fixed the four `*.6017` rounding entries in `docs/v2-128/GEOM.md` to `*.6016`.

| Quantity | Proved in Lean | Exact rational value & $-\log_2$ (computed in Python) |
| --- | --- | --- |
| Per-submission interactive bound $R$ (`v2_per_submission_bits`) | $R \le \frac{7}{10}\cdot 2^{-133}$, $\mathrm{submitLimit}^2 < 2^{-267}$ ($< 2^{-133.5}$) | $6.288478 \times 10^{-41}$, $-\log_2 = 133.546341 \to 133.5463$ ($H$: $133.6248$, other 14 tests: $137.7862$) |
| Per-query read limit `readLimit` (`v2_per_query_bits`, `v2_readLimit_bracket`) | $\mathrm{readLimit} = \frac{659}{1000}\cdot 2^{-133}$, $2^{-133.64} < \mathrm{readLimit} < 2^{-133.60}$ | $6.051959 \times 10^{-41}$, $-\log_2 = 133.601650 \to 133.6016$ |
| Packing inflation `factor - 1` (`v2_per_query_bits`) | $\mathrm{factor} - 1 < 2^{-95}$ (attained at 58-block `.affineBatch`) | $2.287678 \times 10^{-29}$, $-\log_2 = 95.142031 \to 95.1420$ |
| Online per-query linear term `factor * readLimit` (`v2_per_query_bits`) | $\mathrm{factor}\cdot\mathrm{readLimit} < R$, $(\mathrm{factor}\cdot\mathrm{readLimit})^2 < 2^{-267}$ | $6.051959 \times 10^{-41}$, $-\log_2 = 133.601650 \to 133.6016$ |
| Online bound at $Q = 2^{96}$ (`v2_scaled_online_byteOracle_at_2_96`) | $\Pr[\mathrm{scaledOnlineWireFailure}] < 2^{-37}$ | $4.794856 \times 10^{-12}$, $-\log_2 = 37.601650 \to 37.6016$ ($J(2^{96}) \approx 2^{-63.4150}$) |
| Online bound at $Q = 2^{127}$ (`v2_scaled_online_byteOracle_at_2_127`) | $\Pr[\mathrm{scaledOnlineWireFailure}] < \frac{2}{5} < \frac{1}{2}$ | $0.385297$, $-\log_2 = 1.375958 \to 1.3760$ (STARK: $0.010297$, $J(2^{127}) = \frac{3}{8} + 2^{-130}$) |
| Linear STARK term alone at $Q = 2^{128}$ (`v2_stark_term_at_2_128`) | $2^{128}\cdot(\mathrm{factor}\cdot\mathrm{readLimit}) \le \frac{7}{320} < 2^{-5}$ | $0.020594$, $-\log_2 = 5.601650 \to 5.6016$ |

In `v2_scaled_online_byteOracle`, the failure probability for any $Q$-query byte-oracle adversary is bounded by $Q\cdot(\mathrm{factor}\cdot\mathrm{readLimit}) + J(Q)$ with $J(Q) = (3 Q^2 + Q)/2^{257}$. The linear STARK term remains below $2^{-133.6016}$ per query (below $7/320$ at $Q = 2^{128}$), while $J(Q)$ crosses $1/2$ at $Q \approx 2^{127.2075}$ and the combined bound $Q\cdot(\mathrm{factor}\cdot\mathrm{readLimit}) + J(Q)$ crosses $1/2$ at $Q \approx 2^{127.1904}$.

## 6. Build Receipts, Axiom Audit, and Remaining Obligations

All four modules compiled cleanly with Lean 4.36.0-rc2 on `BUILD_HOST` via `docs/v2-128/lean436/check.sh`, each in an isolated cgroup scope (`systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, `-j1 -M7000 -DElab.async=false`), against base git revision `2053c51eeef5da2c95d37d0c45ffb9b76f3e4adf`. Full TSV records are stored in `docs/v2-128/lean436/GeomDec/runs.tsv` and `docs/v2-128/lean436/GeomDec/axioms.tsv`.

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Warnings | SHA-256 (prefix) | Axioms (all printed declarations) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `GeomDec/Decoder.lean` | 0 | 12.96 | 3,787,100 | 0 | 0 | `e38eb5f3` | `[propext, Classical.choice, Quot.sound]` (16 decls) |
| `GeomDec/ScaledLayout.lean` | 0 | 6.71 | 3,609,000 | 0 | 0 | `f4884393` | `[propext, Classical.choice, Quot.sound]` (17 decls) |
| `GeomDec/Soundness.lean` | 0 | 2.99 | 3,546,288 | 0 | 0 | `2a915e13` | `[propext, Classical.choice, Quot.sound]` (11 decls) |
| `GeomDec/NonVacuity.lean` | 0 | 3.34 | 3,574,368 | 0 | 0 | `1826b48c` | `[propext, Classical.choice, Quot.sound]` (13 decls) |

Total measured compile time across all four modules is 26.00 s, maximum peak RSS is 3,787,100 KiB (3.61 GiB), swaps are 0, warnings are 0, and every audited declaration (57 in total) depends exclusively on `[propext, Classical.choice, Quot.sound]` with no `sorry`, no `native_decide`, and no custom axioms.

**Target not yet established.** Closing the decoder, packing, stereographic wire-leaf, and rounding scope limits removes the modelling discrepancies raised in `docs/v2-128/REFEREE-GEOM.md`, yet overall classical security above 128 bits for the deployed verifier still rests on the following remaining hypotheses and unclosed obligations:

1. **External proximity-gap theorem.** `BCH25_Theorem_4_6 G` (BCH+25 Theorem 4.6, ECCC TR25-169) remains an explicit premise of every soundness theorem.
2. **Verifier code-to-model refinement.** The Aeneas emission `AspisV2/Funs.lean` (`d43f8547`) has not yet been proved to refine `scaledOnlineWireFailure` / `Run.Online.accepted` at `v2Geometry`, `v2EquivFDec`, `v2PackingDec`, and `v2ScaledLayout`, nor has the rewritten SBF ELF `86bd5702` been linked to `AspisV2/Funs.lean`.
3. **Prover zero-knowledge refinement.** The prover-side privacy model (`P4`–`P6`) is not yet connected by a code-level refinement proof to the Rust prover binary.
4. **Random-oracle idealisation and SHA-256 birthday bound.** The byte-oracle theorems idealise SHA-256 as a random oracle, and the combined bound $Q\cdot(\mathrm{factor}\cdot\mathrm{readLimit}) + J(Q)$ crosses $1/2$ near $Q \approx 2^{127.19}$ rather than strictly above $2^{128}$.
5. **On-chain settlement and runtime boundary.** End-to-end security of an on-chain Solana transaction additionally depends on the Solana runtime, the SBF toolchain, and the ported pool and settlement checks outside the standalone verifier model.
