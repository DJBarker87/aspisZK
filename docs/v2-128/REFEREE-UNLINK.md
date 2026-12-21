# Independent referee report: D1 campaign unlinkability (`UNLINK.md`)

Verdict: ACCEPT-WITH-SCOPE. The nine Lean `4.36.0-rc2` modules in [docs/v2-128/unlink](unlink/) (commit `96502b5d6fa`, targeting the [D1 design candidate](SALT-OPTIONS.md) alongside frozen [V2-PIN-3](V2-PIN-3.md)) are mathematically sound as stated, recompile cleanly from an empty target object directory on `BUILD_HOST` inside individual `6 GiB` high, `8 GiB` maximum, zero-swap scopes (`17.12 s` total wall time, `4,736,292 KiB` peak RSS, `0` swaps, `0` warnings, `0` `sorry`, **measured**), and depend solely on standard Lean axioms (`27 / 27` declarations matching [unlink/axioms.tsv](unlink/axioms.tsv) byte for byte, **measured**). Independent exact rational recomputation confirms every formula and bound in [UNLINK.md](UNLINK.md), including `L(2^20, 2^96 + 2^64) + 2 D(2^20, 2^96) ≈ 1.01643954 × 10^-20 < 1.01644 × 10^-20` (`2^(-66.415037)`) and the three-transfer example `(36 q + 1189) / p^6` (**proved**).

Six substantive scope findings govern how [UNLINK.md](UNLINK.md) may be cited in the V2 security argument. First, the proved statistical-distance-one theorem (`publicDistance`) establishes only the trivial, expected, and harmless fact that a transaction publishes its own output commitments on chain, whereas `pin3Consistency` captures the real recipient-side salt leak in frozen `V2-PIN-3` (`s_chg = s_rec - d`). Second, the D1 unlinkability game hides which spend consumes which earlier note and hides hidden change values under the standard admissible-history restriction of Zerocash ledger indistinguishability, while omitting ledger validity checks inside `Plan` and axiomatising all four hybrid steps (`transcript`, `xWing`, `delivery`, `implements`) in `Combined.lean`. Third, the `u = 2^64` work allowance is an unmeasured illustrative placeholder that sits far above the `~2^31.57` simulated primitive count while contributing less than `2^(-32)` relative to `Q = 2^96`; raising `u` past `Q` increases `L(n, Q + u)` linearly up to `4.3656 × 10^-11` (`2^(-34.415037)`) at the `Budget.regime` ceiling `t = 2^128 - 1`, and setting `u = 2^128` violates `t < 2^128`. Fourth, `CryptoAssumptions` lacks delivery assumptions, so Section 4 specifies exact named, bounded, cited Lean definitions for the actual primitives in [wallet/src/envelope_v2.rs](wallet/src/envelope_v2.rs): X-Wing multi-user IND-CCA (plus IK-CCA when recipient identities are hidden), HKDF-SHA256 multi-user PRF (covering the 1-byte change `view_tag`), and ChaCha20-Poly1305 multi-user IND$-CPA and INT-CTXT with the Poly1305 `2^106` clamping term. Fifth, the fresh-key premise (`ownerAt : Fin n ↪ Fin n`) directly contradicts the actual V2 browser wallet in `docs/v2-128/wallet/`, which reuses one static account `nullifier_key` and public `owner_key` on every deposit and every positive-value change note (refuting the contrary statement in [SALT-OPTIONS.md](SALT-OPTIONS.md) Section 4 and making the `V2-PIN-3` recipient leak immediately exploitable against the current V2 wallet). Sixth, the D1 ideal-permutation proof leaves fixed Plonky3 `0.6.1` Poseidon2-24 assumptions and a frozen D1 implementation pin open.

Target not yet established. The V2 release objective remains more than `128` bits of classical attack-work security without grinding within `1,300,000` compute units (CU) for verification and pool settlement in one Solana transaction after proof staging. Reaching that release contract still requires cutting a frozen D1 pin (if D1 is adopted), proving D1 prover-transcript simulation over the `215`-active-row schedule, closing the wallet key-derivation gap (either deriving fresh per-change spending keys or proving single-key D1 unlinkability), proving concrete reductions from the named X-Wing, HKDF-SHA256, and ChaCha20-Poly1305 assumptions to `K` and `A` and constructing the opaque hybrid, proving accepted-run, prover, and Pool refinement against the frozen Aeneas translations (`AspisV2/Funs.lean` `fe9969cc`, `AspisV2Prover/Funs.lean` `54792cd6`, `AspisV2Pool/Funs.lean` `d9243c1d`), justifying fixed-permutation Poseidon2-24 assumptions and SHA-256 birthday saturation, and establishing correspondence across the Solana runtime and SBF compiler.

Throughout this report, quantities are labelled as **proved** (verified in the Lean `4.36.0-rc2` kernel, exact rational arithmetic, or direct source inspection), **measured** (observed directly from capped host compilation or script execution), or **calculated** (computed to floating-point precision from exact closed formulas).

## 1. Pre-audit pin verification and manifest checks

Before auditing [UNLINK.md](UNLINK.md) and `docs/v2-128/unlink/`, I ran `bash docs/v2-128/pin_check3.sh .` on commit `96502b5d6fa` (`v2-128-unlinkref`), which exited with status `0` (`34 passed, 0 failed`, **measured**), confirming pinned base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, verifier ELF `682fb573`, Pool ELF `f1eb3289`, `AspisV2/Funs.lean` `fe9969cc`, `AspisV2Prover/Funs.lean` `54792cd6`, and `AspisV2Pool/Funs.lean` `d9243c1d`. Running `python3 -B replay/build_manifest.py --check`, `shasum -a 256 -c fgred/manifest.sha256`, `shasum -a 256 -c unlink/manifest.sha256`, and `python3 -B unlink/audit.py` from `docs/v2-128` all exited `0` (`9 checked files, 27 axiom reports, standard axioms only`, **measured**). A comment-stripped lexical scan across all nine `.lean` files in `docs/v2-128/unlink/` found `0` occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial` outside `#print axioms` commands (**proved**).

| Referee check | Status | Finding |
|---|---|---|
| 1. Game definition, Zerocash comparison, and distance-one result | `SCOPED` | `publicDistance` is the trivial public-output visibility of all UTXO ledgers (expected and harmless), whereas `pin3Consistency` proves the real `V2-PIN-3` recipient leak; the D1 game uses the standard admissible-history restriction while axiomatising ledger validity and all four hybrid transitions in `Combined.lean`. |
| 2. Illustrative allowance `u = 2^64` and sweep to `2^128` | `SCOPED` | `u = 2^64` has no receipt and exceeds the `~2^31.57` simulated primitive count while shifting `L(2^20, 2^96 + u)` by `< 2^(-32)` relative; `L` rises to `4.3656 × 10^-11` (`2^(-34.415)`) at `t = 2^128 - 1` and `Budget.regime` fails at `u = 2^128`. |
| 3. Named `K` and `A` assumptions for `wallet/src/envelope_v2.rs` | `SPECIFIED` | `CryptoAssumptions` lacks delivery games; Section 4 specifies `XWingMultiINDCCA`, `XWingMultiIKCCA`, `HkdfSha256MultiPRF` (for recipient KDF and the 1-byte change `view_tag`), and `ChaCha20Poly1305MultiAEAD` (`L_blocks <= 88`, Poly1305 `2^106` clamping bound) with literature citations. |
| 4. Fresh-key premise vs actual V2 wallet key derivation | `MISMATCH` | `Routing.ownerAt : Fin n ↪ Fin n` excludes key reuse (`probe_key_reuse_excluded`), whereas `docs/v2-128/wallet/` reuses one static account `nullifier_key` and public `owner_key` on every deposit and every positive-value change note, refuting `SALT-OPTIONS.md` §4 and exposing the `V2-PIN-3` recipient leak in practice. |
| 5. Recomputation, clean capped recompile, `#print axioms` | `CONFIRMED` | Exact fractions match every number in `UNLINK.md`; `9/9` targets (`17.12 s`, `4,736,292 KiB`, `0` swaps) and 5-lemma `RefProbe` (`1.73 s`, `4,723,844 KiB`, `0` swaps) compile cleanly from empty target cache with `27/27` + `5/5` standard axioms only. |

## 2. Check 1: Game definition, Zerocash comparison, and the distance-one result

### 2.1 The statistical-distance-one theorem (`publicDistance`) is trivial and harmless

In [unlink/Limits.lean](unlink/Limits.lean#L12-L17), `publicDistance` takes two fixed `PublicPayment24` records `p` and `q` with `p.changeCommitment ≠ q.changeCommitment` and arbitrary distributions `l, r : PMF X`, and proves that any `Close (l.map (fun x => (p, x))) (r.map (fun x => (q, x))) ε` forces `1 ≤ ε`. The distinguisher tests `p.changeCommitment = z.1.changeCommitment`. In our referee probe (`probe_publicDistance_trivial`, Section 6), instantiating `X = Unit` and `l = r = PMF.pure ()` produces the identical `1 ≤ ε` conclusion with zero private randomness (**proved**).

The `publicDistance` theorem expresses only the trivial, expected, and harmless fact that every transaction publishes its own output commitments on chain so the Pool can append them to the Merkle tree. Every shielded UTXO protocol (Zerocash, Zcash Sapling, Zcash Orchard, and Aspis) publishes output commitments in the creating transaction, so every observer knows which transaction created a given commitment. No anonymous payment definition attempts to hide which transaction created a public commitment; rather, anonymous payment protocols hide which earlier created commitment a later spend consumes, hide the owner and value inside each commitment, and prevent recipients or observers from correlating a spend's change output with the sender's later spend.

The closing sentence of [UNLINK.md](UNLINK.md#L53) ("Full unlinkability of a public change commitment from its creating payment is false") risks conflating this harmless public-output property with a privacy flaw. In reality, [unlink/Public.lean](unlink/Public.lean) separates two completely different facts: `labels` and `publicDistance` record the trivial visibility of published transaction fields across every salt rule, while `pin3Consistency` records the real recipient-side salt leak specific to frozen `V2-PIN-3` (`offset`, where a transfer recipient decrypts `s_rec`, computes `s_chg = s_rec - d`, and tests candidate `(owner, value)` pairs offline against `p.changeCommitment`).

### 2.2 What the D1 unlinkability game hides and how it compares to Zerocash L-IND

In [unlink/Campaign.lean](unlink/Campaign.lean) and [unlink/Bound.lean](unlink/Bound.lean), an experiment fixes one public algorithm `c : Reader n O` (`play : View n → Oracle → O`, `log`, `recorded`, `stable`) and compares two plans `a, d : Plan c` representing two candidate histories (`world false` and `world true`). Each `Plan c` specifies per spend `i : Fin n`:

- `ownerAt : Fin n ↪ Fin n`, an injective assignment of `n` independent fresh spending-key slots to the `n` spends;
- `source : Fin n → (Head × Tail) ⊕ Fin n`, choosing whether spend `i` consumes a public salt (a deposit or received note) or the private change note of an earlier spend `j < i` (`past : j.val < i.val`);
- `amount : Fin n → M`, the hidden change value of spend `i`;
- `base` and `asset`, the first commitment block and asset identifier, together with `suffix : Fin n → Head` for the four fixed words of each spending key.

The theorem `matching` ([unlink/Bound.lean](unlink/Bound.lean#L78-L83)) proves that for any event `E : View n → O → Prop` of the complete visible transcript and adaptive public query dialogue, `|accept a E - accept d E| ≤ loss n t = (12 n t + 1) / p^6`. The concrete three-transfer example in [unlink/Swap.lean](unlink/Swap.lean) demonstrates what is genuinely hidden: two depositors each deposit `5` units (`dep 0` to key `0`, `dep 1` to key `1`), every transfer pays the same adversarial recipient `1` unit with zero fee, and Spend `0` consumes `dep 0` and creates `4` units of change owned by key `2`. In World `false`, Spend `1` consumes `dep 1` (creating `4` units of change) and Spend `2` consumes Spend `0`'s change (creating `3` units of change). In World `true`, Spend `1` consumes Spend `0`'s change (creating `3` units of change) and Spend `2` consumes `dep 1` (creating `4` units of change). The observer receives all three transfers, sees both deposit commitments, all three recipient commitments, all recipient salts, and the first four limbs of every change salt, and makes `q` further adaptive forward and inverse permutation queries. `swapBound` proves distinguishing gap at most `loss 3 (q + 33) = (36 q + 1189) / p^6` (**proved**).

Comparing this definition against Zerocash Ledger Indistinguishability (`L-IND`, Ben-Sasson et al., IEEE S&P 2014, Section III.B; full version ePrint 2014/349 Appendix B) and Zcash Sapling/Orchard (Hopwood et al., Zcash Protocol Specification) shows where the formalisation matches standard definitions and where it remains narrower:

1. **Standard admissible-history restriction (aligned with Zerocash `L-IND`).** In Zerocash `L-IND`, the adversary submits pairs of ledger queries `(Q, Q')` that must be publicly consistent (same operation type, identical public mint and withdrawal values, identical public destinations and fees, identical recipient plaintexts whenever the recipient is corrupted, and balanced UTXO conservation in both worlds). Encoding both worlds through one shared `Reader c` in `matching` enforces the exact same public-consistency rule: deposit records, public amounts, fees, recipient-visible plaintexts, and Merkle roots must be computed by the same public algorithm from the visible replies and public queries, so the two worlds agree on every publicly observable quantity once private permutation replies are replaced by uniform words.
2. **Conservative observer power inside the ideal-permutation core.** `Reader.play` receives the complete vector `View n` of `18` disclosed words from all `6n` private permutation replies at once (including `s_chg[0..3]` and extra internal state words), while `Plan` enforces chronological causality (`before`, `output`) on the hidden wallet choices. Giving the observer `18` words per call and full lookahead over `View n` only strengthens the adversary relative to a real online observer.
3. **Gaps relative to full Zerocash `L-IND`.** First, `Plan` and `Routing` do not enforce ledger validity (value conservation `v_in = v_rec + v_chg + fee`, Merkle membership against the anchor root, key-to-owner consistency across hops, no double-spends, or `cm[9] != 0` sentinel filtering); the user of `matching` must supply admissible valid histories externally (as `Swap.lean` does manually). Second, `Routing.ownerAt : Fin n ↪ Fin n` prohibits spending-key reuse across spends, whereas Zerocash `L-IND` permits a single persistent address to receive and spend many notes (Section 5). Third, in [unlink/Combined.lean](unlink/Combined.lean#L57-L61), all four bridges from the real protocol to the ideal-permutation `Slices` experiment (`Hybrids.transcript`, `Hybrids.xWing`, `Hybrids.delivery`, and `Hybrids.implements`) are taken as hypotheses rather than proved reductions. In particular, `Hybrids.transcript` assumes `pin3PrivacyBound n Q 0 0` (which [PRIV3.md](PRIV3.md) proved only for the `211`-active-row `V2-PIN-3` circuit, whereas D1 has `215` active rows and repurposed Blocks `29` and `32` with `254 × 809` helper rank).

## 3. Check 2: The `u = 2^64` illustrative work allowance and sweep to `2^128`

In [unlink/Bound.lean](unlink/Bound.lean#L37-L44), `cost c o r` sums `(c.log o).length` public permutation calls, `r.total` extra primitive calls (covering SHA-256 compression blocks and any other Poseidon2-24 permutations outside `c.log`), and `6 n` private permutation calls. `Budget c t k` requires `cost <= t` on every `(v, π)` path and imposes the Poseidon2 cryptanalytic regime constraint `regime : t < 2^128` (matching [REFEREE-WORK.md](REFEREE-WORK.md) Section 2.2, because Plonky3 `0.6.1` Poseidon2-24 with `R_F = 8`, `R_P = 22` targets `128`-bit resistance and must not be extrapolated past `t = 2^128`).

In [unlink/Limits.lean](unlink/Limits.lean#L39-L47), `numerical` instantiates `n = 2^20`, `Q = 2^96`, and `t = Q + u = 2^96 + 2^64`. What `u` must actually count for `n = 2^20` honest spends in the opaque hybrid (after STARK proof simulation and envelope replacement) is bounded by:

- `6 n = 6,291,456` private Poseidon2-24 calls (`owner`, `mid`, `serial`, `change`, `recipient`, second `commit` block);
- `<= 3 n = 3,145,728` public note-commitment Poseidon2-24 calls (first change-commitment block plus two recipient-commitment blocks per transfer) plus `<= 3 N_dep` deposit salt and commitment calls;
- `<= 25 n ≈ 2.62 × 10^7` Pool Merkle-forest Poseidon2-24 updates (`20` lane levels plus `3` super-root compressions per spend);
- `<= 2,972 n = 3,116,367,872` (`≈ 2^31.54`) worst-case SHA-256 compression blocks for the `n` simulated STARK proofs (`worst_case_sha_blocks` in [REFEREE-WORK.md](REFEREE-WORK.md) Section 3);
- `<= 40 n ≈ 4.19 × 10^7` symmetric/hash primitives for envelope generation, scanning, and `delivery_digest`.

The total realistic overhead is roughly `3.2 × 10^9 ≈ 2^31.57` (matching `uTight = 3,184,525,320` in [REFEREE-WORK.md](REFEREE-WORK.md) Section 3), and remains below `2^48` even if the real prover's `151,520,000 n ≈ 2^47.17` internal random-oracle calls were charged. Accordingly, `u = 2^64` is an unmeasured arbitrary placeholder (as [UNLINK.md](UNLINK.md#L49) acknowledges) that simultaneously over-budgets actual simulated reduction work by `> 2^32×` and changes the reported numerical bound at `Q = 2^96` only in the tenth significant digit (`2^64 / 2^96 = 2^(-32)` relative).

Because `L(n, t) = (12 n t + 1) / p^6` is linear in `t = Q + u` and completely dominates `2 D(2^20, 2^96) ≈ 1.2418 × 10^-39` (by `62.83` bits), sweeping `u` from `0` to `2^128` at `n = 2^20` and `Q = 2^96` gives the following exact behaviour (**calculated** from exact `fractions.Fraction`, with the `u = 2^128` regime violation and `t = 2^128 - 1` ceiling verified in Lean by `probe_u128_violates_regime` and `probe_regime_max_loss`, **proved**):

| Additional allowance `u` | `t = Q + u < 2^128`? | `B = L(2^20, Q + u) + 2 D(2^20, 2^96)` | `-log2(B)` (bits) | `log2(Q / B)` | `log2(t / B)` |
|---|---:|---:|---:|---:|---:|
| `0` | Yes | `1.016440 × 10^-20` | `66.415037` | `162.415037` | `162.415037` |
| `uTight = 3,184,525,320` (`≈ 2^31.57`) | Yes | `1.016440 × 10^-20` | `66.415037` | `162.415037` | `162.415037` |
| `2^48` | Yes | `1.016440 × 10^-20` | `66.415037` | `162.415037` | `162.415037` |
| `2^64` ([UNLINK.md](UNLINK.md) illustrative) | Yes | `1.016440 × 10^-20` | `66.415037` | `162.415037` | `162.415037` |
| `2^80` | Yes | `1.016455 × 10^-20` | `66.415015` | `162.415015` | `162.415037` |
| `2^96` (`= Q`) | Yes | `2.032879 × 10^-20` | `65.415037` | `161.415037` | `162.415037` |
| `2^112` | Yes | `6.661440 × 10^-16` | `50.415015` | `146.415015` | `162.415037` |
| `2^120` | Yes | `1.705303 × 10^-13` | `42.415037` | `138.415037` | `162.415037` |
| `2^127` | Yes | `2.182787 × 10^-11` | `35.415037` | `131.415037` | `162.415037` |
| `2^128 - 2^96 - 1` (`Budget.regime` ceiling) | Yes | `4.365575 × 10^-11` | `34.415037` | `130.415037` | `162.415037` |
| `2^128` | **No (`IsEmpty`)** | `4.365575 × 10^-11` (outside regime) | `34.415037` | `130.415037` | `162.415037` |

Three quantitative conclusions follow. First, for any justified allowance `u <= Q`, `u` has negligible effect and `L(2^20, Q + u)` delivers `162.415037` work-normalised bits (`L` would cross `1/2` only at `t ≈ 2^161.415`). Second, even pushed all the way to the Poseidon2 regime ceiling `t = 2^128 - 1`, `L + 2 D` stays below `4.3656 × 10^-11` (`34.415` probability bits, `130.415` work-normalised bits against `Q = 2^96`). Third, if `u` is allowed to exceed `Q` at small `Q` (for instance `Q = 2^32` with `u = 2^127`), the ratio `Q / L(n, Q + u)` falls below `2^128` because `u` acts as a probability floor; proving a tight metered receipt `u = O(n)` rather than an arbitrary `2^64` placeholder is therefore required before claiming a uniform work-normalised bound across all `Q`.

## 4. Check 3: Exact named cryptographic assumptions for `K` and `A`

[CryptoAssumptions](model/Hypotheses.lean#L1132-L1139) currently contains only the three Poseidon2-24 assumptions (`OwnerNfPre`, `GeneralNullifierCR`, `FaerieSaltCR`). Direct inspection of [wallet/src/envelope_v2.rs](wallet/src/envelope_v2.rs) and [crates/aspis-pq-notes/src/xwing.rs](crates/aspis-pq-notes/src/xwing.rs) shows every primitive that enters the `K` and `A` hybrid transitions in [unlink/Combined.lean](unlink/Combined.lean#L59-L60):

1. **Recipient envelope (`encrypt_recipient_note_24`, `1,248` B, lines `243–282`):** X-Wing hybrid KEM (`X25519` + `ML-KEM-768`, `draft-connolly-cfrg-xwing-kem-11`, `XWING_HPKE_KEM_ID = 0x647a`, `ct = ct_M || ct_X` of `1,088 + 32 = 1,120` B, `ss` of `32` B via `SHA3-256` combiner), `kdf_salt = SHA-256("aspis:pq-notes:v2:w24:recipient-kdf-salt" || ctx_bytes || xwing_ct)`, `HKDF-SHA256(kdf_salt, ss, "aspis:pq-notes:v2:w24:recipient:aead-key-nonce", 44)` producing a fresh single-use `(key : 32 B, nonce : 12 B)`, and **ChaCha20-Poly1305** (RFC 8439) sealing the fixed `96`-byte `ASPN` plaintext with `16`-byte tag and `1,288`-byte `AAD = header (16 B, no view tag) || xwing_ct (1,120 B) || ctx_bytes (152 B)` (`81 + 6 + 1 = 88` Poly1305 16-byte blocks).
2. **Symmetric change and self-deposit envelope (`encrypt_change_note_24`, `152` B, lines `285–328`):** Does **not** invoke X-Wing. Draws a fresh `24`-byte CSPRNG `salt24`, computes `kdf_salt = SHA-256("aspis:pq-notes:v2:w24:change-kdf-salt" || ctx_bytes || salt24)`, runs `HKDF-SHA256(kdf_salt, change_key)` to expand both a plaintext 1-byte `view_tag` at `header[15]` (`"aspis:pq-notes:v2:w24:change:view-tag"`) and a fresh single-use `(key : 32 B, nonce : 12 B)` (`"aspis:pq-notes:v2:w24:change:aead-key-nonce"`), and seals the `96`-byte `ASPN` plaintext with **ChaCha20-Poly1305** under `192`-byte `AAD = header (16 B) || salt24 (24 B) || ctx_bytes (152 B)` (`12 + 6 + 1 = 19` Poly1305 blocks).
3. **Delivery digest (`delivery_digest_24`, lines `551–562`):** `SHA-256("aspis-delivery-digest-v1" || [rec_ct] || chg_ct)` is public post-processing of the ciphertexts and requires no separate assumption once honest ciphertexts are replaced by opaque equal-length bytes.

Two structural consequences follow directly from that code inspection. First, replacing honest `encrypt_change_note_24` envelopes with opaque uniform equal-length bytes requires an explicit **HKDF-SHA256 multi-user PRF assumption** in addition to X-Wing KEM and ChaCha20-Poly1305 AEAD, because `encrypt_change_note_24` derives both the visible 1-byte `view_tag` and the per-envelope AEAD key directly from the long-term `ChangeNoteKey`. Second, **multi-user IND-CCA of X-Wing** suffices only when the recipient identity of every transfer is public or identical across the two histories (as in `Swap.lean`); whenever two histories pay different honest recipients, hiding which public key `recipient_pk` received an `ASNE` v2 ciphertext also requires **key-privacy / anonymity (IK-CCA)** of X-Wing. Unlike X-Wing IND-CCA (which holds if *either* `ML-KEM-768` or `X25519` is secure), hybrid ciphertext anonymity requires *both* ciphertext components to be anonymous; because `ct_X` is an ephemeral X25519 public key independent of `pk_X`, X-Wing IK-CCA reduces to `ML-KEM-768` anonymity (Module-LWE) plus the `SHA3-256` combiner.

Following the owner's standard-assumptions policy (each assumption named, explicitly bounded, cited in the literature, and documented in Lean docstrings, matching [model/Hypotheses.lean](model/Hypotheses.lean#L235-L265)), I propose adding four named assumptions to an extended `EnvelopeCryptoAssumptions` structure alongside `CryptoAssumptions` (where `t` counts offline primitive work in the [WORK.md](WORK.md) unit, `u` counts honest users, `n_e` counts honest challenge envelopes, and `q_D` counts online decryption/scanning queries to honest wallets):

```lean
/-- Named standard cryptographic assumption: multi-user IND-CCA security of the
X-Wing hybrid KEM (`X25519` + `ML-KEM-768`, `draft-connolly-cfrg-xwing-kem-11`,
`crates/aspis-pq-notes/src/xwing.rs`). Under the hybrid IND-CCA theorem of
Barbosa, Connolly, Duarte, Kaiser, Schwabe, Varner, and Westerbaan (IACR CiC
2024, ePrint 2024/039, Theorems 1–2) in the `SHA3-256` ROM, distinguishing `n_e`
honest X-Wing shared secrets across `u` honest decapsulation keys from fresh
uniform 32-byte keys with at most `t` classical primitive calls and `q_D` online
decapsulation queries has advantage bounded by `xwingIndCcaBound u n_e t q_D`.
In the `t < 2^128` classical regime, X25519 SDH alone yields `O(n_e * t^2 / 2^252)`
while `ML-KEM-768` (FIPS 203 Category 3, `>= 180` classical bits) yields
`<= n_e * (t + q_D) / 2^180 + (t + n_e + q_D) / 2^256`. -/
def XWingMultiINDCCA {Ω : Type} (meter : EnvelopeMeter Ω) : Prop :=
  ∀ μ A u n_e t q_D, withinEnvelopeWork meter μ A u n_e t q_D →
    |probRealKem μ A - probRandKem μ A| ≤ xwingIndCcaBound u n_e t q_D

/-- Named standard cryptographic assumption: multi-user key-privacy / anonymity
(IK-CCA / ANO-CCA) of the X-Wing hybrid KEM (`draft-connolly-cfrg-xwing-kem-11`),
required only when two histories route transfers to different honest recipients.
Because `ct_X` in X25519 is unconditionally independent of `pk_X`, X-Wing
ciphertext anonymity reduces to `ML-KEM-768` IK-CCA / ANO-CCA under Module-LWE
in the ROM (Grubbs, Maram, and Paterson, EUROCRYPT 2022, ePrint 2021/708;
Xagawa, ASIACRYPT 2022, ePrint 2021/1323). Distinguishing `n_e` honest X-Wing
ciphertexts across `u` honest keys from recipient-independent ciphertexts within
`(t, q_D)` has advantage bounded by `xwingIkCcaBound u n_e t q_D`
(`<= n_e * (t + q_D) / 2^180 + (t + n_e + q_D) / 2^256` for `t < 2^128`). -/
def XWingMultiIKCCA {Ω : Type} (meter : EnvelopeMeter Ω) : Prop :=
  ∀ μ A u n_e t q_D, withinEnvelopeWork meter μ A u n_e t q_D →
    |probRealRecipientCt μ A - probOpaqueRecipientCt μ A| ≤ xwingIkCcaBound u n_e t q_D

/-- Named standard cryptographic assumption: multi-user PRF security of
`HKDF-SHA256` (Krawczyk, CRYPTO 2010, ePrint 2010/264; RFC 5869) as used in
`docs/v2-128/wallet/src/envelope_v2.rs` (`encrypt_recipient_note_24` lines 255–261
and `encrypt_change_note_24` lines 296–306). Distinguishing `(view_tag, key, nonce)`
derived from `u` independent 256-bit keys (`ChangeNoteKey` or uniform X-Wing `ss`)
across `n_e` distinct `(ctx_bytes, salt24)` or `(ctx_bytes, xwing_ct)` inputs
(charging `C(n_e, 2) / 2^192` for `salt24` repeats and `C(t + n_e, 2) / 2^256`
for `kdf_salt` SHA-256 collisions) from independent uniform bytes within `t`
primitive calls has advantage bounded by
`hkdfMultiPrfBound u n_e t := u * t / 2^256 + C(n_e, 2) / 2^192 + C(t + n_e, 2) / 2^256`. -/
def HkdfSha256MultiPRF {Ω : Type} (meter : PrfMeter Ω) : Prop :=
  ∀ μ A u n_e t, withinPrfWork meter μ A u n_e t →
    |probRealHkdf μ A - probRandHkdf μ A| ≤ hkdfMultiPrfBound u n_e t

/-- Named standard cryptographic assumption: multi-user IND$-CPA + INT-CTXT
(real-or-random authenticated encryption with decryption oracle) of
`ChaCha20-Poly1305` (Nir and Langley, RFC 8439; Procter, ePrint 2014/613;
Degabriele, Govinden, Günther, and Paterson, CRYPTO 2021, ePrint 2021/1007,
Theorem 1) as instantiated in `docs/v2-128/wallet/src/envelope_v2.rs` (`aead_seal`
and `aead_open`, lines 206–240). Each envelope derives a fresh single-use
256-bit key and 96-bit nonce encrypting one 96-byte `ASPN` plaintext with at most
`L_blocks = 88` Poly1305 16-byte blocks (`81` AAD + `6` plaintext + `1` length
for recipient envelopes; `19` blocks for change envelopes). For `n_e` single-use
envelopes, `t` offline ChaCha20-core evaluations, and `q_D` online decryption /
`scan_note_24` forgery attempts, distinguishing real ciphertexts and tags from
uniform 112-byte strings while rejecting tampered envelopes has advantage at most
`chachaPolyMultiAeadBound n_e t q_D := n_e * t / 2^256 + 8 * 88 * q_D / 2^106`. -/
def ChaCha20Poly1305MultiAEAD {Ω : Type} (meter : AeadMeter Ω) : Prop :=
  ∀ μ A n_e t q_D, withinAeadWork meter μ A n_e t q_D →
    |probRealAead μ A - probOpaqueAead μ A| ≤ chachaPolyMultiAeadBound n_e t q_D
```

Evaluating these bounds at the [UNLINK.md](UNLINK.md) operating point (`u <= 2^20`, `n_rec <= 2^20` recipient envelopes and `n_e <= 2^21` total envelopes across `2^20` transfers, `t = 2^96` offline work, and `q_D <= 2^20` online scanned envelopes) places every delivery term in the `128`-bit class alongside `L(2^20, 2^96) ≈ 2^(-66.415)` (**calculated**):

- `XWingMultiINDCCA` and `XWingMultiIKCCA` (`ML-KEM-768` Category 3 level): `<= 2^20 * 2^96 / 2^180 = 2^(-64)` under a conservative `n_rec`-factor hybrid loss (`160` work-normalised bits), or `2^(-84)` under a tight multi-user bound (`180` work-normalised bits).
- `HkdfSha256MultiPRF`: `2^20 * 2^96 / 2^256 + C(2^21, 2) / 2^192 + C(2^96, 2) / 2^256 ≈ 2^(-65)` (the `2^(-140)` key-search and `2^(-151)` `salt24`-collision terms are negligible; the SHA-256 `kdf_salt` birthday term `2^(-65)` sits at the same `2^128` SHA-256 birthday scale as [WORK.md](WORK.md)).
- `ChaCha20Poly1305MultiAEAD`: offline ChaCha20 key-search term `2^21 * 2^96 / 2^256 = 2^(-139)`, and online Poly1305 forgery term `704 * q_D / 2^106 ≈ 2^(-76.54)` at `q_D = 2^20` (`2^(-64.54)` at `q_D = 2^32`). Because Poly1305 clamps `r` to `106` bits, `q_D` must explicitly track online `scan_note_24` decryption attempts separately from offline computation `Q`.

As with `faerieSaltCR_refuted_unbounded` in [model/Hypotheses.lean](model/Hypotheses.lean#L279-L302), each of these four assumptions requires an explicit non-circularity check against an unbounded meter when formalised in Lean, together with a concrete reduction connecting them to `Hybrids.xWing` (`K`) and `Hybrids.delivery` (`A`) in [unlink/Combined.lean](unlink/Combined.lean).

## 5. Check 4: Fresh-key premise vs the V2 wallet's actual key derivation

Direct source inspection reveals a concrete mismatch between the fresh-key premise of [UNLINK.md](UNLINK.md) and the actual V2 browser wallet in `docs/v2-128/wallet/`:

1. **What `UNLINK.md` and `unlink/` require.** [UNLINK.md](UNLINK.md#L17) samples `n` independent uniform six-word spending-key prefixes and states that "the wallet draws a separate key for each of the `n` spends". In [unlink/Campaign.lean](unlink/Campaign.lean#L27), `Routing.ownerAt : Fin n ↪ Fin n` is an injection, and [unlink/Rows.lean](unlink/Rows.lean#L45-L52) (`same`) relies directly on `ownerAt.injective` to separate `(k, mid)` from `(l, mid)` for `k ≠ l`. In our referee probe (`probe_key_reuse_excluded`, Section 6), we proved that for every `n >= 2`, no `Routing n` can assign the same spending-key slot `0` to every spend (**proved**).
2. **What the V2 browser wallet actually does.** Inspecting [wallet/web/keys.js](wallet/web/keys.js#L1-L12), [wallet/web/page.js](wallet/web/page.js#L116-L140), [wallet/src/browser_flow_v2.rs](wallet/src/browser_flow_v2.rs#L99-L183), [wallet/src/note_format_v2.rs](wallet/src/note_format_v2.rs#L224-L251,L340-L434), and [wallet/web/flow-worker.js](wallet/web/flow-worker.js#L89,L126,L163) confirms that each wallet account derives **one static spending key** `nk = derive_identity_key_24(account_seed)` and **one static public `owner_key`** (`owner_key_from_nullifier_key_24(&nk)`, published in the user's `aspis1...` payment address and on chain in every `AS2D` v2 deposit):
   - In `note_format_v2.rs:366-378` (`construct_transfer_outputs_24`) and `note_format_v2.rs:411-423` (`construct_withdrawal_change_24`), a fresh random change key is drawn via `getrandom::fill` **only when `change_value == 0`** (a dummy unspendable change output). For **every positive-value change note (`change_value > 0`)**, both functions reuse `*self_nullifier_key` and `owner_key_from_nullifier_key_24(self_nullifier_key)`.
   - In `browser_flow_v2.rs:144-152` (`flow_notes`) and `180` (`flow_change`), and in `flow-worker.js:126, 163`, the wallet passes `identity.key` as both `input_nullifier_key` and `self_nullifier_key`, and `balance_v2.rs:321` recovers notes solely by matching `owner_key` against the account's static `identity.key` (plus any explicit `spending` list).
   - In addition, `hash_to_digest24` (`note_format_v2.rs:224-246`) expands the 32-byte `account_seed` via two SHA-256 blocks (`64` bytes) and maps `raw & 0x7fff_ffff` with `if masked == P { 0 }` rather than rejection sampling (introducing a `1 / 2^31` bias at `0` per limb, unlike V1's rejection-sampled `canonical_draw` in `crates/aspis-wallet/src/notes.rs:35-42`), and clamps `out[9] = 1` when `0`. While the first six limbs still draw from `256` bits of seed entropy (`> 186` bits), the distribution is not exact uniform `Fin 6 -> M` without accounting for the `<= 6 / 2^31` masking bias.

The wallet's reuse of one static account key has three direct consequences:

- **Correction to [SALT-OPTIONS.md](SALT-OPTIONS.md) Section 4 (Option A).** Line 53 of `SALT-OPTIONS.md` states that `docs/v2-128/wallet/` currently uses a fresh random change key per spend. Direct inspection shows that statement is true only for V1's `crates/aspis-wallet/src/notes.rs:127-140` (`generate_change`) and for V2's zero-value dummy change notes, and **false** for V2's positive-value change notes in `docs/v2-128/wallet/`.
- **Immediate exploitability of the frozen `V2-PIN-3` recipient leak against the V2 wallet.** Because the V2 wallet reuses the sender's static public `owner_key` on every positive-value change note, any transfer recipient who knows the sender's `aspis1...` address (or observed any `AS2D` deposit from the sender) already knows `pk_chg`, computes `s_chg = s_rec - d` (`pin3Consistency`), and enumerates `v_chg < 2^30` offline against `cm_chg` to learn the sender's exact change balance and input note value.
- **Required path to align D1 and the V2 wallet.** Because the V2 wallet reuses one static `nk` across all spends of an account, [UNLINK.md](UNLINK.md)'s `matching` and `combined` theorems do not apply to the V2 wallet as implemented. Closing that gap requires one of two concrete actions: (a) update `docs/v2-128/wallet/` to derive a fresh deterministic per-change spending key `nk_chg` from the account seed (for example via `HKDF-SHA256(change_key, "change-nk" || salt24 || ctx_bytes)` or by storing a per-note seed inside the `ASC8` v2 change envelope, which preserves single-seed fresh-device recovery while satisfying fresh keys and defending against single-key compromise), and switch `hash_to_digest24` to rejection sampling; or (b) prove a dedicated single-key D1 unlinkability theorem for uncompromised static `nk` (where `mid_i = mid_j` occurs only on a 4-limb input-salt prefix collision `s_in_i[0..3] = s_in_j[0..3]`, adding a `C(n, 2) / p^4 ≈ 2^(-85)` collision term at `n = 2^20`, while still leaving forward key-compromise unrolling unmitigated).

## 6. Check 5: Exact recomputation, clean capped recompile, and `#print axioms`

### 6.1 Independent exact rational recomputation

An independent Python script using `fractions.Fraction` and `80`-digit `decimal.Decimal` logarithms directly from the Lean definitions reproduced every numerical claim in [UNLINK.md](UNLINK.md) (**proved**):

- `p^6 = (2^31 - 1)^6 = 98,079,714,341,385,330,254,404,631,364,738,284,897,724,378,381,211,926,529`.
- `D(2^20, 2^96) = pin3PrivacyBound (2^20) (2^96) 0 0 ≈ 6.20900383964997759831 × 10^-40` (`-log2 = 130.242762`), strictly inside `(620,900 / 10^45, 620,901 / 10^45)`.
- `L(2^20, 2^96 + 2^64) = (12 * 2^20 * (2^96 + 2^64) + 1) / p^6 ≈ 1.01643953978171794253 × 10^-20` (`-log2 = 66.415037`).
- `L(2^20, 2^96 + 2^64) + 2 D(2^20, 2^96) ≈ 1.01643953978171794266 × 10^-20 < 101,644 / 10^25 = 1.01644 × 10^-20` (`2 D / L ≈ 1.2217 × 10^-19`).
- `Swap.lean` three-transfer example (`n = 3`, `t = q + 33`, `18` private calls and `15` fixed public calls before `q` adaptive queries): `L(3, q + 33) = (36 q + 1189) / p^6` (at `q = 0`, `1189 / p^6 ≈ 1.2123 × 10^-53`, `-log2 = 175.784467`; at `q = 2^96`, `2.9081 × 10^-26`, `-log2 = 84.830075`).

### 6.2 Clean capped recompile and `#print axioms` audit on `BUILD_HOST`

On `BUILD_HOST` under `BUILD_USER`, I created a fresh sibling directory (`unlinkref-audit-20261221`), staged all nine `docs/v2-128/unlink/*.lean` files from commit `96502b5d6fa` into `src/unlink/`, verified `0` pre-existing `unlink/*.olean` files across `lib/` and every upstream library directory on `LEAN_PATH` (using the pinned `fgred`, `work`, `model4`, `priv3`, Mathlib, and Aeneas caches with `Aeneas.olean` `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608` and pinned Lean `4.36.0-rc2`, commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`), and compiled every module sequentially inside its own `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` scope using `lean -j1 -M7000 -DElab.async=false` (**measured**):

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | `#print axioms` |
|---|---:|---:|---:|---:|---|---|
| `unlink/Public` | `0` | `1.61` | `4,498,944` | `0` | `86dd4f2dfd9f` | `4/4` standard (`labels`: `propext` only) |
| `unlink/Events` | `0` | `1.86` | `4,710,340` | `0` | `52effd1d103e` | `4/4` standard |
| `unlink/Distance` | `0` | `2.00` | `4,720,048` | `0` | `0cd5f6b9552b` | `2/2` standard |
| `unlink/Campaign` | `0` | `1.98` | `4,726,524` | `0` | `31b742e13563` | `2/2` standard |
| `unlink/Rows` | `0` | `2.35` | `4,725,992` | `0` | `5490698d963f` | `2/2` standard |
| `unlink/Bound` | `0` | `1.83` | `4,716,948` | `0` | `676a26ebd95e` | `3/3` standard |
| `unlink/Combined` | `0` | `1.77` | `4,736,292` | `0` | `567281092ca0` | `3/3` standard |
| `unlink/Swap` | `0` | `1.94` | `4,721,912` | `0` | `16a9bb82bb80` | `3/3` standard |
| `unlink/Limits` | `0` | `1.78` | `4,726,364` | `0` | `c9010c9864d7` | `4/4` standard |
| **Total (`9` targets)** | **`0`** | **`17.12`** | **`4,736,292`** | **`0`** | **`9/9` match `checks.tsv`** | **`27/27` match `axioms.tsv` (standard only)** |
| `unlink/RefProbe` (referee) | `0` | `1.73` | `4,723,844` | `0` | `94ebe82c5d28` | `5/5` standard (`0` warnings, `0` `sorry`) |

Passing the nine fresh build-host logs to `python3 -B docs/v2-128/unlink/audit.py --logs` exited `0` (`9 checked files, 27 axiom reports, standard axioms only`, **measured**), matching every source digest, declaration name, and axiom list in [unlink/checks.tsv](unlink/checks.tsv) and [unlink/axioms.tsv](unlink/axioms.tsv) identically.

In the same capped workspace, the standalone five-lemma referee probe `unlink/RefProbe` (`1.73 s`, `4,723,844 KiB` peak RSS, `0` swaps, `0` warnings, standard axioms only, **measured**) proved: `probe_publicDistance_trivial` (`X = Unit` suffices for `1 <= ε`), `probe_u128_violates_regime` (`IsEmpty (Budget c (2^96 + 2^128) k)`), `probe_regime_max_loss` (`loss (2^20) (2^128 - 1) < 43656 / 10^15`), `probe_key_reuse_excluded` (no `Routing n` with `n >= 2` can assign every spend to slot `0`), and `probe_pin3_offset_recovery` (`offset true sk s_in - d = offset false sk s_in`).

## 7. Verdict and scope conditions

I recommend **ACCEPT-WITH-SCOPE** for [UNLINK.md](UNLINK.md) and `docs/v2-128/unlink/` at commit `96502b5d6fa` as the model-level ideal-permutation D1 spend-unlinkability theorem under fresh keys and the `V2-PIN-3` recipient change-commitment consistency theorem. Six explicit scope conditions apply:

1. **Clarify `publicDistance` vs `pin3Consistency`.** Downstream summaries must report `publicDistance` as the expected visibility of a transaction's own published output commitments across all UTXO pools rather than a protocol defect, and keep it distinct from `pin3Consistency` (the real `V2-PIN-3` recipient-side salt leak that D1 removes).
2. **Wallet key-derivation mismatch (`docs/v2-128/wallet/`).** Because the V2 browser wallet reuses one static account spending key and public `owner_key` across all deposits and positive-value change notes, [UNLINK.md](UNLINK.md)'s fresh-key theorem does not cover the current V2 wallet, and the `V2-PIN-3` recipient leak is immediately exploitable whenever a recipient knows the sender's address. Adopt per-change deterministic key derivation (with rejection-sampled M31 limbs) or prove a single-key D1 unlinkability theorem, and correct the contrary statement in [SALT-OPTIONS.md](SALT-OPTIONS.md) Section 4.
3. **Replace the `u = 2^64` placeholder with a metered receipt.** Prove a concrete `O(n)` primitive-call receipt for simulated paths rather than using an arbitrary `u = 2^64` parameter, and always enforce `t = Q + u < 2^128`.
4. **Formalise the named `K` and `A` envelope assumptions and hybrid reductions.** Add `XWingMultiINDCCA`, `XWingMultiIKCCA` (for recipient-hiding histories), `HkdfSha256MultiPRF`, and `ChaCha20Poly1305MultiAEAD` (tracking online `scan_note_24` queries `q_D` separately for the Poly1305 `2^106` term) to the cryptographic assumptions, prove non-circularity, and discharge `Hybrids.xWing`, `Hybrids.delivery`, and `Hybrids.implements`.
5. **D1 STARK simulator and frozen pin.** `Hybrids.transcript` currently reuses `pin3PrivacyBound` (`V2-PIN-3`, `211` active rows) as a premise; adopting D1 requires cutting a frozen D1 pin (`V2-PIN-4`), certifying the `254 × 809` helper minor and `215`-active-row simulator, and enforcing UTXO ledger validity on both histories.
6. **Ideal permutation vs concrete Poseidon2-24.** The `(12 n t + 1) / p^6` bound holds in the ideal-permutation model for `t < 2^128`; quantitative resistance of the fixed 30-round Plonky3 `0.6.1` Poseidon2-24 permutation remains an external cryptographic assumption.

## Where this comes from

Audited on branch `v2-128-unlinkref` at base commit `96502b5d6fa` ([UNLINK.md](UNLINK.md), `docs/v2-128/unlink/`), verified against frozen `V2-PIN-3` ([V2-PIN-3.md](V2-PIN-3.md), `pin_check3.sh`), [SALT-OPTIONS.md](SALT-OPTIONS.md), [WORK.md](WORK.md), [REFEREE-WORK.md](REFEREE-WORK.md), [PRIV3.md](PRIV3.md), [REFEREE-PRIV3.md](REFEREE-PRIV3.md), [FGRED.md](FGRED.md), [REFEREE-FGRED.md](REFEREE-FGRED.md), [model/Hypotheses.lean](model/Hypotheses.lean), `docs/v2-128/wallet/src/{envelope_v2,note_format_v2,browser_flow_v2,balance_v2,local_payment_v2,pq_address_v2}.rs`, `docs/v2-128/wallet/web/{keys,page,flow-worker}.js`, and `crates/aspis-pq-notes/src/{xwing,kdf}.rs`. All Lean `4.36.0-rc2` (`b35cb10cf2ce`) compilations ran sequentially in an isolated sibling workspace on `BUILD_USER@BUILD_HOST` inside individual `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` user scopes (`-j1 -M7000 -DElab.async=false`, `Aeneas.olean` `1847435c5582`, `0` swaps).
