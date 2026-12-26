# Key release (client R10): privacy and completeness statements

Status: the combined privacy headline at the key release is 130.24 bits, the transcript term, which is the minimum of the transcript term (130.24 bits) and the HKDF key-tree and change-salt terms (about 157.8 bits). Bits are as Zcash and StarkWare count them (owner, 21 December): per proof, each primitive at its standard level, work over advantage. What is proved in Lean, what is assumed, and what is only argued are separated below.

Base. Branch `v2-128-keysproof` is the archive `128-bit` branch (RELEASE1 replay green) merged with the wallet key release (`v2-128-keys`, client R10 candidate, `pin_check16`). Everything targets V2-PIN-5.

## 1. Pins and closure (item 1)

* `pin_check5.sh`: 38 of 38 locally (41 of 41 on the build host, where the replay-only checks also run). `pin_check16.sh`: 8 of 8.
* `xclient/closure_check.py`: 419 closure files identical between the emission input and the worktree. `git diff` of `crates/`, `Cargo.toml` and `Cargo.lock` against the RELEASE1 base shows only `Cargo.lock` (+43 lines: `argon2` and its dependencies, none of them in the emitted build). None of the 44 translated functions in `xclient/functions.tsv` changed, so nothing was re-emitted.
* `xclient/candidate.sha256` still carries the old `Cargo.lock` hash. `pin_check16` does not read that line and passes. The line is stale and was not regenerated.
* `release1/step_pins.sh` now runs `pin_check5`, `pin_check16` and `closure_check.py`. `pin_check15.sh` fails by design on this tree (the R10 client files differ from the pin-15 inputs) and was removed from that step.

## 2. Key tree, resolver and viewing keys (item 2)

Files: `keysproof/KeyTreeModel.lean`, `KeyTreePrf.lean`, `KeyTreeBound.lean`. HMAC is an abstract `H : Bytes -> Bytes -> B32`; the model follows `v2-browser-wallet/src/keys_v2.rs` (domain strings `aspis:v2:keytree:v1:*`, `ISSUE_BASE = 65536`, `GAP_LIMIT = 20`).

Proved (axioms: propext, Classical.choice, Quot.sound only; see section 7):

* `resolve_sound`, `resolve_address_complete`, `resolve_issue_complete`, `resolve_change_complete`. The resolver tries the deposit table, then the issue table, then the change key. A returned key has the note's owner image, and every note whose owner image is in a table is found.
* `chain_found`, `stable_closed`. A chain of received notes whose index gaps are at most `GAP_LIMIT` is found after as many passes as the chain has notes, and a window that stops growing is closed.
* `issue_is_address`. The issue range overlaps the deposit range `[0, 2^20)` from index 65,536. Issued address `k` is by definition address `ISSUE_BASE + k`, so the two derive the same key and no note is lost; the overlap is recorded here because the code comments describe the ranges as disjoint.
* The distinctness of the HKDF info strings (`u32le_inj`, `sKey_ne_sView`, `iXwing_ne_iChange`, `addr_ne_chg`, `addr_ne_tag`, `chg_ne_tag`), which is the injectivity premise of the PRF statement.
* `tree_indist` (before: no statement; after below). Under `HkdfPrf W H`, the children of `PRK_s` under pairwise distinct labels (address seeds, change seeds, tag key), the X-Wing seed and the change-envelope key of a uniform master are indistinguishable from independent uniform values for tests of the budget class `W t`, with advantage at most `epsTree`, the sum of seven hops, each at most `epsPrf (t + c_i) n_i`. Hops: master to `PRK0` (dual PRF), `spend_root` (PRF), `(PRK_s, PRK_v)` (dual PRF, labels `aspis:v2:keytree:v1` and `...:view-salt`), `view_root`, `PRK_vv`, the X-Wing and change-envelope keys, and the children of `PRK_s`.
* `view_keys_reveal_no_spend_seed`. A test holding the whole viewing material (X-Wing seed, change key, tag key, the owner images of all address seeds) and returning a key with the owner image of a chosen address seed wins with probability at most its probability against independent uniform seeds plus `epsTree`. An incoming-viewing-key holder is the special case that ignores the tag key. Distinct indices give independent-looking keys by the same theorem (the label family is `Function.Injective`).
* `epsTree_op`: the key-tree advantage is at most seven times the HKDF-SHA256 PRF advantage `epsPrf`. With attacker work `2^96`, per-hop reduction overhead at most `2^40` and at most `2^21 + 1` children of `PRK_s`, work over `epsTree` exceeds `2^157` (stated as `2^157 * epsTree < 2^96`).

Assumed:

* `HkdfPrf W H` (the owner's 13 December HKDF-SHA256 PRF key-independence assumption, as a named `Prop`, not an axiom). Fields: HKDF-Expand is a PRF in the PRK slot and HKDF-Extract is a dual PRF in the IKM slot, one output and many outputs, with labels pairwise distinct. Bound: `epsPrf t n = t/2^256 + (n(n-1)/2)/2^192 + ((t+n)(t+n-1)/2)/2^256`, the form of `hkdfMultiPrfBound` with one user. Citations: RFC 5869 (HKDF), Bellare, CRYPTO 2006 (HMAC as a PRF), Bellare and Lysyanskaya, CRYPTO 2015 (multi-key PRF). `W` is an abstract family of test classes by work; the statement is false for an unbounded class, so it is a belief about HMAC-SHA256 at the stated budgets and not a theorem.
* Closure judgments (`TreeClosure`, `hA`, `hB`, `hC`): composing a budget-`t` test with the rest of the construction costs at most `c_i` more work. They are stated, not proved. The estimate `c_i <= 2^40` is an estimate.

Gaps between model and wallet, retained:

* The model fixes the label schedule before the experiment, so the non-adaptive PRF statement suffices there. The wallet chooses labels (address index, change salt) as it runs. The correspondence between the two is not proved.
* `dk` (`derive_identity_key_24`) is a SHA-256 counter-mode stream with rejection sampling from a 256-bit seed into about 2^310 keys. Uniformity is computational. It is covered by the same owner row; no separate derivation is given.
* Spends by wallets older than R10 carry random salts, not tags.

## 3. Privacy with HKDF-derived change salts (item 3)

Files: `keysproof/PrivacyTree.lean` (generic) and `keysproof/RealWalletTree.lean` (instantiation at `RealWallet10`).

Before. `real_wallet_privacy10`: `Close E.observed E.simulated privacyLimitWithSeed`, with `privacyLimitWithSeed = 620901/10^45 + 1/2^211` (about `2^-130.24`). Wallet keys are `uniformOfFintype (Keys h)`, and the observation contains the STARK transcript, the keys and the execution. Change envelopes and their salts were not in the observation.

After. `privacy_tree_of_close` (with `hpriv` equal to that conclusion; it is the second component of `real_wallet_privacy10`). For every test `k` in `W t`, the real observation (transcript, execution, keys derived from a uniform master through the tree, and the 24-byte change salts `tag24 tag_key (input commitment)`) and the simulated observation (the simulator's transcript with independent uniform 24-byte salts) differ by at most

`epsTree (t + cA) c (h + 1) + epsDk + epsPrf (t + cC) n + privacyLimitWithSeed`.

Hypotheses added to those of `real_wallet_privacy10`: `HkdfPrf`; pairwise distinct labels; the closure judgments `hA`, `hB`, `hC`; `dkprg` (the identity-key generator maps uniform seeds to uniform keys within `epsDk`); distinct spends have distinct input commitments (`hcm`). The proof is a five-term hybrid: tree (`tree_indist`), seeds to keys (`dkprg`), tag key to `n` independent uniform 32-byte strings (`prfN` with labels `tagInfo (cm v i)`, injective by `tagInfo_inj`), truncation of a uniform 32-byte string to 24 bytes (`uniform_trunc`, proved by an explicit equivalence), and the transcript bound. Nothing in the premises of `real_wallet_privacy10` changed.

What the new theorem does not say: "tags of two different commitments differ" is only a PRF-term statement (about `C(n,2)/2^192`); Lean proves only that the HMAC inputs are distinct.

## 4. Behaviour changes without a Lean statement (item 4)

| Change | Status |
|---|---|
| `encrypt_change_note_24` | Wrapper that draws a random 24-byte salt and calls `encrypt_change_note_24_with_salt`. The Lean envelope model `unlink/Envelope.lean` (`encryptChangeNote24`) already takes the salt as an argument, so `_with_salt` is its Rust counterpart and the wrapper is the uniform case. Outside the 44 translated functions; correspondence is by inspection, as before. |
| `HostPrepareHost24` (`spent_tag`, `seal_change`) | Host callback that chooses the change salt (tag or random). The proved client theorems quantify over arbitrary callbacks (`Runtime.Callbacks`) under their publication contract; the callback body is outside the translated closure. The tag case is the case modelled in section 3. |
| `parse_payment_24` | JSON parsing in the wallet crate, upstream of the translated `client_wallet` functions. New optional `spent_tag_key` computes `history_v2::spent_tag`, which is `tag24` of section 3 (HKDF-Expand with the tag key as PRK, info `aspis:v2:spent-tag || input commitment`, first 24 bytes). Not on the proved path. |
| `flow_balance`, `flow_balance_tree` | Wallet scanning and balance; no Lean statement existed. The key lookup they perform is modelled by `resolve` (section 2); the rest is outside the proof boundary. |
| `flow_notes_keyed`, `flow_change_keyed`, `construct_*` with a separate change key | These choose the owner key of the change note. The privacy and completeness theorems quantify over all note openings, so any key is covered. The independence of the change key from the input key is `tree_indist` with `addr_ne_chg`. |

## 5. Privacy bits

Bits are work over advantage for a test of work `t`, with each primitive at its standard level. Work `t = 2^96`, overhead at most `2^40` per hop, `2^21 + 1` children of `PRK_s`.

| Term | Bits | Basis |
|---|---|---|
| Transcript (`privacyLimitWithSeed`, the old headline) | 130.24 | proved in Lean |
| Key tree: advantage at most 7 times the HKDF-SHA256 PRF advantage `epsPrf` | above 157 | `epsTree_op`, proved; the PRF bound is the cited one (section 2) |
| Tag hop (`epsPrf` with `n <= 2^20` outputs) | about 161 | calculation from `epsPrf` |
| Key tree plus tag hop, together | about 157.8 | calculation |
| Identity-key generator `epsDk` | parameter of the theorem; in the random-oracle model of SHA-256 the advantage is `N * t / 2^256` with `N = 2^21`, far above 128 bits | stated, not derived |
| **Combined headline** | **130.24**, the minimum | |

The combined observation (transcript, keys and change-envelope salts) therefore has the same headline as before, 130.24 bits; the key-release terms add no loss below it. The tag-collision statement and the other model-to-wallet gaps are listed in sections 2 and 3.

## 6. Completeness (item 5)

`COMPLETE.md` states completeness for one payment from a fresh wallet, with a uniform 32-byte prover seed (`prove_f5w24_with_master_seed`; in the browser, `prove_f5w24_with_nonce_store` with a CSPRNG seed per attempt, `browser_payment_v2.rs`). That seed is separate from the key-tree master: the tree supplies the note keys (inputs to the prover) and nothing is derived from the tree for the prover. The completeness theorems quantify over all valid note openings and the pinned witness, so a derived key is one instance of a quantified variable, and the statement is unchanged. The key-tree seed modes (random, passphrase plus signature) all end in the 32-byte master, which does not enter the completeness statement. `resolve_*_complete` (section 2) is the new statement that the wallet finds the notes it owns. The open items of `COMPLETE.md` (a numerical bound on `HonestCollision` and `SeedRejected`, removal of `TransitionOK`, a joint satisfier) are unchanged by R10 and remain open; the completeness headline is not restated.

## 7. Replay and axioms (item 6)

Focused compiles (each module in a fresh object directory on the build host, cap `MemoryHigh=6G`, `MemoryMax=8G`, swap 0): `KeyTreeModel`, `KeyTreePrf`, `KeyTreeBound`, `PrivacyTree` compile with no `sorry` and standard axioms only (propext, Classical.choice, Quot.sound; `u32le_inj` uses propext and Quot.sound only). `RealWalletTree` imports `RealWalletCoupling10` and compiles over the cone objects only.

Coherent replay: `release1/replay.sh` with the new `keys_build` step (`release1/step_keys.sh`, `keysproof/audit_keys.py`), one run from an empty work directory on the build host, each Lean process in its own `systemd-run` scope with `MemoryHigh=6G`, `MemoryMax=8G`, swap 0, two workers. Source revision `0aff8f01a66529659443f93a0375204bd0566de6` (the later commits change documentation and result tables only). Every step exited 0 (`env`, `pins`, `pin5_base_stage`, `pin5_base_build` 2,420 s, `main_stage`, `unify_preflight`, `unify_build` 5,321 s, `complete_build` 291 s, `keys_build` 9 s, `collect`). `collect.py`: 2,786 module receipts (the 2,781 of RELEASE1 plus the five key modules), 0 failures, 0 swaps, maximum per-module peak RSS 7,191,108 KiB (7.0 GiB, below the 8 GiB cap), 45 of 45 `auditfix/axioms.tsv` rows reproduced, the union of axioms over all 177 audited declarations is 89 names, the same as RELEASE1, so the key proofs add no axiom. The nine stale-source hashes of `unify_preflight` are identical to `release1/results/stale-source-hashes.txt`. Per-module receipts (exit, wall time, peak RSS, swap, source hash) for the key modules are in `keysproof/runs.tsv`; the 17 audited key declarations are in `keysproof/axioms-keys.tsv`.

Axioms of the key declarations: every resolver, label, tree, bound and privacy declaration prints propext, Classical.choice and Quot.sound only (`u32le_inj`: propext and Quot.sound). `observed_eq` and `privacy_tree_of_close` additionally print the four Aeneas externals `solana_pubkey.Pubkey`, `alloc.rc.Rc`, `core.cell.Ref`, `core.cell.RefCell`, which come from the imported `RealWallet10` definitions and are inside the 89-name union. No `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`. `HkdfPrf` is a hypothesis, not an axiom, so it does not appear in the lists; it is the one named cryptographic assumption added to the premises of `real_wallet_privacy10`, together with the `dk` generator premise `dkprg`.

## 8. Open items

1. Adaptive label schedule (section 2) and the paid closure judgments; the estimate `c_i <= 2^40` is not proved.
2. `epsDk`: a derivation for SHA-256 counter mode with rejection sampling, or an explicit owner statement of its rate.
3. A Rust-to-Lean refinement for `keys_v2.rs`; the Lean tree is a model checked against the source by inspection.
4. A deposit address can coincide with an issued address after 65,535 deposits (section 2); nothing is lost, but the comment in `keys_v2.rs` does not say so.
5. `xclient/candidate.sha256` carries a stale `Cargo.lock` hash.
