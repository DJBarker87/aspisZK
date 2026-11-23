Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN` (round 191's `RR_end_collision_partition_N`, here restated over the round 196 fixture in `AspisRR196_191End`).
Terminal-arm target (the `terminal` hypothesis of the consumer, the mass of `Round170.chargedTerminal` at `N` calls): NOT proved. The chain from `chargedTerminal` to `terminal_three_term_N` for `N` trees was not started beyond the scoping below.
`n <= 256` scope: REMOVED for the Outside term and its plug into the consumer. The fixture derivation now has no call counter, so the scope is replaced by a seed-collision term charged once.

# Round 196

Twenty-four new modules under `lean/refine/` (`AspisRR196_*`); no earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries. Status: target not yet established.

## Item 1: how the real client separates distinct calls (read, not proved)

Pinned client source `aee17fea8c4`, `crates/aspis-prover/src/state_only_entropy.rs`. Per attempt the leaf-salt seed is fresh operating-system entropy, 32 bytes, with no counter:
- line 392: `entropy.fill(bytes.as_mut())?;` (64 bytes, in `generate_for_mask_nonce_with_entropy`)
- line 397: `leaf_salt_seed.copy_from_slice(&bytes[32..]);`

The salt of leaf `leaf_index` of tree `tree_tag` is a hash of exactly these inputs (`derive_pool_v1_leaf_salt_with_digest`, lines 802 to 807):
```
LEAF_SALT_DOMAIN,
&attempt_binding,
&self.mask_nonce,
&[tree_tag],
&leaf_index.to_le_bytes(),
self.leaf_salt_seed.as_ref(),
```
The mask nonce is the public account key of the attempt (`crates/aspis-r1-cost-probe/src/RealR1_publication.rs`, lines 40 to 42: `let nonce = self.keys[k];` then `StateOnlyAttemptSecrets::generate_for_mask_nonce_with_entropy(nonce, &mut self.entropy)`).

`CallKeys` is not present at `aee17fea8c4`; it is in the wallet source at `b6603e5b334`, `crates/aspis-wallet/src/upload.rs`: line 47 `rng.fill(&mut *base_secret)?;` (fresh base key of the call), line 57 `rng.fill(&mut *draw)?;` (one fresh 32-byte draw per candidate key, eight per call), line 61 `keys[i] = Pubkey::create_with_seed(&base, seed, &program)`, line 64 `if keys[..i].contains(&keys[i]) {` (distinct within a call only); `crates/aspis-wallet/src/spend.rs` lines 99 to 103: `charge_call(&mut self.remaining_calls)?;`, `self.calls += 1;`, `let call = CallKeys::fresh(upload_program, retain)?;`, `let keys = call.keys;`. These draws feed the public mask nonces; the leaf-salt seed is the separate draw above.

Answer: NO call counter of any width enters the derivation. Distinct calls differ by the fresh per-attempt 256-bit seed and, in the real hash input (not in the model's address), by the public mask nonce and the attempt binding. The decision rule of the brief therefore applies: distinctness across calls rests on the seed, and injectivity is replaced by a seed-collision event.

Relation of the model to the source, as read here: the fixture's derivation address is `privateTag 6 ++ position salt ++ seed ++ pool binding`. It keeps the position and the seed and omits the public attempt binding and mask nonce, so whenever two real derivation inputs coincide the model addresses coincide (a coincidence of real inputs forces equal position and equal seed). The model's collision event therefore contains the real one. Not modelled: several attempts in one call each draw their own seed (the model has one seed per call). The attachment of the model to the source is NOT proved; this is a reading of the code.

## Item 2: fixture aligned, scope removed (proved)

Fixture (`AspisRR196_191Fixture`): `baseN a` has instance identifier `(a, 0)` and no call byte in its salt (Fixture:52); `deriveN` is unchanged in form. `deriveN_inj` (Fixture:74): `deriveN tape a i = deriveN tape b j` with `i, j < 262144` implies `i = j` and `tape a = tape b`, for every tape and every pair of calls. Round 191's `deriveN_injective` (needs `a, b < 256`) is not carried; round 191's mismatch module (the fixture equals round 168's derivation for calls 0 and 1) is not carried, and no equality with round 168's two-call campaign is claimed for this fixture.

The honest-code statements of round 191 to 195 (provider, law, source budget, classification, log shape, block structure, classification of visited calls, seed independence, prefix and oracle invariance, `outside_reduce`) were re-compiled unchanged in form over the new fixture: modules `AspisRR196_191Run`, `_192Shape`, `_193*`, `_194*`, `_195Congr`, `_195Blocks`, `_195Reduce`, `_195Outside` (copies of the round 191 to 195 modules with module and namespace names changed; the Lean text of the proofs is unchanged there). The round 195 modules whose proofs used the call byte are re-proved:

- `GoodTape n t` (Presample:53): the first `n` seeds of the tape are pairwise distinct. `addrFin_inj` (Presample:65): for a good tape all `n * 262144` derivation addresses are distinct. `Ktau_at` (Presample:79) now carries `GoodTape n (tapeOf tau)`.
- `average_lazy_eq` (Presample:104), `average_mass_le` (Presample:139): `mean_t (if GoodTape n (extTape t) then mass (genN (extTape t) C D) Ev else 0) <= eps` follows from `forall H, mean_tau [GoodTape n (tapeOf tau) /\ Ev (run (Ktau H tau) (genN (tapeOf tau) C D))] <= eps`. No bound on `n`.
- `deriveN_inj2` (Revert:25) for two tapes; `Hh_update` (Revert:82) and `What_update` (Revert:139): the reverted view does not depend on coordinate `m` as long as the tape before and after the change has distinct seeds.
- `freeSeed` (Arms:69), `tauRef`, `good_tauRef` (Arms:97), `Wref`, `What_eq_Wref` (Arms:128): a seed of coordinate `m` different from all other seeds is chosen from the other coordinates alone (`Classical.epsilon`); the view under the tape with coordinate `m` replaced by it equals the view on every good tape and is independent of coordinate `m` by construction. `arms_bound` (Arms:137): for every `n`, call `m`, background oracle `H` and `Q` with `forall H' t, |(viewN t H' C m).1| <= Q`: `mean_tau [GoodTape n (tapeOf tau) /\ (hitA \/ hitB)] <= (Q + 262144 * Q) / 2^256`.
- `pair_collision` (Seeds:19): two fixed calls draw equal seeds with mass at most `1/2^256`. `seeds_not_injective` (Seeds:42): `mean_t [not Injective t] <= C(n,2)/2^256` for every `n` (union over the pairs `a < b`; card of the ordered pairs from Mathlib `Fintype.card_product_filter_lt`).
- `pointwise_outside` (End:30), `average_outside` (End:93): `mean_t (if GoodTape n (extTape t) then mass (genN (extTape t) C D) (Outside2 D) else 0) <= sum_{m<n} (Q m + 262144 * Q m) / 2^256`, premises: budgets `Q m` on the log entries of every origin before call `m`, valid for every oracle and tape.
- `average_outside_target` (End:105): `Round154.AverageOutsideTarget (fun t => genN (extTape t) C D) D (sum_m (Q m + 262144 * Q m)/2^256 + C(n,2)/2^256)` for every `n`, over ALL tapes (a tape with a repeated seed has mass at most 1, `Round154.Toy.mass_le_one`).
- `weakMass_le_one` (Plug:24). `RR_end_collision_partition_N_average` (Plug:35): for every `n`,
  `mean_t weakMass (erase (genN (extTape t) C D)) <= mean_t (if Injective t then lazyMean (erase ..) emptyTable (coinScore (FreshKS (own ..))) else 0) + (Q_H + QSc n + 1111) * (C(264,22)/C(262144,22)) + eps_terminal + collisionEps Q + sum_m (Qv m + 262144 * Qv m)/2^256 + C(n,2)/2^256`.

Charging table (extends round 170's): the seed-collision term `C(n,2)/2^256` is a coincidence of two uniform 256-bit seed draws of the honest wallet, not the compression collision charged by `collisionEps Q`; it is added once, as its own term. The mass of the tapes it covers is counted in this term only: the Outside and FreshKS terms are restricted to tapes with distinct seeds, and the terms of the consumer are not otherwise changed.

Before and after for the plug: round 195's per-tape premises (`honest`, `budget`, `advBudget`, `inventory`, `terminal`) were `forall t`; they are now `forall t, Injective t -> ...` (weaker); `eps_terminal >= 0` is new (a bound is a nonnegative number; it follows from `terminal` whenever a good tape exists); the FreshKS mean is taken over the good tapes (zero elsewhere); the conclusion gains `C(n,2)/2^256`. This is a different theorem from round 195's, valid without `n <= 256`; it is not claimed to imply round 195's.

No counterexample was found. No statement was corrected apart from the scope, the added term and the restriction of the per-tape premises to tapes with distinct seeds.

## Item 3: terminal arm for `N` calls (NOT proved; where this round stopped)

Not started beyond scoping: `terminal_three_term_N` (round 191) is generic in the census and its marginal premises are proved only on the independent product carrier. The chain from `Round170.chargedTerminal` to it is the generalisation of rounds 173, 174, 180 and 186, whose modules fix two trees (`Fin 2`, `Round168.Fixed.campaign`, `leafAt`, `eligible`; about 4,100 lines). Each of those has to be re-stated for the `N`-call experiment `genN` over the new fixture. This round stopped at the end of item 2.

Obligation list after round 196:

1. to 8. as after round 186.
9. as after round 191; the terminal-arm mass bound for `N` calls OPEN (chain from `chargedTerminal` for `N` trees not started).
10. as after round 186.
11. DONE for every `n` (model): `average_outside_target` with the seed-collision term; `n <= 256` removed. OPEN: adversary-only constant (honest simulator reads are not derivation addresses; honest entry count).
12. as after round 189.
13. as after round 191; `RR_end_collision_partition_N_average` over the round 196 fixture DONE conditionally on the per-tape premises for tapes with distinct seeds; FreshKS at `N * 786,507 + Q_H` OPEN.
14. as after round 191 (honest-run classification, first-read budget and fresh-salt inventory OPEN for `N` calls, now over the new fixture).
15. NEW, attachment: the model derivation address omits the public attempt binding and mask nonce and has one seed per call; show that the real derivation inputs coincide only if the model addresses do, and treat several attempts per call.

## Hypotheses

`budget : forall H' t m < n, |(viewN t H' C m).1| <= Q m` (a count of log entries; it bounds how many queries are made and constrains no query). `h_eps : 0 <= eps_terminal`. The per-tape premises of the consumer for tapes with distinct seeds, as listed above. No structure carries a conclusion; no other premise is taken. Satisfiability of `budget` is argued, not compiled, as in round 195.

## What is not claimed

The terminal-arm mass bound; the adversary-only Outside constant; FreshKS at the `N`-call trace length; any statement about the real program or the real hash inputs; a bit figure. The round 191 to 195 results about the old fixture are unchanged; they are not claimed for `n > 256`. Redirect resistance of observed proofs is not established.
Out of scope: the real program; any bit figure.

## Validation and receipts

Entry revision `755177d29512f638da2180ad2fb0c5124d969018`; `origin/future-version` already contained in the branch. Each module compiled in the X20 environment from the committed source (hash in the receipts), `lean -j1 -M7000 -DElab.async=false`, one capped scope (8 GiB max, 6 GiB high, no swap) per compile, in dependency order; each compile is both the check and the object emission. Receipts: `RR-LEAN-ROUND196-RECEIPTS.json`; path list `RR-LEAN-ROUND196-LEAN-PATH.txt`, sha256 `d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`. Only propext, Classical.choice and Quot.sound occur in the `#print axioms` outputs. Raised limits: none.

Earlier attempts against changed sources are not receipts: `rr-r196-191Fixture-a1` (the first fixture compile; the committed fixture differs only in its header comment, recompiled as `-b1`), `rr-r196-191Run-a1` (missing opening of the round 191 namespace), `rr-r196-195Arms-a1` to `a5` (a recursion-depth failure, repaired by stating the inner bound at `Wref`), `rr-r196-Seeds-a1` to `a4` (a decidable-instance unification, repaired by summing the pair events directly) and two scratch bisection compiles of unfinished variants (`rr-r196-tmp-1` to `rr-r196-tmp-6D`). No proof was rerun with larger limits.

Status: target not yet established.

landing check exits 0
