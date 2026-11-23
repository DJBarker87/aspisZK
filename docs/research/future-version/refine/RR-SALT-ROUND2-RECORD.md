# RR-SALT round 2: a real-shaped fixture with attempt and family coordinates

Status: target not yet established. Redirect resistance of observed proofs: not established.

Obligation note. This round advances RR obligation 15 (transport from the real per-attempt salt derivation to the model): item (1) is closed at the level of the address fixture and the seed laws; item (2) is proved only for the seed-guess and address-touch arms, conditional on a view-invariance premise that is not discharged for the real run; item (3) is not reached. It does not touch obligations 13 and 14.

Source revision of the compiled tree: c22f75e4a308963fdd818ead214c9216897be462 (round 1 lead review). New files only: `lean/refine/AspisRRSalt2Fixture.lean` and this record with its receipts. No earlier file, premise or theorem changed. Nothing constrains what the adversary submits or queries. No bit figure is derived. Out of scope: the real program.

## What was proved (module `AspisRRSalt2Fixture`, namespace `AspisRR.RoundSalt2`)

Fixture. A coordinate is `(call m : Fin n, attempt k : Fin 8, family f : Fin 3, index i : Fin 262144)`. `Draws n` holds, per `(m,k)`, a public binding, a public mask nonce and a seed. The real address `realAddr d (m,k,f,i)` is `Round121.saltFrame binding nonce (famTag f) (idx32 i) seed`, the 138-byte input `dom ++ binding ++ nonce ++ [tag] ++ le32 i ++ seed`; `famTag` is 0x71, 0xf1, 0x72. `saltFrame_eq_realInput` (by `rfl`) identifies it with round 1's `realInput`.

1. `realAddr_injective`: if the `8n` attempt seeds are pairwise distinct (`Function.Injective (attemptSeed d)`), `realAddr d` is injective on all four coordinates (from `Round123.salt_fields`, the field-by-field form of `realInput_inj`).
2. `realAddr_family_injective`: for ONE attempt and every seed, the map `(family, index) -> address` is injective: the three families sharing one seed have pairwise distinct addresses. This is the fact the model's address lacks (`addressN_not_injective_shared`, round 1).
3. `nz_seeds_not_injective`: for `N` seeds drawn independently and uniformly from the `2^256 - 1` non-zero seeds (`NZ`, `card_NZ_rat`), the mass of tapes with a repeated seed is at most `C(N,2)/(2^256 - 1)`. `nz_attempt_seeds_not_injective`: for `N = 8n`, at most `4n(8n-1)/(2^256 - 1)`. `nz_pair`, `nz_pair_collision`, `nz_seed_guess` give the pair collision mass `1/(2^256 - 1)` and the single-query seed-guess mass `1/(2^256 - 1)`.
4. `seed_suffix_real`, `touch_real_imp_seed_guess`: every real salt address, of every family and index, ends in its attempt's seed. A query equal to any of the `3 * 262144` real addresses of attempt `(m,k)` therefore guesses that attempt's seed.
5. `adaptive_seed_guess`: for a view `V` of the seed tape with `V (update t j s) = V t` and a query list `qs v` of length at most `K` chosen from the view, the mass of tapes in which some listed query equals the bytes of seed `j` is at most `K/(2^256 - 1)` (round 193's product law `mean_split_coord` at the non-zero carrier).

Hypotheses: `realAddr_injective` needs injective attempt seeds; `adaptive_seed_guess` needs the view-invariance `inv` and the length bound `hK`. Nothing else. `inv` is a statement about the view V, not a restriction on the adversary; it is NOT proved for the view of the real run in this round.

Modelling choice, stated: the wallet draws attempt `k+1` only after attempt `k` is rejected; the fixture pre-draws all eight seeds per call (a superset of the seeds ever drawn). The wallet's seed is uniform on the non-zero values given that the draw succeeds (an entropy failure aborts the call and yields no proof); `NZ` is that law. Public bindings and nonces are fixed parameters.

## Item 2: transport per event, and where it stops

Proved (arms that depend only on the seed): the touch-address and seed-guess events of the real fixture. Every real derivation address contains its attempt's seed, whatever the family, so the event "a query touches a derivation address of attempt `(m,k)`" is contained in "a query equals the seed of `(m,k)`" (`touch_real_imp_seed_guess`). Its mass per query is at most `1/(2^256 - 1)` (`nz_seed_guess`), once per attempt and not once per family: relative to the model's per-call charge, the multiplier is the number of attempts, at most 8 per call, and no family factor 3 enters through the seed. The denominator `2^256` becomes `2^256 - 1`. The adaptive form is `adaptive_seed_guess`, given the view-invariance premise. The seed-collision term is `C(8n,2)/(2^256 - 1)` (item 3 above).

Not proved: the transport of the remaining events (Outside, NodeHit, salt collision, LFe, ALe, and the fresh-chain bound) to the model's events. The reasons, exactly:
(a) The real honest run is not defined as a program of the model: three families per attempt, rejection and retry of up to eight attempts, publication of the accepted attempt only. The model's `genN` has `Tree.C1` saves and one seed per call. Without the real run there is no statement of the form "event E of the real run".
(b) The model's N-call theorems average over independent seeds `t : Fin n' -> State`. The real fixture has one seed shared by three families; the `3An` model calls with independent seeds are a different experiment. A seed vector derived from shared seeds is not covered by those averages, and a transport needs the oracle relabelling (a permutation of the input space exchanging the real and model derivation addresses and carrying the adversary through it) written out in Lean; this is not done. What the fixture supplies for it: distinct addresses (items 1 and 2), the family-free seed-guess arm (items 4 and 5), and the non-zero seed law.
(c) `adaptive_seed_guess` is stated for views invariant under the seed's coordinate; the real run's view before the first danger has this form only by the first-danger argument of the RR-LEAN chain (round 210), which is not instantiated for the real fixture here.

Multipliers relative to the model's N-call END terms, with what is established:

| model term | real fixture | status |
|---|---|---|
| seed collision `C(n,2)/2^256` | `C(8n,2)/(2^256 - 1)` | proved (`nz_attempt_seeds_not_injective`), independent non-zero seeds |
| seed-guess / touch arm, `(Q + Q K)/2^256` per call | at most 8 attempts, each `Q/(2^256 - 1)` for the seed suffix; no factor for families | per-query bound proved; adaptive form conditional on view invariance |
| label-address arms (`Q * 262142/2^256`, `Q * 262143/2^256`, `Q * 2/2^256`) | factor up to 3 per attempt expected if all families hide leaf addresses | not derived |
| duplicate-salt term, `Pal`, `collisionEps`, QSc, FreshKS, `FreshChainBound` | no change expected from the fixture | not derived |

## Item 3: the N-call END for the real fixture

Not reached. The END theorem for the real fixture needs the real run of (a) and the relabelling of (b). Next deliverable: define the real honest program (families 0x71, 0xf1, 0x72 over `realAddr`, attempts with rejection) and prove its run is, on the complement of the seed-guess event, the model's run for the `3An`-call tape relabelled; then the terms of the table above follow from the model's theorems with the stated multipliers.

No counterexample was found this round.

## Landing check

`review_landing.py HEAD origin/future-version` run once; exit status recorded in the handoff.

## Receipts

`RR-SALT-ROUND2-RECEIPTS.json`; path-list file `RR-SALT-ROUND2-LEAN-PATH.txt`, sha256 ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2.

| module | source sha256 | attempt | exit | wall | peak RSS (KiB) | swap |
|---|---|---|---|---|---|---|
| AspisRRSalt2Fixture | 6fd816b0484336aca19f1436f6ab0ab5476b36bbbe640098b0ea13b641bda5cc | rr-salt-s2-fix-a7 | 0 | 0:02.84 | 4760872 | 0 |

Earlier attempts a1 to a6 ran changed sources (instance and cardinality repairs: the library lemma for the cardinality of a complement subtype exhausted kernel memory at the 256-bit carrier and was replaced by the filter/erase form); a7 is the first clean compile. Every theorem depends only on `propext`, `Classical.choice`, `Quot.sound` (`saltFrame_eq_realInput`: `propext`, `Quot.sound`).
