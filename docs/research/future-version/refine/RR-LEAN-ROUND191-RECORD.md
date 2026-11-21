Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition`, which this round applies unchanged to the N-call experiment `genN` (`RR_end_collision_partition_N`, End).
Terminal-arm target: proved for an arbitrary continuation of the TWO-call campaign in round 188 (`terminal_mass_bound`) and unchanged here. For N honest calls it is NOT proved. Proved this round: the three-term first-bad estimate at the N-call census on an abstract carrier whose marginals are premises (`terminal_three_term_N`), the same estimate with every premise discharged on the independent product carrier (`terminal_three_term_N_product`), the hidden-label census `Bc N = N * 262142` (`hidden_census`). Not proved: the tree-derived guard marginals of the N-tree carrier (round 186 proves them for two trees), and the transports that carry the mass of `chargedTerminal` on `genN` to that estimate (rounds 170, 173, 174, 180 are stated for the two-call campaign).

# Round 191

Seven new modules under `lean/refine/` (`AspisRR191Statement`, `Fixture`, `Run`, `Terminal`, `Mismatch`, `End`); no earlier file is edited, no premise or earlier theorem is changed. Status: target not yet established.

## 1. The general campaign and the END bound expected for it

`CampN n` (Fixture) is a campaign with `n` honest calls still to make: `submit P` (the final submission, an oracle program), `ask a f` (an adversary hash read, the continuation sees the answer), `call f` (an honest call, the continuation sees its reply). `CampN.toAdv k` maps it to the existing `Adversary` (`prove_h k` for the k-th call, `hash`, `output`); `toAdv_afterTwo` shows round 188's `genAdv post` is `(CampN.afterTwo post).toAdv 0`. `genN tape C D` is round 188's `genFixed` with the N-call honest code: `VisitTrace.experiment` of `VisitTrace.game (sampleN tape) (callCodeN tape) ...`. Each call has its own secret seed `tape a`, from the honest tape as in round 168; the adversary has no tape argument. The adversary may ask before, between and after honest calls and every continuation sees all earlier replies.

Fixture change, stated: round 156's base leaf marks only call 0 (`salt` byte is 0 for call 0, 1 for every other call), so calls 1 and 2 have identical salts (`salt_call_needs_two_calls`). `baseN a` carries `a % 256` in the salt byte, hence `deriveN_injective`: distinct calls (below 256) and positions give distinct derivation addresses for EVERY tape. The instance id is unchanged (`baseN_instanceId`); on calls 0 and 1 the salt and derivation address agree with round 168's (`baseN_salt_le_one`, `deriveN_eq_derive`). `genN` for two calls is not claimed equal to round 168's `Fixed.campaign`; that identification is not proved.

Expected bound (Statement, `expectedEND N C_H Q_H Qa Q`), for `N` calls, `C_H` the adversary's compression budget, `Q_H` its total reads, `Qa` its reads made before the last honest call, `Q` the first-read budget (about `N * 787,063`):

mean weakMass <= ksEps(N * 786,507 + Q_H)
  + (Q_H + N * 262,145 + 1111) * C(264,22)/C(262144,22)
  + threeTermN N (64 * (C_H + C_V)) Q
  + 6 Q^2 / 256^32
  + Qa * (N - 1) * (1 + 262144) / 2^256.

| Term | Dependence on N | Status |
| --- | --- | --- |
| FreshKS: `ksEps (traceLenN N + Q_H)`, `traceLenN N = N * 786,507` | trace length of the honest prefix is linear in N (262,145 sampler reads plus 524,362 simulator reads per call) | EXPECTED; not proved for N. Needs the N-call extractor view and a trace-length bound along the game (table agreement), the analogue of round 190's `gen_run_view`, `pairLog_length` |
| key schedule `(Q_H + Q_S + 1111) * C(264,22)/C(262144,22)` | `Q_S = N * 262,145` (`QSc N`); the two binomials are the consumer's own constants | the form is the consumer's output: `RR_end_collision_partition_N`; `Q_S` equals the sampler total for every interleaving (`sampler_total_N`) |
| terminal `threeTermN N W Q = W*B/2^256 + Q*S/2^256 + Q*G/2^256` | `B = N * 262,142` hidden labels, `S = N` seeds, `G = N * 524,287` guards (per call, salt guards 262,144 plus child guards 262,143), `W = 64 * (C_H + C_V)` | kernel proved (`terminal_three_term_N`); chain from `chargedTerminal` on `genN` to the kernel NOT proved |
| Collision `6 Q^2 / 256^32` | `Q` is linear in N, so the term grows as N^2 | the consumer's own term (`Round159.collisionEps Q`); charged once |
| Outside `Qa * (N-1) * (1 + 262144) / 2^256` | an adversary read before honest call j can hit a later call's salted leaf address only by matching that call's secret seed (one candidate per read and call) or one of its 262,144 secret salts | EXPECTED, not proved. 0 when `Qa = 0` or `N = 1` (`outsideEpsN_no_interleave`, `outsideEpsN_one`) |

`expectedEND_two` and `average_END_two_calls`: at `N = 2`, `Qa = 0` the expected expression equals round 190's right-hand side term by term (`census_two`: `Bc 2`, `Sc 2`, `Gc 2`, `QSc 2`, `Qc 2` equal `Round174.B`, `Round178.S`, `Round178.G`, `Fixed.Q_S`, `Fixed.Q`; `traceLenN 2 = 1,573,014`), and round 190's `average_END_explicit` is restated as `mean weakMass <= expectedEND 2 C_H Q_H 0 Q`. `census_linear`, `trace_vs_first` and `threeTermN_mono` record the linear growth of each count and that the terminal arm does not decrease when a call is added. The N-dependence of every term is an expectation to be proved, not a theorem, except where the table says so.

## 2. Which round 166 to 190 results generalise

Method, labelled. (a) Statement screen: every `theorem`/`def` statement of rounds 166 to 190 was searched for two-call names and constants (`Round168`, `Fixed.`, `Fin 2`, `twoCall`, `Round174.B`, 524288, 524284, 1048574, 262142, `Round188`-`Round190`, `pairLog`, `a <= 1`); this classifies by text, it is not a compile result. (b) Reading of the named lemmas. (c) COMPILED where marked: an instance or witness in this round's modules.

Generalise unchanged (statement generic in the trace, the program, the carrier or the counts; compiled instances marked):
- Round 170's consumer `RR_end_collision_partition` and the charges `chargedTerminal`, `chargedOutside`, `charges_disjoint`, `events_charged_once`: COMPILED, applied to `genN` (End).
- Round 183's `abstract_three_term`, `abstract_recovers_reference` (generic in `(B, S, G)`): COMPILED at `(Bc N, Sc N, Gc N)` (Terminal).
- Round 163's `published_provider`, `published_law`, `published_sourceBudget`, `published_classified` (generic in the salt function and base leaf): COMPILED for `callCodeN` (`callN_provider`, `callN_law`, `callN_sourceBudget`, `callN_classified`).
- Round 188's `game_advOf`, `run_advPart`, `samplerReads_origins`, `counter_le`, round 97's `run_seq`, round 155's `run_lift`: COMPILED as used in Run.
- By screen and reading, not compiled here: round 166 `adaptive_presampling`, `adaptive_event_log_law`; round 160 `salt_log_law`, `salt_vector_domination`; round 169 `fresh_roots_law`, `fresh_roots_boundary_blindness`; round 170 collision inclusions (`hashed_input_collision_included`, `noninjective_answers_included`, `duplicate_included_collision`); round 171 `fresh_log_law`; round 172 and 177 logical-read lemmas; round 176 touch kernel and tree-shape lemmas (generic in the salt function and base leaf); round 77 `reference_three_term`; round 82 budget-reference lemmas; round 187 window lemmas (`compSum`, `distinctW_le_compressions`, `adv_suffix_windows`), which are generic in the adversary program but whose terminal bound uses the two-call constants through `threeTerm`; round 190 `Verifier`, `Extract`, `Single` modules (generic in the prover).

Need N (statement or proof fixed to two calls). For each, the exact mismatch; compiled witnesses are in Mismatch and Fixture:
- Round 157 `salt_call` (hypothesis `a <= 1`) and round 168 `Fixed.derive_injective`, `address_injective`, `fresh_inventory` (calls 0 and 1, `Fixed.N = 2 * 262144`): round 156's base distinguishes only call 0 (`salt_call_needs_two_calls`: the salts of calls 1 and 2 coincide at every position). Replaced by `deriveN_injective` with the call index in the salt byte.
- Round 168 `SeedTape = Fin 2 -> State`, `expand`, `coinCount`: the tape has two coordinates and call `a` reads coordinate `a % 2` (`expand_wraps`: `expand t 2 = expand t 0`); with the round 156 base, calls 1 and 3 derive the same address at every position (`derive_collision_calls_one_three`). The N-call fixture takes the whole `Nat -> State` tape; the coin-indexed form `Fin N -> State` is not built this round.
- Round 188 `shape`, `actual`, `actual_origins`, `sampler_total`, `hash_calls_le`, `honest_runs`, `fresh_inventory` (a fixed four-segment decomposition: two sampler segments, two simulator segments, the continuation, the verifier). Replaced for the sampler total (`sampler_total_N`) and the hash-call counter (`hash_calls_le_N`) by induction on the campaign. `honest_runs` (instance-per-call of the visited calls) and `fresh_inventory` have no N-call counterpart yet.
- Round 189 `not_outside2` and `outside_target_zero`: the emptiness proof uses that every adversary read follows both honest calls. For a campaign whose first step is an adversary read the first origin is `adversary` (`first_origin_adversary`) and the read is the first log entry (`genN_ask_first`), so it precedes every honest segment; with `a = deriveN tape 0 0` (an adversary that knows the tape) it is exactly the address call 0's sampler reads first (`first_read_is_sampler_address`). Outside2-type events are therefore not excluded by position; in the real experiment only the secrecy of the seed and the salts excludes them, which is the touch-type term `outsideEpsN`.
- Round 173 `eligible` (`a : Fin 2`, 262,142 per call), round 174 `B = 524284`, `hiddenCoord`, `hiddenIndex`; round 178 `S = 2`, `G`, `seedIndex : Fin Fixed.N -> Fin S`, `deduplicated_*`: fixed to two calls by type and constant. The per-call figures are N-independent; the counting identity for the hidden coordinates is proved for every N (`hidden_census`); the other censuses are stated (`Gc`, `Sc`) not proved.
- Round 174 `twoCallProgram`, rounds 179 to 182 phase and reference lemmas stated on it, round 184, 185, 186 (`Trees`, `Reorder`, `Target`, `Full`, `Closure`, `Kernel.kernel_X`, `danger_x_iff` with literal `(524284, 2, 1048574)`, `Fin 2` tree product): fixed to two trees. Round 183's abstract form removes the constants; the two-tree carrier, the reorder of the two in-place tree indicators and `guards_pos_uniform` are not generalised.
- Round 190 `Match`: `gen_run_view`, `pairLog_length`, `ksProver_length`, `freshKS_mass_ks_noscan` (two-call run decomposition and trace length `1573014 + Q_H`).

Not changed by N: round 190's event and experiment mismatches (`rust_mass_can_vanish`, `exp_log_strictly_longer`, `exp_view_not_same`); they are about the verifier, not the number of calls.

## 3. What is proved

Statement (arithmetic and definitions only): `census_two`, `census_linear`, `trace_vs_first`, `threeTermN_two`, `threeTermN_mono`, `outsideEpsN_no_interleave`, `outsideEpsN_one`, `expectedEND_two`, `average_END_two_calls` (Statement).

Fixture: `deriveN_frame`, `deriveN_injective` (calls and positions, calls below 256, every tape), `sampleN_eval`, `sampleN_length`, `callN_provider`, `callN_law`, `callN_sourceBudget`, `callN_classified` (the honest code's premises of the consumer, for every tape and every call count), `toAdv_afterTwo`, `genN_ask_first`, `genN_ask_first_origin`, `sampler_first_input`.

Run (induction on the campaign, for every interleaving, adversary reply function, tape, oracle, decoder): `experiment_origins`, `origins_hash`, `origins_prove_h`, `sampler_count_game`, `sampler_total_N` (`Round75.samplerReads H (genN tape C D) = QSc n = n * 262145`), `experiment_outcome`, `hashCalls_game`, `hash_calls_le_N` (the erased experiment's hash-call counter is at most `Q_H` when the adversary-origin reads of the campaign are at most `Q_H`).

Terminal: `terminal_three_term_N`, `terminal_three_term_N_product`, `hidden_inner`, `hidden_census`.

Mismatch: `salt_call_needs_two_calls`, `expand_wraps`, `derive_collision_calls_one_three`, `baseN_instanceId`, `baseN_salt_le_one`, `deriveN_eq_derive`, `first_origin_adversary`, `first_read_is_sampler_address`.

End: `RR_end_collision_partition_N`:
`weakMass (erase (genN tape C D)) <= lazyMean (erase (genN tape C D)) emptyTable (coinScore (FreshKS (own (genN tape C D)))) + (Q_H + QSc n + 1111) * (C(264,22)/C(262144,22)) + eps_terminal + collisionEps Q + eps_outside`,
for every tape, campaign `C` with `n` honest calls, decoder, with `Q_S = QSc n` discharged by `sampler_total_N`, the provider, law and source budget by Fixture, and the hash-call budget by `hash_calls_le_N`. This is CONDITIONAL on the hypotheses listed next, each a named N-call obligation.

## Hypotheses and what remains

- `RR_end_collision_partition_N`: `honest` (`Round95.HonestRunsClassified (callCodeN tape)` on the visited calls, not proved for N), `budget` (first reads at most `Q`, not proved for N; for two calls it is `Fixed.Q`), `advBudget` (adversary-origin reads at most `Q_H`; a read budget on the adversary, no constraint on what it submits or queries), `inventory` (`FreshSaltInventory`, not proved for N), `terminal` (the `chargedTerminal` mass bound, not proved for N), `outside` (`OutsideTarget`, not proved; not zero in general).
- `terminal_three_term_N`: the three marginal premises on the carrier and the window and query budgets for the program. They are discharged on the independent product carrier (`terminal_three_term_N_product`), which shows they are satisfiable. The tree-derived guard marginals of the real N-tree carrier are open.
- `deriveN_injective`: `a, b < 256` (the call index is one salt byte).
- All other theorems of this round: none beyond the objects named.

Stopped here. Next deliverables, in order: (i) the N-call analogue of round 188's `actual` for the visited-call classification (`honest_runs`) and the first-read budget; (ii) `FreshSaltInventory` for `genN`; (iii) the touch term: bound `OutsideTarget` by `outsideEpsN` through seed tests and salt guards on the N-call carrier; (iv) the chain from `chargedTerminal` on `genN` to `terminal_three_term_N` with the N-tree guard marginals; (v) the N-call FreshKS bound at `traceLenN N + Q_H`.

## What is not claimed

Out of scope: the real program; any bit figure. `ksEps` and `threeTermN` are not evaluated numerically. `outsideEpsN` and the N-dependence of FreshKS are expectations, not theorems. Nothing here constrains what the adversary submits or queries beyond read and compression budgets. A randomized adversary is a mixture over deterministic `CampN` values (step not written). Redirect resistance of observed proofs is not established.

## Validation and receipts

Entry revision `3aa1c7532aa`; `origin/future-version` already contained in the branch. Each module compiled as its last attempt in the X20 environment from the committed source (hashes in the receipts), `lean -j1 -M7000 -DElab.async=false`, dependency objects reused, one capped scope at a time (8 GiB max, 6 GiB high, no swap). Receipts: `RR-LEAN-ROUND191-RECEIPTS.json`; path list `RR-LEAN-ROUND191-LEAN-PATH.txt`, sha256 `d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`. Only propext, Classical.choice and Quot.sound occur (`census_two`, `salt_call_needs_two_calls`, `expand_wraps`, `derive_collision_calls_one_three` use propext and Quot.sound only; `census_linear`, `trace_vs_first` propext only). Raised limits: none.

| Module | Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| `AspisRR191Statement.lean` | `rr-r191-Statement-a1` | 0 | 0:01.90 | 4637012 | 0 |
| `AspisRR191Fixture.lean` | `rr-r191-Fixture-f1` | 0 | 0:02.92 | 4821708 | 0 |
| `AspisRR191Run.lean` | `rr-r191-Run-f2` | 0 | 0:01.70 | 4631612 | 0 |
| `AspisRR191Terminal.lean` | `rr-r191-Terminal-f1` | 0 | 0:01.78 | 4630236 | 0 |
| `AspisRR191Mismatch.lean` | `rr-r191-Mismatch-f1` | 0 | 0:01.57 | 4620516 | 0 |
| `AspisRR191End.lean` | `rr-r191-End-f1` | 0 | 0:01.56 | 4607852 | 0 |

Earlier attempts while writing were against changed sources and are not receipts: `rr-r191-Fixture-a1` (two proof errors, repaired), `rr-r191-Run-a1` (origin-list association and a simp depth limit, repaired by restating the lemma and counting with two helper lemmas), `rr-r191-End-a1`, `rr-r191-End-a2` (namespace of `Tree`, repaired). `Terminal` and `Mismatch` were compiled once without emitting objects (`-a1`) and once more with emission (`-f1`) from the same source, because later modules import them; that second compile of an unchanged source is recorded here as a repeat. No proof was rerun with larger limits.

Out of scope: the real program; any bit figure.
Status: target not yet established.

landing check exits 0
