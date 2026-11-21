Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse` (through round 170's `RR_end_collision_partition`, as composed by round 188's `average_END_arbitrary`). Terminal-arm target: proved for an arbitrary continuation in round 188 (`terminal_mass_bound`) and unchanged here. This round discharges the one remaining epsilon of that composition, `OutsideTarget`, for the same campaign.

# Round 189

## Answer to the inclusion question

`Round80.Outside2` on `gen coins post D` is not merely inside the union of charged events: it is the empty event. For every tape, every continuation `post`, every decoder and every oracle `H`, `not_outside2` proves `¬ Round80.Outside2 D (run H (genFixed tape post D))`. So `eps_outside = 0` and no guessing term is added; the touch and seed terms of rounds 176 to 188 are not used for it. The lead's reading (a guess of a hidden salted leaf address, dominated by the touch and seed terms) is therefore not needed for this campaign: the structure of the campaign excludes the event outright, not at mass `Q*G/2^256`. No counterexample campaign exists inside the model; the structural reason below fails only for a continuation that is allowed to interleave with the honest calls, which is outside the campaign (see "What is not claimed").

## Established scope

Three new modules under `lean/refine/` (`AspisRR189Outside`, `End`, `Audit`). No earlier file is edited; no premise or earlier theorem is changed.

Statement level (Outside).
- `sample_entry_width` (Outside:27): every entry of a sampler segment `sampleLog tape H a` has address width 138 (a derivation frame) or 0 (the empty read).
- `leaf_width` (:43): every honest leaf address `(leafAt tape H a p).address` has width 514 (round 176's `indexed_address_frame`).
- `coordinate_pairLog` (:58): each honest leaf address and label is a member of `pairLog tape H`, the two honest-call segments, before the continuation's reads.
- `sampler_or_adversary_position` (:77): abstract position lemma. For a log `X1 ++ X2 ++ X3 ++ X4 ++ S` with origin list `sampler^|X1| ++ simulator^|X2| ++ sampler^|X3| ++ simulator^|X4| ++ E`, an entry at an index inside the first four segments whose origin is adversary or sampler lies in `X1` or `X3`.
- `not_outside2` (:122): the emptiness theorem. Proof: the `Outside2` witness gives an honest commit event, hence `Round67.HonestSave`, hence (round 188 `saved_exact`) a leaf `leafAt tape H a p`. Its address is issued inside `pairLog` (`coordinate_pairLog`), and the `OutsideAt2` first-definition clause forces the first occurrence index below the end of `pairLog`. By round 188's `actual` and `actual_origins` the origin at that index is sampler or simulator, never adversary (adversary reads follow both honest calls). The simulator is not an `Outside2` origin; a sampler entry has width 138 or 0, contradicting width 514.

Averaged END (End).
- `mass_zero_of_never` (End:22): an event that holds on no oracle has mass at most 0 (generic in the trace).
- `outside_target_zero` (:34): `OutsideTarget (gen coins post D) D 0` for every coin value and every `post`, through round 188's `gen_eq`.
- `average_END_arbitrary_closed` (:43): round 188's `average_END_arbitrary` with `OutsideTarget` removed and no epsilon left:
  `mean (weakMass (erase (gen coins post D))) <= mean (lazyMean ... coinScore (FreshKS ...)) + (Q_H + 524290 + 1111) * (C(264,22)/C(262144,22)) + threeTerm (64*(C_H + C_V)) Q + 6*Q^2/256^32`.
  Premises: `hash` (continuation compression budget `C_H`), `count` (read count `Q_H`), `budget` (first-read budget `Q`); the quantifier over the continuation `post` is universal. `average_END_arbitrary_closed_compression` (:62) sets `Q_H = C_H`.

Before and after for the one premise changed: round 188 `average_END_arbitrary` took `outside : forall coins, OutsideTarget (gen coins post D) D eps_outside` and ended with `+ eps_outside`. Here the premise is proved (`outside_target_zero`) and the term is `0`. The carrier (`gen coins post D`), the quantifiers over `coins` and `post`, and the event (`Round80.Outside2`, unchanged definition) are the same.

Table of terms (extends round 170's), each charged once:
| Term | Source | Charged by |
| --- | --- | --- |
| FreshKS score | round 170 | `mean (lazyMean ... FreshKS)` |
| key-schedule `(Q_H + Q_S + 1111) * C(264,22)/C(262144,22)` | round 170 | `Q_S = 524290` |
| terminal `threeTerm (64*(C_H + C_V)) Q` | rounds 180, 187, 188 | `chargedTerminal` (Collision excluded) |
| Collision `6*Q^2/256^32` | round 159 | `Collision iv Q`, once |
| Outside `eps_outside` | round 154 | now `0`: `Outside2` empty on this campaign |
Same `Q` throughout: the budget premise, `chargedTerminal`, `cleanSuffixScore` and `collisionEps` use one parameter.

## What is not claimed

- Out of scope: FreshKS; the real program; any bit figure.
- The emptiness is a property of the campaign shape of rounds 168 and 188: exactly two honest calls, each preceded by its sampler segment, the continuation entirely after both, every sampler read a derivation frame or the empty read. A continuation that makes a further honest call is outside `advOf`; for such a campaign the first-definition event could have an adversary origin before a later honest leaf read, and the charge would be a guess of the salt inside a 514-byte leaf frame (touch-term shape, round 176). That bound is not proved here.
- The theorem is about the model's `Round80.Outside2` on this observation, not about the real program. `post` is deterministic (as in rounds 168 to 188).
- `Q` remains a parameter that must dominate the honest prefix, the continuation and the verifier's first reads; it is proved only for the round 188 fixture (`fixedPost_budget`). The three premises `hash`, `count`, `budget` are jointly satisfiable by that fixture, as recorded in round 188.
- No statement here concerns privacy, completeness or the wallet. Obligation 11 is closed at model scope for this campaign; the terms FreshKS and the attachments to the real program remain open.

## Hypotheses

`not_outside2`, `outside_target_zero`: none. `average_END_arbitrary_closed`: `hash`, `count`, `budget` (work budgets). No premise constrains what `post` submits or queries beyond these budgets.

## Validation and receipts

Entry revision `7d13dbb4ea7`; `origin/future-version` already contained in the branch. Each module compiled as its last attempt in the X20 environment from the committed source (hashes in the receipts), `lean -j1 -M7000 -DElab.async=false`, dependency objects reused, one capped scope at a time (8 GiB max, 6 GiB high, no swap). Earlier exploratory attempts of the same modules while writing were against changed sources and are not receipts. Receipts: `RR-LEAN-ROUND189-RECEIPTS.json`; path list `RR-LEAN-ROUND189-LEAN-PATH.txt`, sha256 `d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`. Only propext, Classical.choice and Quot.sound occur (`sample_entry_width` and `sampler_or_adversary_position` use propext and Quot.sound only). Raised limits: none.

| Module | Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| `AspisRR189Outside.lean` | `rr-r189-Outside-f1` | 0 | 0:01.76 | 4523968 | 0 |
| `AspisRR189End.lean` | `rr-r189-End-f1` | 0 | 0:01.58 | 4516956 | 0 |
| `AspisRR189Audit.lean` | `rr-r189-Audit-f1` | 0 | 0:01.45 | 4493236 | 0 |

Out of scope: FreshKS; the real program; any bit figure.
Status: target not yet established.

landing check exits 0
