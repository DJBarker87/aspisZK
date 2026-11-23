Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment in round 191 (`RR_end_collision_partition_N`, whose hypothesis `outside : OutsideTarget (genN tape C D) D eps_outside` is item 1 of this round).
Terminal-arm target: NOT proved for N calls (unchanged from round 191; proved for the two-call campaign in round 188). Item 1 (`OutsideTarget` for the N-call campaign) is NOT proved. This round compiles a structural part of item 1 and records a correction to the form in which item 1 can be true.

# Round 192

One new module under `lean/refine/` (`AspisRR192Shape`); no earlier file is edited, no premise or earlier theorem is changed. Status: target not yet established.

## 1. Item 1, what is proved (structural, no probability)

For `genN tape C D` of ANY campaign `C : CampN n` (every interleaving of adversary reads and honest calls, every adversary reply function), every tape, oracle and decoder:

- `game_len`: the log and the origin list of the game have equal length.
- `log_prove_h`, `log_hash`: the log of one honest call is the sampler program's log, then a call segment `CL`, then the rest; the origin list has the matching replicate blocks (the log form of round 191's `origins_prove_h`).
- `safe_append`, `safe_other`, `safe_sampler`, `safe_nil`: bookkeeping for `SamplerSafe P L O` (every entry of `L` whose origin in `O` is `sampler` satisfies `P`).
- `sampleN_entry_width`: every entry of `sampleN tape a 0`'s log, for any call index `a`, has input width 138 or 0 (N-call form of round 189's `sample_entry_width`).
- `game_safe`, `sampler_entries_narrow`: in the full experiment (game, then the terminal verifier), every log entry whose origin is `sampler` has input width 138 or 0.
- `leaf_width_N`, `leaf_not_sampler_entry`: for any salt function, base leaf and position, the honest leaf address `Round163Core.indexedAddress` has width 514, so no sampler-origin entry is a leaf address.

What this establishes: in the N-call experiment a sampler-origin read is never the first read of a salted leaf address; the adversary-origin case of `Round80.Outside2` is the only one left (`Outside2` admits origins `adversary` and `sampler`). It is a model-level log fact about `genN`. It is not a probability bound, it does not mention `Round80.Outside2` itself (the step from `Outside2` to a log entry of an honest leaf address of call `a` needs the N-call visited-call classification `saved_exact`, which is not written), and it does not bound `OutsideTarget`.

## 2. Item 1, what is NOT proved, and the form in which it can be true

`mass(Outside2) <= Qa*(N-1)*(1 + 262144)/2^256` is not proved. Two corrections to its statement, from reading the definitions (analysis, not compiled):

(a) Quantifier. `RR_end_collision_partition_N` takes `tape` as a parameter and `C : CampN n` independently. `genN` takes the tape as an argument and `C` has none, but a `C` may be chosen after the tape: round 191's `first_read_is_sampler_address` compiles that an adversary whose first read is `deriveN tape 0 0` reads exactly the address call 0's sampler reads first. The secrecy of the per-call seed is a property of the average over the tape for a campaign that does not depend on the tape, not of one tape. The form that can be true is: for `C : CampN n` fixed,
`mean over tape coordinates (Fin n -> State) of mass (genN tape C D) (Round80.Outside2 D) <= eps`.
Round 188 averages over the coins for the same reason. The consumer instance does not need a new statement for this: for each tape, take `eps_outside` equal to the mass itself and average the per-tape bound (not compiled this round).

(b) Constant. A read made after `k` honest calls can target the `N - k` calls still to come; a read before call 0 targets all `N`. The sum over the adversary's reads of `N - k_i` is at most `Qa * N` (and is `Qa * (N-1)` only when at least one honest call precedes every counted read). Round 191's `outsideEpsN` uses `N-1`; its stated `Qa` is "reads before the last honest call", for which the proof outline gives `N`, not `N-1`. Outline per target call `a` and position `p`, for the Outside2 hit of the adversary read at log index `i` before call `a`:
 - (A) seed test: the read equals `deriveN tape a p` for some `p`; it needs `tape a`, which the adversary's view before call `a` does not depend on; one 256-bit candidate per read, by `Round123.list_seed_guess` once the prefix independence is proved.
 - (B) salt guess: the read's salt window equals `H(deriveN tape a p)`, an answer first drawn when call `a`'s sampler reads that address later in the log; at most `262144` positions per read, per fresh-answer independence in the lazy oracle.
 The count is `Qa_sum * (1 + 262144) / 2^256` with `Qa_sum = sum_i (N - k_i)`.
Neither (A) nor (B) is proved: they need (i) the segment shape of the log of `genN` (blocks of adversary entries and call blocks) with the identification of honest leaf addresses of call `a` inside call `a`'s block, (ii) the independence of the view before call `a` from `tape a`, and (iii) a program-level fresh-answer lemma. Round 189's `not_outside2` does not generalise (round 191's `first_origin_adversary`).

## 3. Items 2 to 5

Not started. Stopped after the structural part of item 1.

Obligation list after round 192:

1. to 8. as after round 186.
9. as after round 191.
10. as after round 186.
11. as after round 189 for two calls. For N calls: the sampler-origin arm DONE structurally (`sampler_entries_narrow`, `leaf_not_sampler_entry`); the adversary-origin arm OPEN, in the averaged form of section 2 with `Qa_sum` in place of `Qa*(N-1)`.
12. as after round 189.
13. as after round 191.
14. as after round 191.

## What is not claimed

Out of scope: the real program; any bit figure. Nothing here bounds a probability. Nothing constrains what the adversary submits or queries. Redirect resistance of observed proofs is not established.

## Validation and receipts

Entry revision `6fed4170c59`; `origin/future-version` already contained in the branch. `AspisRR192Shape` compiled in the X20 environment from the committed source (hash in the receipts), `lean -j1 -M7000 -DElab.async=false`, dependency objects reused, one capped scope (8 GiB max, 6 GiB high, no swap). Receipts: `RR-LEAN-ROUND192-RECEIPTS.json`; path list `RR-LEAN-ROUND192-LEAN-PATH.txt`, sha256 `d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`. Only propext, Classical.choice and Quot.sound occur (`safe_append`, `leaf_width_N`, `leaf_not_sampler_entry` use propext and Quot.sound only). Raised limits: none.

| Module | Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| `AspisRR192Shape.lean` | `rr-r192-Shape-a4` | 0 | 0:01.91 | 4627608 | 0 |

Earlier attempts `rr-r192-Shape-a1` to `-a3` were against changed sources (elaboration errors, repaired) and are not receipts. No proof was rerun with larger limits.

Out of scope: the real program; any bit figure.
Status: target not yet established.

landing check exits 0
