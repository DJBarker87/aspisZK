Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the round 196 `genN`.
Terminal-arm target: for ONE submitted forgery after `n` observed payments the bound is proved as a model theorem (`RR_end_N_comp_G_ev`, round 224). For a campaign of `k` submitted proofs it is NOT established. Round 226 delivers the interleaved campaign model `genNK` and its reduction to `genN`, and a counterexample to the literal wording of the decoder lemma; the white-box composition and a campaign bound for `genNK` are not delivered. Status: target not yet established.

# Round 226

Two new modules, `AspisRR226Model.lean` and `AspisRR226Passes.lean`. No earlier file is edited; no earlier premise or theorem is changed. `origin/future-version` was merged before compiling.

## Where the round stopped

Item 1 is delivered. Item 2 is delivered in part: the log structure of `genNK` (each submission's verifier pass is a verifier-origin segment of the log, independent of the history) and a compiled counterexample to the literal decoder lemma, with the corrected form stated and not proved. The decoder lemma in its corrected form, the white-box FreshKS charge for `genNK`, and the campaign bound on both node routes are not proved. Item 3 is delivered as a table of the sizes of what is proved, with the white-box figures marked as inherited constants and not statements about `genNK`.

## Item 1: the interleaved campaign model (`AspisRR226Model.lean`)

* `CampNK n k` (`:28`): `stop` (only at `n = k = 0`), `ask`, `call` (one honest payment), `submit P f` (`P` a hash program whose output is the submitted input; `f` receives the verdict bit). Reads, payments and submissions occur in any order; nothing constrains what is read or submitted.
* `gameNK` (`:53`), `genNK` (`:75`): the experiment on round 196's honest code (`sampleN`, `callCodeN`) with round 196's tape. A submission runs `P` as adversary-origin reads (each entered in the history, each counted in the read counter, via `subRun`), then runs the terminal verifier on the output as verifier-origin reads on the SAME lazily sampled oracle, enters those reads in the history (`track`, as the sampler's reads are), and returns the bit. Payments after a submission therefore see a table containing every earlier verifier read. The outcome record `OutcomeK` lists every submitted input with its verdict, in order, and carries round 196's counters.
* `ofCampN` (`:81`), `conv` (`:87`): a round 196 campaign as a `CampNK n 1` whose single submission comes after all payments, and the reshaping of round 196's outcome.
* `gameNK_ofCampN` (`:122`), `genNK_ofCampN` (`:152`): `genNK tape (ofCampN C) D = seq (Round196.genN tape C D) (fun r => .done (conv [] r))`, an equation of traces for every tape, campaign and decoder. `run_genNK_ofCampN` (`:159`): the interpreter's log, origin list and visit list of the two experiments are equal, the outcome reshaped by `conv`.
* Supporting: `seq_assoc`, `seq_lift_track` (a tracked, lifted program followed by a continuation that ignores the history is the untracked one), `game_advOf`.

What this establishes: `genNK` at `k = 1` with all payments first is `genN`, with the same log and origins. What it does not: any bound on `genNK`. This is a model definition and a model equation.

Hypotheses: none beyond the arguments of the theorems.

## Item 2 (part): log structure and a counterexample (`AspisRR226Passes.lean`)

* `run_seq_log`, `run_seq_origins`, `run_seq_out` (`:28`): the run of a sequential composition is the run of its first part followed by the run of the continuation at the first part's output.
* `run_lift_track` (`:54`), `verifier_pass_log` (`:68`): a tracked, lifted program contributes exactly the program's own log, with every origin the lifted origin, whatever history is carried in. So the reads of every verifier pass of a campaign are verifier-origin entries, in order, and are the reads of the verifier on that submission's input at the shared oracle.
* `twice inp` (`:80`), `repeat_submission_log` (`:83`): submit the SAME input twice, with nothing else. For every tape, decoder, input and oracle `H`, with `L` the verifier's log on that input, the log of `genNK` is `L ++ L` and the origins are `L.length` verifier entries followed by `L.length` verifier entries. `repeat_second_pass_first_read_verifier` (`:100`): every read of the second pass is, at the same address and with the same answer, an entry of the first pass, whose origin is the verifier.

### Finding: the decoder lemma as worded is false

The requested form says the verifier reads of earlier submissions are never the first read of a forged chain's start, except through `Coll`, `DomainPrefixAnswer` or `Ev`. `repeat_second_pass_first_read_verifier` is a campaign in which every read of the second submission, including the decodable start of its forged chain, was first read by the verifier pass of the first submission, with no collision, prefix answer or `Ev` involved. The exception is a repeated or overlapping forged start: two submissions with the same public statement have the same decodable start address.

### Corrected form (stated, not proved)

For every decodable address in the campaign log, the origin of its first read is one of: adversary (charged at `capMax` per distinct start), an honest payment (excluded by `Coll`, `DomainPrefixAnswer` or the binding of round 223), or a verifier pass `j`. A start first read by pass `j` and later the start of chain `i > j` is the same decoded start state, so its bad-start mass is the one event already charged to pass `j` (the per-pass `verifierCharge40` term), not a second event and not a `capMax` charge. A verifier pass is charged by its own decodable reads: its 40 row reads, its leaf reads (never decodable, RR-KS round 5), and its node reads (decodable only through the node class, excluded on the route `ev` by `Ev` and rejected on the route `sep` by `NodeSep`). Proving this needs (a) the origin-weighted FreshKS score on the `genNK` log, in place of round 224's `mean_freshKS_N_G` on `genN`, and (b) the entry classification of round 223 (`genN_entry_class`) and the first-read argument of rounds 223 and 224 (`first_read_paid_or_reused`, `proverFirstPaid_prodNM`) for `genNK`, which are stated for `genN`. Neither is started. I did not check that the 909-node-read and `Ev` terms of the campaign log carry over to `k` passes with `mu = shiftEps(...)` unchanged in form; the mass of `Ev` over a log of `Q + 1111 k` reads is not proved here.

## Item 3: sizes, units of `2^-100`

No bound for `genNK` is proved, so no size of a `genNK` bound exists. Three separately labelled columns for the four requested points, against the contract's `Q_H + k`. Exact rational arithmetic in a helper script; not Lean theorems.

| `(n, k, Q_H)` | `Q_H + k` | (A) round 225 black-box sum (proved, prefix family of `genN`) | (B) RR-KS `campaign_sep_bound` form `0.03 Q + 0.152 k + 0.1` (proved for the KS campaign under `NodeSep`; not `genNK`) | (C) RR-KS route-`ev` constants `0.0283 Q + 25.9 k` (proved for the KS campaign, current node format; not `genNK`) |
|---|---|---|---|---|
| `(1, 1, 0)` | 1 | 0.1507 | 0.252 | 25.9 |
| `(1000, 1, 0)` | 1 | 0.1507 | 0.252 | 25.9 |
| `(1000, 2^20, 0)` | 1,048,576 | 1.73e13 | 1.594e5 (0.152 per submission) | 2.715e7 (25.9 per submission) |
| `(1000, 2^20, 2^40)` | 1.0995e12 | 3.267e16 | 3.299e10 (ratio 0.03) | 3.117e10 (ratio 0.0283) |

Reading: (A) is round 225's table. At `k = 1` the proved `RR_end_N_comp_G_ev` figure is 0.1507, not 25.9: round 224's route `ev` charges the decodable node reads through the excluded event `Ev`, whereas RR-KS's route `ev` charges them at `capMax`; (C) is a property of the KS accounting, and the figure for a `genNK` route `ev` is not established. Shortfall of the proved bounds against `Q_H + k`:

* (A): the sum exceeds `Q_H + k` by about `15.7 k (k - 1) + 0.15 k - k - 0.97 Q_H`, quadratic in `k` (each earlier verifier pass is charged about 31.5 units in every later submission); it fits only at `k = 1`.
* (C), the KS campaign on the current node format, in the attacker's own count: about `24.9 k - 0.97 Q_H`, linear in `k`; it fits exactly when `Q_H >= 25.62 k`.
* (B), under `NodeSep`, fits for every `k >= 1` and every `Q_H`, with `0.152` per submission.

`t` is not redefined: the adversary's hash invocations plus one per submitted proof.

## Obligations after round 226

1. to 8. as after round 186.
9. one submission: `RR_end_N_comp_G_ev` (model); campaign model `genNK` and its reduction to `genN` at `k = 1` (round 226, `genNK_ofCampN`); campaign bound open: the origin-weighted FreshKS score and the entry classification for `genNK`, the first-read argument for `genNK` in the corrected form above; black-box union `RR_campaign_blackbox_ev` (round 225) exceeds `Q_H + k` for `k >= 2` at small `Q_H`.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 224 for one submission; for `k` submissions open (same as 9).
14. as after round 191.
15. as after round 196.

## Receipts

`RR-LEAN-ROUND226-RECEIPTS.json`; search path `RR-LEAN-ROUND226-LEAN-PATH.txt`. Compiles `AspisRR226Model.lean` (`rr-r226-Model-a7`, and one object emission of the unchanged source, `rr-r226-Model-emit1`) and `AspisRR226Passes.lean` (`rr-r226-Passes-a3`): exit 0, swap 0, cgroup MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, peak RSS about 4.8 GiB, wall time between 3 and 7 seconds; `#print axioms` of every theorem is `[propext, Classical.choice, Quot.sound]` or a subset. No `sorry`, no axiom, no `set_option` other than `autoImplicit false`. Raised limits: none. Development attempts not cited: `rr-r226-Model-a1` to `a6` (type errors, an ambiguous `Origin`, a higher-order unification mismatch in a `seq` rewrite) and `rr-r226-Passes-a1`, `a2` (tactic failures); no memory kill. Reused: every import outside this round.

## Hypotheses

* `genNK_ofCampN`, `run_genNK_ofCampN`, `run_seq_*`, `run_lift_track`, `verifier_pass_log`, `repeat_*`: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
