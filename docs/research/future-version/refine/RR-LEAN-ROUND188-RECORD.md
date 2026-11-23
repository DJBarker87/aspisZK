Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse` (through round 170's `RR_end_collision_partition`). Terminal-arm target: **proved for an arbitrary adversary continuation** at mass level (`terminal_mass_bound`) and in the averaged END form (`average_END_arbitrary`). The continuation is any oracle program run after the two honest calls, terminal verifier included; the only constraints are three work budgets (below). `OutsideTarget` remains the one epsilon premise.

# Round 188

## Established scope

Six new modules under `lean/refine/` (`AspisRR188Campaign`, `Transport`, `Terminal`, `End`, `Instance`, `Audit`). No earlier file is edited; no premise or earlier theorem is changed.

The general campaign (Campaign).
- `advOf`, `genAdv post` (Campaign:23, :29): the adversary that makes the two honest calls `prove_h 0`, `prove_h 1`, sees both replies `l r`, then runs the oracle program `post l r` (every oracle read is an adversary hash call) and submits its result.
- `genFixed tape post D` (:32) and `gen coins post D` (:39) are round 168's `Fixed.campaign` and operational `campaign` with the adversary `genAdv post`; `gen_eq` (:110) is the coin-indexed/tape-indexed identity.
- `shape` (:95) and `actual` (:122): the exact log, outcome and ledger of the run for every `post`: log `pairLog tape H ++ sfx post D tape H` (honest sampler/call logs, then the continuation's reads, then the verifier's reads), forgery = the continuation's result, hash calls = the continuation's read count, ledger = the two honest invocations with after-logs the suffix. No premise.

The generalized transports (Transport, Terminal). Each is round 170/173/174/180's lemma with `Fixed.campaign tape f D` replaced by `genFixed tape post D` for every `post`; each takes the first-read budget `Q` of the whole program (honest prefix, continuation, verifier) as the same `Q` the kernel uses.
- Ledger and census (round 173): `known_cut` (Transport:98), `saved_exact` (:112), `coordinate_saved`, `coordinate_issued`, `labels_injective` (:168, Collision exclusion at `Q` gives distinct labels), `terminal_eligible_window` (Terminal:26), `eligible_iff_unopened` (:51).
- Fresh inventory (round 160/168): `actual_saved_meta`, `fresh_inventory` (Transport:72).
- Collision charging (round 170): `noninjective_salt_paid` (Terminal:102): every noninjective salt vector is inside the Collision event at budget `Q`.
- Eligible law (round 174): `charged_terminal_first_bad` (:71), `charged_terminal_law` (:149): the charged terminal mass equals the staged-table law, noninjective branch zero, nothing normalised.
- Terminal domination (round 180): `terminal_replay` (:191), `terminal_suffix_window` (:211), `terminal_clean_score` (:244), `terminal_product_domination` (:270): the campaign's charged terminal mass is dominated by the clean in-place product score, Collision and both freshness markers retained.

The mass-level terminal bound (Terminal:301).
`terminal_mass_bound (post) (D) (iv) (C_H Q : Nat)`, premises `hash : forall l r H, compSum (eval H (post l r)).1 <= C_H` and `budget : forall coins H, firstReads emptyTable (eval H (twoCallProgram (expand (decodeCoins coins)) (advSuffix post D))).1 <= Q`. Conclusion: `averageMass (fun coins => gen coins post D) (fun _ => chargedTerminal D iv Q) <= threeTerm (64*(C_H + C_V)) Q`, `C_V = 2,276,439`. Proof: domination, then round 180's `clean_average_product`, then round 187's `arbitrary_suffix_window_mass`.

The averaged END theorem (End).
- Round 170's structural premises for `gen coins post D`, every `post`: `honest_runs` (End:25), `erase_budget` (Transport), `hash_calls_le` (:123, premise `count`), `sampler_total` (:97, via the origin list `actual_origins` :78), `fresh_inventory`.
- `arbitrary_END` (:143): per coin, round 170's bound with the terminal charge left as the exact terminal mass.
- `average_END_arbitrary` (:189): `mean (weakMass (erase (gen coins post D))) <= mean (lazyMean ... coinScore (FreshKS ...)) + (Q_H + 524290 + 1111) * (C(264,22)/C(262144,22)) + threeTerm (64*(C_H + C_V)) Q + 6*Q^2/256^32 + eps_outside`, premises `hash`, `count` (continuation read count at most `Q_H`), `budget`, and `OutsideTarget (gen coins post D) D eps_outside` for every coin. `average_END_arbitrary_compression` (:212) sets `Q_H = C_H` (every read costs at least one compression call, `length_le_compSum`).

Recovery of round 168/187 (Instance). `fixedPost f` is round 168's continuation (read the probe, submit `f` or the fallback). `fixedPost_campaign`, `fixedPost_operational` (both `rfl`): the fixture campaigns are the instance `post = fixedPost f`. `fixture_terminal_mass` recovers round 187's `terminal_mass_bound_proved` (`C_H = 9`, `Q = Fixed.Q`) and `fixture_average_END` recovers `average_END_proved` (`Q_H = 1`, coefficient `525402`), each as a corollary of the general theorem. The same instance shows the premises `hash`, `count` and `budget` are jointly satisfiable.

Landing lead's checks. Three terms, no fourth: the terminal term is `threeTerm W Q` (labels `W*524284`, seeds `Q*2`, touches `Q*1048574`, each over `2^256`); the other terms of the END statement are round 170's own (`FreshKS` score, `(Q_H+Q_S+1111)` key-schedule term, `collisionEps Q = 6 Q^2/256^32`). Collision is charged once, by `collisionEps Q`; `chargedTerminal` excludes it and the clean score keeps it. The continuation `post` is universally quantified. Same `Q` and `W`: `Q` is one parameter throughout (budget, `chargedTerminal`, `cleanSuffixScore`, `collisionEps`), and `W = 64*(C_H + C_V)`, which equals round 187's `endW` for `C_H = 9`.

## What is not claimed

- Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
- `post` is a deterministic oracle program of the two replies. A continuation that makes a further honest call is outside `advOf`; internal adversary randomness is not modeled (as in rounds 168 to 187).
- The first-read budget `Q` is a parameter, not derived: for a given continuation it must dominate the honest prefix, the continuation and the verifier's first reads on every coin and oracle. It is proved only for the fixture (`fixedPost_budget`).
- `average_END_arbitrary` is conditional on `OutsideTarget` per coin, as in round 187.
- No statement here concerns privacy, completeness or the wallet; these are model theorems about the soundness experiment of round 168's honest two-call prefix.

## Hypotheses

`terminal_mass_bound`: `hash` (compression budget `C_H` of the continuation's reads, a work budget), `budget` (first-read budget `Q`). `average_END_arbitrary`: `hash`, `count` (read count `Q_H`, a work budget), `budget`, `outside`. The transport lemmas take only `budget` (and `clean` where Collision exclusion is used). No premise constrains what `post` submits or queries beyond these budgets.

## Validation and receipts

Entry revision `62b7d241cae`; `origin/future-version` already contained in the branch. Each module compiled as its last attempt in the X20 environment from the committed source (hashes in the receipts), `lean -j1 -M7000 -DElab.async=false`, dependency objects reused, one capped scope at a time (8 GiB max, 6 GiB high, no swap). Earlier exploratory attempts of the same modules while writing were against changed sources and are not receipts. Two proof restructurings: `sampler_total` (first form: simp on the unfolded cut list, kernel memory exhaustion) was replaced by the origin-list route (`samplerReads_origins`, `actual_origins`); `hash_calls_le` (first form: projection equation instantiated at the campaign term, kernel memory exhaustion) was replaced by a trace-generic lemma `counter_le`. Neither was rerun under a larger cap. Receipts: `RR-LEAN-ROUND188-RECEIPTS.json`; path list `RR-LEAN-ROUND188-LEAN-PATH.txt`, sha256 `d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`. Only propext, Classical.choice and Quot.sound occur (48 audited declarations in `AspisRR188Audit.lean`; `length_le_compSum` and `Q_S_value` use propext and Quot.sound only). Raised limits: none.

| Module | Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| `AspisRR188Campaign.lean` | `rr-r188-campaign-f1` | 0 | 0:20.57 | 6236240 | 0 |
| `AspisRR188Transport.lean` | `rr-r188-transport-f1` | 0 | 0:08.86 | 6221440 | 0 |
| `AspisRR188Terminal.lean` | `rr-r188-terminal-f1` | 0 | 0:33.88 | 6234500 | 0 |
| `AspisRR188End.lean` | `rr-r188-end-f1` | 0 | 0:08.40 | 6243036 | 0 |
| `AspisRR188Instance.lean` | `rr-r188-instance-f1` | 0 | 0:01.58 | 4504208 | 0 |
| `AspisRR188Audit.lean` | `rr-r188-audit-f1` | 0 | 0:01.48 | 4489888 | 0 |

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.

landing check exits 0
