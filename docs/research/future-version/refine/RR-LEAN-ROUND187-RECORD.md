Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse` (through round 170's collision-partition END and round 186's averaged END substitution). Terminal-arm target: **proved on round 168's campaign with the window budget discharged** (`terminal_mass_bound_proved`, `average_END_proved`, no window premise). For an arbitrary adversary continuation only the clean suffix-window mass is proved (`arbitrary_suffix_window_mass`); the transport from `chargedTerminal` to that score is not extended beyond the round-168 campaign family.

# Round 187

## Established scope

Four new modules under `lean/refine/` (`AspisRR187Windows`, `Probe`, `End`, `Audit`). No earlier file is edited; no premise or earlier theorem is changed.

Item 1, the window budget (Windows, Probe, End).
- `compSum log` is the sum of SHA-256 compression calls (`Round132.compressionCalls`) over the reads of a log. `W_inputReads_le`: round 133's window count of the log's reads is at most `64 * compSum log`. `distinctW_le_compressions` (Windows:44): `Round178.distinctW log <= 64 * compSum log`, from round 178's `distinctW_le_issuedW` and round 132's `windows_le_compressions`; no premise.
- `verifier_compSum`: the terminal verifier's log costs at most `C_V = 2,276,439` compression calls on every oracle and every submitted input (round 133's `verifier_compressions`; `C_V_value`).
- `adv_suffix_windows` (Windows:64): for `advSuffix A D l r` (an arbitrary oracle program `A` returning the submitted input, then the terminal verifier) with `compSum (eval H (A l r)).1 <= C_H` on every oracle, `distinctW (eval H (advSuffix A D l r)).1 <= 64 * (C_H + C_V)`. This is round 133's `64 * (C_H + k * C_V)` with `k = 1` verifier.
- `end_suffix_windows` (Windows:83) and `probe_length = 514` (Probe:15): the END suffix reads the 514-byte probe once (9 compression calls) and then the verifier, so its distinct-window count is at most `W = 64 * (9 + C_V)`. `endW` (End:19), `endW_value : endW = 145692672`.
- `end_windows` (End:24): for every `f`, `D`, honest coins and oracle, `distinctW` of the captured suffix log of `endSuffix f D` is at most `endW`. This is exactly round 186's `windows` premise.
- `terminal_mass_bound_proved` (End:39): `averageMass (campaign coins f D) (chargedTerminal D iv Fixed.Q) <= threeTerm endW Fixed.Q` for every `f D iv`, with no window premise.
- `average_END_proved` (End:46): round 186's averaged END bound with `threeTerm endW Fixed.Q` as the terminal term and no window premise; remaining premise `OutsideTarget` per tape (`eps_outside`).

Item 2, the arbitrary continuation (partial).
- `arbitrary_suffix_window_mass` (End:64): for every `A`, `D`, `iv`, `C_H`, `Q`, with the adversary's compression budget `hash` and the first-read budget `budget` (the two budgets named in the brief, no other premise on what `A` submits or queries), the mean over honest coins, injective salts and eligible labels of the lazy law of `cleanSuffixScore labels iv Q` on the captured `advSuffix A D` is at most `threeTerm (64 * (C_H + C_V)) Q`. Proof: round 186's `interleaved_kernel` with the windows hypothesis supplied by `adv_suffix_windows` through round 180's `captured_post_log`.

Landing lead's checks. Three terms, no fourth: `threeTerm W Q` is labels `W*524284`, seeds `Q*2`, touches `Q*1048574`, each over `2^256`. Collision is charged once, by the existing `collisionEps` term of the END theorem; `chargedTerminal` excludes Collision and the score keeps it. The continuation is universally quantified (`A` in `arbitrary_suffix_window_mass`; `f D iv` in the END statements). Same `Q` and `W`: the END statements use `Fixed.Q = 1,574,126` and `W = endW`; the arbitrary statement takes `Q` as a parameter and `W = 64 * (C_H + C_V)`, which equals `endW` for the END adversary (`C_H = 9`).

## What is not claimed

- Not proved: the mass-level terminal bound and the averaged END bound for an arbitrary adversary continuation. The link from `chargedTerminal` on a campaign to `cleanSuffixScore` (`Round180.terminal_clean_score`, which uses `Round173.terminal_eligible_window`, `campaign_saved_exact`, `campaign_known_cut`, `Round174.eligible_iff_unopened`, `charged_terminal_law`) and round 170's END premises (`honest`, `budget`, `hashBudget`, `samplerTotal`, `fresh_inventory`) are stated for `Round168.Fixed.campaign tape f D` only. Extending them to a campaign built from an arbitrary `A` needs a general campaign with its own `actual`/`shape` theorems; this round stops there. The statement is not false as worded; no counterexample.
- The adversary budget `C_H` counts the compression calls of the continuation's own reads, cached or not. Reads before the continuation are not in the captured log. A continuation containing a further honest call is outside `advSuffix`.
- `budget` (first reads `<= Q` of the whole two-call program) is a premise of the arbitrary statement; it is proved only for the round-168 suffix (`end_program_budget`).
- `OutsideTarget` (11), `FreshKS`, the real program and any bit figure are out of scope.

## Hypotheses

`end_windows`, `terminal_mass_bound_proved`, `adv_suffix_windows`: none beyond the displayed budget `hash` for `adv_suffix_windows`. `average_END_proved`: `OutsideTarget` per tape. `arbitrary_suffix_window_mass`: `hash` and `budget`.

## Validation and receipts

Entry revision `e7a4755d1d0`; `origin/future-version` already contained in the branch. Each module compiled as its last attempt in the X20 environment from the committed source (hashes in the receipts), `lean -j1 -M7000 -DElab.async=false`, dependency objects reused, one capped scope at a time (8 GiB max, 6 GiB high, no swap). One exploratory probe attempt on the leaf-address length failed twice (unknown identifier, then simp recursion depth) and was changed, not rerun. Receipts: `RR-LEAN-ROUND187-RECEIPTS.json`; path list `RR-LEAN-ROUND187-LEAN-PATH.txt`, sha256 `d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`. Only propext, Classical.choice and Quot.sound occur (11 audited declarations in `AspisRR187Audit.lean`; `probe_length` uses propext and Quot.sound only). Raised limits: none.

| Module | Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| `AspisRR187Windows.lean` | `rr-r187-windows-3` | 0 | 0:01.51 | 4501372 | 0 |
| `AspisRR187Probe.lean` | `rr-r187-probe-1` | 0 | 0:01.48 | 4496852 | 0 |
| `AspisRR187End.lean` | `rr-r187-end-1` | 0 | 0:01.52 | 4513016 | 0 |
| `AspisRR187Audit.lean` | `rr-r187-audit-1` | 0 | 0:01.40 | 4479912 | 0 |

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.


landing check exits 0
