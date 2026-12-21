# Independent adversarial referee report on `EXTRACT7.md`

**Verdict: ACCEPT-WITH-SCOPE.** I audited [EXTRACT7.md](EXTRACT7.md) at commit `6f2c78c283a` (Lean sources at `58e2b93322f`) against [V2-PIN-5](V2-PIN-5.md). The gate `bash docs/v2-128/pin_check5.sh .` passed `38/38` (**measured**), and all `22` source SHA-256 digests in [extract7/lean.tsv](extract7/lean.tsv) matched the worktree identically (**measured**). In a fresh empty `lib/` directory on `BUILD_HOST` with verified V2-PIN-5 dependencies placed read-only on `LEAN_PATH`, all `22/22` modules in [extract7/lean.tsv](extract7/lean.tsv) compiled inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes (`404.26` s summed wall time, peak RSS `5,643,896` KiB in `extract6.AnyScan`, `0` swaps, `0` warnings, `0` errors, **measured**). Every one of the `65` `#print axioms` rows in [extract7/axioms.tsv](extract7/axioms.tsv) matched the compiler output verbatim (`30` from `extract6.*` and `35` from `extract7.*`, **measured**). The new adversarial probe [extract7ref/Extract7RefProbe.lean](extract7ref/Extract7RefProbe.lean) (`d88047c1…`) passed `9/9` theorems with standard axioms only (`3.41` s, `5,084,588` KiB RSS, `0` swaps, `0` warnings, **measured** and **proved**).

The `extract7` theorems are mathematically sound as stated, and the new two-payment example is genuinely adaptive in its second oracle query, submission vector, and selected solver slice. Five material findings bound what these results establish for the security contract:

1. **Adaptivity in `extract7.Example` is genuine, while `extract6.Example` and the public observation trace remain static.** On `V2Model.Extract7.Example`, all seven adapted checks in [extract7ref/NonAdaptiveProbe.lean](extract7ref/NonAdaptiveProbe.lean) (`58cc5ac8…`) fail (`2.90` s, exit `1`, **measured**). Rerunning [extract6ref/Extract6RefProbe.lean](extract6ref/Extract6RefProbe.lean) verbatim still exits `0` with `6/6` passing theorems (`2.13` s, `5,029,452` KiB RSS, **measured**), because `extract7` did not modify `extract6/Gap.lean`. Within `V2Model.Extract7.Example`, `logs.observe` still fixes the public oracle trace to `B3Replay.tr` instead of `queries (replies w)`, the submitted proof bytes are fixed public fixtures `B3Replay.offers`, `logs.trace` picks only between the two `1,762`-entry slices `Extract6.logAt 0` and `1`, and `guess` hardcodes the fixed transfer candidate prefix in slot `0` (**proved**).
2. **`L` is attacker-controlled and the routing bound is vacuous without a uniform cap below `2¹⁸`.** At `h = 2²⁰` accounts and `k = 2²⁰` submissions with `p = 2³¹ − 1`, the term `Lkh / p⁶` passes `2⁻¹²⁸` at `L = 2¹⁸` and exceeds `1` at `L = 2¹⁴⁶` (**proved**). Under the worst case allowed by `Extract7.width` (`L = (p¹⁰ − 1)^(2²⁰)`), `gap` reaches roughly `2³²⁵⁰⁵⁸⁴¹⁴` (`−325,058,414` bits, **estimated** from `log₂`). Even a single unpredicted 6-limb prefix (`L = p⁶`), a single 256-bit oracle reply (`L = 2²⁵⁶`), or one bit of branching per offer (`L = 2^(2²⁰)`) makes the bound exceed `1`. `EXTRACT7.md` proves no uniform bound on `L` for the real wallet disclosures.
3. **Transcript alignment holds pointwise, yet relies on saved wallet rows and a classical fallback.** `Extract7.aligned` proves `replayTranscript = Hist.transcript g send (openings g (walletOfAir g menu))` by branching classically on `∃ w, Link g send P z u w`. When no `Link` exists, `readAt` bypasses `E.extractB3` and reads `menu.rows z.1 u` directly through `requestedEntry` (**proved**). When a `Link` exists, `allRows` returns the saved wallet `menu.rows z.1 j.1` without invoking `Pin3.runBatch` on `P.trace` (**proved**). `Extract7.joint` rewrites with `aligned` on its opening line and delegates directly to `V2Model.B3.Joint3.joint`.
4. **All five `native_decide`-dependent declarations in `extract7` are strictly fixture-only.** A lexical scan found `native_decide` in `extract7/` only at `extract7/Example.lean:164` (`distinctLogs`, comparing the head digests of the two constant fixture lists `Extract6.logAt 0` and `1`), with zero `sorry`, `admit`, `axiom`, `opaque`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial` tokens (**measured**). Checking `Extract6.tVerified`, `Extract6.wVerified`, and `Extract7.Example.distinctLogs` directly confirmed only their single `._native.native_decide.ax_1` axiom alongside standard axioms (`1.86` s, **measured**). Every general theorem in `extract7` uses at most `propext`, `Classical.choice`, and `Quot.sound`.
5. **Selected-subset extraction reduces the full-log proof obligation, without discharging it.** `Extract7.onSubset` proves that `256` canonical, equation-satisfying fibres chosen by `v2Scan` suffice to recover the pinned batch result, and `Extract7.recorded` proves that condition on both short `1,762`-entry slices. Neither theorem verifies the complete `18,937,114`-entry binary archives, SHA-256 recomputation remains external to Lean, and the retained `commits ≠ []` witness-smuggling branch in `b3replay/LinkedExtract.lean`, `replayEntry`'s `unused` fallback on rejected slots, and `operational` excluding memory writes and `publicBytes` serialisation all persist.

Target not yet established. Establishing more than `128` bits of classical security without grinding within `1,300,000` CU for verification and settlement in one Solana transaction after proof staging against [V2-PIN-5](V2-PIN-5.md) requires closing the obligations in Section 6.

## 1. Adaptivity of `extract7.Example` and probe reruns (check 1)

In [extract7/Example.lean](extract7/Example.lean), `Example.game` uses `chainGame.wallet` (a transfer from `1,000` to `600` with change `363` and fee `37`, followed by a withdrawal from `363` to `250` with change `76` and fee `37`, both proved in `linkedSpends` for every account key). Its client strategy calls `[0]`, receives reply `d`, then calls `askAgain d` (repeating `[0]` when `d = 0` and calling `[1]` otherwise), with `table w` returning the cached `w.2 0` on a repeat (`played`). Both `game.submit` and `send` apply `pick ds`, selecting slot `0` or `1` according to `choose d a.payment`, which compares `d = 0` with `(a.payment.data.nullifier 0 = 0)`. Similarly, `logs.trace` calls `Extract6.logAt (choose (replies w).2 (b.family (1, none)))`. Thus the second query depends on the first oracle reply, while both the offered vector and the solver slice depend on the second oracle reply and a key-derived nullifier limb.

The seven checks in [extract7ref/NonAdaptiveProbe.lean](extract7ref/NonAdaptiveProbe.lean) adapt `Extract6RefProbe.probe_gap_example_is_nonadaptive` to `V2Model.Extract7.Example` and `Example.exampleRoute` (adjusting `iv : Unit` for `Example.game.start = Unit` and testing payment kind in place of the unrelated zero-change guard):

| Check | Result on `Extract7.Example` | Reason reported by Lean (`2.90` s, `5,044,160` KiB RSS, `0` swaps) |
|---|---|---|
| `c1_wallet_is_build_request` | Fail | `Example.game.wallet x i` is not definitionally equal to `Build.request (x 0)`. |
| `c2_wallet0_is_withdrawal` | Fail | `(Example.game.wallet x 0).data.transfer` (`true`) is not definitionally equal to `(Build.request (x 0)).data.transfer` (`false`). |
| `c3_submit_is_constant` | Fail | `Example.game.submit iv v ds` is not definitionally equal to `B3Replay.offers`. |
| `c4_send_is_constant` | Fail | `Example.send iv v ds y` is not definitionally equal to `B3Replay.offers`. |
| `c5_trace_is_constant` | Fail | `rfl` type mismatch and recursion limit (`Example.supported` proves two supported tapes yield distinct traces). |
| `c6_answers_is_constant` | Fail | Recursion limit (`Example.supported` proves two supported tapes yield distinct answer vectors). |
| `c7_guess_is_none` | Fail | `Example.exampleRoute.guess` is not definitionally equal to `fun _ _ _ _ => none`. |

By contrast, rerunning [extract6ref/Extract6RefProbe.lean](extract6ref/Extract6RefProbe.lean) verbatim via a private `probe-lib/` overlay over the freshly compiled `compat/` modules (`extract6.Bounds`, `extract6.Joint`, `extract5.Campaign`, `b3replay.Joint3Wired`, `extract5.Checks`) still exited `0` (`2.13` s, `5,029,452` KiB RSS, `0` swaps), with all `6/6` theorems passing including `probe_gap_example_is_nonadaptive` (**measured** and **proved**). That outcome is expected because `extract7` left `extract6/Gap.lean` unchanged.

Three static elements remain inside `V2Model.Extract7.Example`, proved in [extract7ref/Extract7RefProbe.lean](extract7ref/Extract7RefProbe.lean):

- `probe_example_observe_trace_is_constant` confirms `(Example.logs.observe (plan G x) w).1 = B3Replay.tr`. The public oracle exchange supplied for acceptance is still the fixed `2,517`-entry fixture, disconnected from `queries (replies w)`.
- `probe_example_offers_and_logs_are_fixtures` confirms `Example.offersAt i i = B3Replay.offers i` and `Example.logs.trace (plan G x) w ∈ {Extract6.logAt 0, Extract6.logAt 1}`. The proofs in the submitted offers do not come from the sampled wallet key `x`, and the replay log does not come from an `18,937,114`-entry simulator run.
- `probe_example_guess_hardcodes_transfer` confirms `Example.guess v () 0 = candidates (read (Example.input 0)) 0`. Slot `0` of the ideal guesser embeds the fixed transfer fixture candidate prefix, leaving only `input 1` in `residual` (`L ≤ 1`). `probe_example_keys_contains_bad_key` confirms `zeroDigest24 ∈ (Extract7.keys 1).support`; `Extract7.abort` charges that `1 / p¹⁰` mass cleanly inside `gap`.

## 2. Analysis of `L` and numerical evaluation at `2²⁰` (check 2)

In [extract7/Adaptive.lean](extract7/Adaptive.lean), `packet g send P x w` pairs the replay trace `P.trace b w` with the submitted vector `b.submit (P.observe b w)` of `k` offers. For a fixed tape `w : Live.Tape n r`, `residual g send P path guess w` collects the image of all non-aborting key vectors `x : Keys h` (`GoodKey x`) whose packet fails `predicted path guess (projKeys x) (packet g send P x w)`, meaning the batch reader `read` returns some 6-limb candidate prefix `d` that the ideal guesser omits for at least one ideal permutation `π`. The quantity `L = Extract7.width g send P path guess` is the supremum of `(residual … w).card` over all tapes `w`, capped in the definition by `Fintype.card (Keys h) = p^(10h)`.

Because the adversary supplies `g` and `send`, the adversary controls `L`. Any key-dependent bit echoed into `P.trace` (through a hash query on a disclosed nullifier or commitment) or into `b.submit` (through an offer field or proof byte) creates distinct packets as `x` varies, and whenever `read` returns an unpredicted candidate prefix on those packets, every distinct packet adds to `residual`. `Routing.fixedTape` then union-bounds across all `L` uncovered packets and all `k` slots (`listCharge` on `L * k` candidates chosen before sampling `x`), yielding

    gap h k L = h / p¹⁰ + (L * k * h) / p⁶,

where `p = 2³¹ − 1`, `p⁶ ≈ 2^(185.999999996)`, and `p¹⁰ ≈ 2^(309.999999993)`.

At `h = 2²⁰` accounts and `k = 2²⁰` submissions, `h / p¹⁰ ≈ 2^(−289.999999993)` (`290.00` bits) and `k * h / p⁶ ≈ 2^(−145.999999996)` (`146.00` bits). The table separates **proved** inequalities in Lean (`probe_gap_thresholds_at_20_bits`, `probe_gap_vacuous_of_ge`, `probe_gap_vacuous_one_bit_per_offer`) from **estimated** base-2 logarithms computed in Python:

| Scenario (`h = 2²⁰`, `k = 2²⁰`, `p = 2³¹ − 1`) | `L` | `log₂(Lkh / p⁶)` | Security bits (`−log₂ gap`) | Status |
|---|---:|---:|---:|---|
| Ideal single extra packet (`Example`-like) | `1` | `−146.00` | `146.00` | **proved** `< 2⁻¹⁴⁵` |
| Threshold for `128` bits (`Lkh / p⁶ < 2⁻¹²⁸`) | `262,143` (`< 2¹⁸`) | `−128.00` | `128.00` | **proved** `2¹⁸` exceeds `2⁻¹²⁸` |
| Threshold for trivial bound (`Lkh / p⁶ < 1`) | `≈ 2¹⁴⁶` (`8.92 × 10⁴³`) | `0.00` | `0.00` | **proved** `2¹⁴⁶` exceeds `1` |
| One unpredicted 6-limb prefix (`a = p⁶`) | `p⁶` | `+40.00` | `−40.00` | **proved** `> 1` (`> 2⁴⁰` est.) |
| One 256-bit oracle reply (`r = 1, b = 2²⁵⁶`) | `2²⁵⁶` | `+110.00` | `−110.00` | **proved** `> 1` |
| One 10-limb commitment (`n = 1, a = p¹⁰`) | `p¹⁰` | `+164.00` | `−164.00` | **proved** `> 1` |
| `1` bit per offer (`s = 2`, `historyBound` `sᵏ`) | `2^(2²⁰)` | `+1,048,430` | `−1,048,430` | **proved** `> 1` |
| `1` bit per wallet reply (`a = 2`, `aⁿ`) | `2^(2²⁰)` | `+1,048,430` | `−1,048,430` | **proved** `> 1` |
| Worst-case `GoodKey` count (`(p¹⁰ − 1)^h`) | `(p¹⁰ − 1)^(2²⁰)` | `+325,058,414` | `−325,058,414` | **estimated** (unbounded in practice) |

Without a uniform bound `L ≤ 262,143` (under `2¹⁸`), `gap` fails the 128-bit target at `h = k = 2²⁰`. Without a bound below `2¹⁴⁶`, `Routing.comparison` and `Counts.counted` exceed `1` and give no probability bound at all. `Extract7.historyBound` yields `L ≤ bʳ aⁿ s` (or `bʳ aⁿ sᵏ` in `Counts.counted`), which grows exponentially in `r`, `n`, and `k` and still exceeds `1` as soon as a single reply carries `146` bits of unpredicted information. In the two-payment example, `gap 1 2 1 = 1/p¹⁰ + 2/p⁶ ≈ 2^(−185.00)` (**proved** `< 2⁻¹⁸⁴`), and adding the ideal reader term at budget `2⁶⁰` gives `< 2⁻¹²¹` (**proved**), matching `EXTRACT7.md`.

In [extract7/Counts.lean](extract7/Counts.lean), `formula` matches `EXTRACT7.md` identically: `exclusions d (t − d) = 2d(t − d) + 2d² + 1` (using natural-number subtraction) with `d = h + 5m` and `t = Q + u + 8769(Q + 1124n) + 141981181480k + k(18334n + 3)`. The extended reserve `workExt` accounts for memory writes and public serialisation inside `t`, whereas `Joint3Wired.operational` (`Pin3.runBatch`'s `OpCost.total`) continues to exclude both (**proved** in `Extract6RefProbe.probe_operational_still_opcost`).

## 3. Transcript alignment theorem statement (check 3)

In [extract7/Privacy.lean](extract7/Privacy.lean), `salts e` projects `(e.wit.salt, e.wit.changeSalt, if e.pub.kind = .privateTransfer then some e.wit.recipientSalt else none)` from a `SpendEntryB3`. A `Link z u w` requires a supported tape `w.1` whose observation `P.observe (plan G z.1) w.1` equals `projectView (label z.2)`, an accepted offer slot `w.2.1`, and a first-match byte hit in `v.2.find?` selecting a request `w.2.2` with `w.2.2.1 = u`. `readAt` is defined by a classical `if` test on `∃ w, Link g send P z u w`: on the positive branch it returns `salts (E.extractB3 (z.1, e.choose.1) e.choose.2.1)`, and on the negative branch it returns `salts (requestedEntry g menu z.1 u)`. `aligned` states

```lean
theorem aligned :
    replayTranscript g send acc menu P unused =
      Hist.transcript g send (openings g (walletOfAir g menu))
```

where `replayTranscript z` maps each delivered wallet request index `i` in `z.2.2.1.reverse` to `(i, Redirect3.answer g z.1 i, readAt g send acc menu P unused z i)` alongside `Hist.offers g send z.1 z.2`.

Three properties determine the strength of `aligned`:

1. `aligned` requires no hypothesis that a `Link` exists. When no supported tape observes `projectView (label z.2)` with an accepted byte match for request `u`, `probe_readAt_degenerates_without_link` (**proved**) shows `readAt` falls back to `requestedEntry`, which decodes `menu.rows z.1 u` directly via `B3.readRows` without invoking `E.extractB3`.
2. When a `Link` exists, `probe_selectedBy_reads_menu_not_solver` (**proved**) shows `allRows` evaluates directly to `some (menu.rows z.1 j.1)` independently of `P.trace` and without requiring `R.ok`. Fresh attacker offers have no wallet delivery in `z.2.2.1` and never satisfy `Link`.
3. `everyLink` ensures that even when multiple tapes match the same labelled view, every matching link produces the same three salts (since `selectedBy` uses the first byte match in `v.2.find?`, and `walletOfAir` applies the same `B3.readRows` decoder). `Extract7.joint` rewrites `replayTranscript` back to `Hist.transcript g send (openings g (walletOfAir g menu))` via `rw [aligned]` on its first proof line and then applies `V2Model.B3.Joint3.joint`. The theorem aligns the salt projections of repeated wallet requests with `E.extractB3` without modifying the rest of the transcript, discharging `R.ok`, or removing `replayEntry`'s `unused` fallback on rejected slots.

## 4. The five `native_decide` declarations (check 4)

A lexical scan across all `9` `.lean` files in `extract7/` found `native_decide` only at `extract7/Example.lean:164` (`distinctLogs`), which decides `((Extract6.logAt 0).head?.map Prod.snd) ≠ ((Extract6.logAt 1).head?.map Prod.snd)`. Zero `sorry`, `sorryAx`, `admit`, `axiom`, `opaque`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial` tokens appeared outside `#print axioms` lines (**measured**). Checking the three base axioms directly in `DirectAxioms.lean` (`1.86` s, `5,021,304` KiB RSS, `0` swaps, **measured**) confirmed:

- `V2Model.Extract6.tVerified`: `[propext, Classical.choice, Quot.sound, tVerified._native.native_decide.ax_1]`
- `V2Model.Extract6.wVerified`: `[propext, Classical.choice, Quot.sound, wVerified._native.native_decide.ax_1]`
- `V2Model.Extract7.Example.distinctLogs`: `[propext, Classical.choice, Quot.sound, distinctLogs._native.native_decide.ax_1]`

The exact `5` of `35` `extract7.*` rows in [extract7/axioms.tsv](extract7/axioms.tsv) carrying `native_decide` axioms are all restricted to the fixed `Fin 2` recorded fixtures (`Extract6.logAt`, `B3Replay.offers`, `Extract6.rootAt`, `Extract7.reference`):

| Module | Declaration | `native_decide` axiom(s) | Scope |
|---|---|---|---|
| `extract7.Example` | `V2Model.Extract7.Example.changes` | `Extract6.tVerified`, `Extract6.wVerified` | `logAt i`, `offers i` (`i : Fin 2`) |
| `extract7.Example` | `V2Model.Extract7.Example.supported` | `Extract6.tVerified`, `Extract6.wVerified`, `distinctLogs` | `logAt i`, `offers i`, head digest of `logAt 0` vs `1` |
| `extract7.Example` | `V2Model.Extract7.Example.nonemptyGuess` | `Extract6.tVerified`, `Extract6.wVerified` | `input 0` (`logAt 0`, `offersAt 0`) |
| `extract7.Subset` | `V2Model.Extract7.recorded` | `tVerified`, `wVerified` | `logAt i`, `offers i`, `rootAt i`, `reference i` |
| `extract7.Subset` | `V2Model.Extract7.onSubset` | `tVerified`, `wVerified` | `offers i`, `rootAt i`, `reference i` |

All other `30/35` `extract7.*` declarations (`prefixes`, `comparison`, `route`, `perView`, `adaptive`, `owner`, `historyBound`, `hasAnswer`, `selectedRows`, `blank`, `repeatSalts`, `requestedSalts`, `everyLink`, `aligned`, `joint`, `recover`, `checkedSubset`, `formula`, `counted`, `oneExtra`, `constants`, `freshInput`, `freshBound`, `abort`, `played`, `selected`, `linkedSpends`, `accepted`, `exampleRoute`, and `estimate`) depend only on `[propext, Classical.choice, Quot.sound]`. (Five of the `30` `extract6.*` rows in [extract7/axioms.tsv](extract7/axioms.tsv), namely `tRows`, `wRows`, `onBatch`, `authenticated`, and `payments`, retain their previously audited fixture-only `tVerified`/`wVerified` axioms.)

## 5. Clean capped recompile of all 22 targets and `#print axioms` (check 5)

In a new sibling directory on `BUILD_HOST` with an empty private `lib/` and read-only verified V2-PIN-5 dependencies on `LEAN_PATH` (`AspisV2/Funs.lean` `323ccaad…`, `AspisV2Prover/Funs.lean` `6dd16b61…`, `AspisV2Pool/Funs.lean` `5b6689ea…`; verified zero `extract6`/`extract7` `.olean` files in every dependency directory), all `22` targets in [extract7/lean.tsv](extract7/lean.tsv) compiled in table order via `extract6/one.sh` and `extract7/one.sh` using Lean `4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`) inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes (`-j1 -M7000 -DElab.async=false`, **measured**):

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 |
|---|---:|---:|---:|---:|---|
| `extract6.Views` | `0` | `2.93` | `5,047,088` | `0` | `439ce9b1…` (match) |
| `extract6.Reader` | `0` | `2.87` | `5,027,736` | `0` | `4d94b1d7…` (match) |
| `extract6.Project` | `0` | `2.42` | `5,027,276` | `0` | `e22d4490…` (match) |
| `extract6.Solve` | `0` | `5.15` | `5,332,340` | `0` | `a8472fba…` (match) |
| `extract6.Check` | `0` | `2.05` | `5,030,132` | `0` | `88626901…` (match) |
| `extract6.Extension` | `0` | `5.03` | `5,384,212` | `0` | `a478f1fd…` (match) |
| `extract6.AnyScan` | `0` | `5.65` | `5,643,896` | `0` | `61e2ef45…` (match) |
| `extract6.TransferLog` | `0` | `6.06` | `5,169,060` | `0` | `48e06ba1…` (match) |
| `extract6.WithdrawalLog` | `0` | `5.70` | `5,167,068` | `0` | `0f7cb88c…` (match) |
| `extract6.Gap` | `0` | `3.44` | `5,135,168` | `0` | `70791694…` (match) |
| `extract6.Transfer` | `0` | `191.90` | `5,077,856` | `0` | `3b54f7d9…` (match) |
| `extract6.Withdrawal` | `0` | `146.06` | `5,086,112` | `0` | `90851a79…` (match) |
| `extract6.Chain` | `0` | `2.37` | `5,047,484` | `0` | `20b58cf9…` (match) |
| `extract7.Routing` | `0` | `2.68` | `5,058,468` | `0` | `1c94ab4d…` (match) |
| `extract7.Adaptive` | `0` | `2.91` | `5,059,996` | `0` | `d56e635f…` (match) |
| `extract7.Selected` | `0` | `2.03` | `5,031,348` | `0` | `ea43b7c3…` (match) |
| `extract7.Example` | `0` | `3.29` | `5,074,732` | `0` | `4ee5a2b3…` (match) |
| `extract7.Privacy` | `0` | `2.53` | `5,049,916` | `0` | `ace2c3de…` (match) |
| `extract7.Joint` | `0` | `2.36` | `5,040,484` | `0` | `0bea2d6b…` (match) |
| `extract7.Subset` | `0` | `2.03` | `5,046,792` | `0` | `89b12b2c…` (match) |
| `extract7.Counts` | `0` | `2.23` | `5,056,548` | `0` | `c7f5d1a5…` (match) |
| `extract7.Fresh` | `0` | `2.57` | `5,048,488` | `0` | `755a89d6…` (match) |

Summed wall time was `404.26` s, peak RSS `5,643,896` KiB (`extract6.AnyScan`), `0` swaps, `0` warnings, `0` errors, and `65/65` `#print axioms` entries matching [extract7/axioms.tsv](extract7/axioms.tsv) verbatim. A grep across `docs/v2-128/EXTRACT7.md` and `docs/v2-128/extract7/` found zero leaked login names, host addresses, or local home-directory paths (**measured**). The temporary `26M` build-host workspace was deleted after collecting logs.

## 6. Remaining obligations

1. Establish a useful uniform bound `L < 2¹⁸` (at `h = k = 2²⁰`), or replace the union bound over residual packets with a tighter adaptive routing argument, for the implemented wallet disclosures, proofs, and hash queries, where the adversary controls both submissions and queries.
2. Construct a genuinely coupled adaptive example whose public observation trace (`logs.observe`), submitted proofs (`offersAt`), and complete replay trace (`logs.trace`) all arise jointly from the running simulator on real account keys, rather than pairing two client queries with fixed public fixtures.
3. Discharge `Extract7.onSubset` (canonicality and `108` equations on the `256` fibres chosen by `v2Scan`, plus SHA-256 verification and archive-to-model correspondence) on the complete `18,937,114`-entry binary recordings, and retire or repair the retained `commits ≠ []` witness-smuggling branch in `b3replay/LinkedExtract.lean`.
4. Prove adaptive readiness (`R.ok`), `complete`, `Journal`, `compareViews`, `ReplayInputs`, and `MeteredRun` receipts for all eight reductions (instrumenting memory writes and `publicBytes` in `CostM`), eliminate `replayEntry`'s `unused` fallback on rejected slots if desired, and close the SHA-256 birthday term, Poseidon2-24 assumptions, bounded-history checks, `assetId` separation, and refinement to the pinned V2-PIN-5 Aeneas translations (`323ccaad`, `6dd16b61`, `5b6689ea`) and ELFs (`72256713`, `48502802`) within `1,299,999` CU in one Solana transaction.

## Where this comes from

This report audits branch `v2-128-extract7` at commit `6f2c78c283a` (Lean sources `58e2b93322f`) from referee branch `v2-128-extract7ref` against [V2-PIN-5](V2-PIN-5.md) (base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`). The audited specification is [docs/v2-128/EXTRACT7.md](EXTRACT7.md). The new adversarial probes are [docs/v2-128/extract7ref/Extract7RefProbe.lean](extract7ref/Extract7RefProbe.lean) (`d88047c19e4799dcc4ff505e30a42d45df6ac10e4d2f25d7939e4b6c7051b5ab`) and [docs/v2-128/extract7ref/NonAdaptiveProbe.lean](extract7ref/NonAdaptiveProbe.lean) (`58cc5ac8de6ac71f1225fd4d2d153ebb76bea47b486e7c9b54c4fb244b9d565c`), alongside the unchanged verbatim rerun of [docs/v2-128/extract6ref/Extract6RefProbe.lean](extract6ref/Extract6RefProbe.lean) (`c372a05f03c06bc7c17e8cfbf0ae7d832f1df984229882bf4ef1d01659ac0ba8`). No Rust source, overlay, pin manifest, release file, or file outside `docs/v2-128` was modified.
