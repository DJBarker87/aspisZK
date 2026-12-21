# Independent adversarial referee report on `JOINT.md`

**Verdict: ACCEPT-WITH-SCOPE.** I audited [JOINT.md](JOINT.md) and the seven Lean modules in [docs/v2-128/joint/](joint/) at commit `4b7fb0b2538` (Lean sources at `aaf418f03c2`) against candidate [V2-PIN-4](V2-PIN-4.md) and the joint-line gate [V2-PIN-5](V2-PIN-5.md). Both gate scripts passed before I began (`pin_check4.sh` 35/35 and `pin_check5.sh` 38/38, **measured**). Clean compilation of all seven `joint` modules from zero pre-existing target object files succeeded on `BUILD_HOST` in isolated `6G/8G` zero-swap scopes (`15.63` s summed wall time, `4,957,192` KiB peak RSS, `0` swaps, zero warnings, **measured**), and all `22/22` `#print axioms` checks depended only on `propext`, `Classical.choice` and `Quot.sound` (**proved**). A new adversarial probe, [JointRefProbe.lean](jointref/JointRefProbe.lean), compiled with exit `0`, zero warnings and `6/6` standard-axiom theorems (`2.69` s, `4,994,752` KiB peak RSS, `0` swaps, **measured**).

The model-level theorem `V2Model.B3.Together.joint96` genuinely couples soundness, double-spend prevention, ledger conservation, redirect resistance and B3 privacy onto one adaptive campaign distribution, one key law, one submission function and one simulator tape. Three material scope conditions govern acceptance. First, the near-equality of the `M = 128` and `M = 155` figures in [JOINT.md](JOINT.md) arises because `joint/Bound.lean` defines a quadratic curve `(t / 2^M)^2` rather than the linear attack-work curve `t / 2^128` used in [WORK.md](WORK.md) and `REFEREE-D1CAMPAIGN`; replacing the quadratic curve by the linear curve at `Q = 2^96` breaks the `price 128` cap and drops the work-normalised figure from `133.601650` bits to `125.672142` bits (**proved** and **calculated**). Second, `birthday 155` is strictly smaller than the ideal-permutation `saltCRBound` by a factor of `4.500000021` (**proved** and **calculated**). Third, the concrete example in [Dialogue.lean](joint/Dialogue.lean), [Example.lean](joint/Example.lean) and [Settled.lean](joint/Settled.lean) exercises the retrying B3 prover for privacy, yet degenerates on acceptance, extraction, change value and collision risk.

Target not yet established. Demonstrating more than 128 bits of classical security without grinding within 1,300,000 CU for verification and pool settlement in one Solana transaction after proof staging requires resolving the obligations listed in Section 6.

## 1. Shared adversary, oracle and submissions

I checked [joint/Campaign.lean](joint/Campaign.lean), [joint/Bound.lean](joint/Bound.lean), [joint/Limits.lean](joint/Limits.lean), [redirect3/Game.lean](redirect3/Game.lean) and [b3model/Settlement.lean](b3model/Settlement.lean) to determine whether `joint96` couples one adversary across all five properties.

In `Campaign.lean`, the real law `actual = Live.jointCampaign law (Retry.real g menu)` and the ideal law `ideal = Live.jointCampaign law (Sample.sim g)` share the same key distribution `law`, the same game `g` and the same deterministic submission map `(plan g z.1).submit (projectView z.2)`. The `transcript` function pairs `history g read z` with all `k` submitted offers on both sides. The `history` map retains `z` itself, which includes the full wallet key vector `Keys h`, so the distinguishing comparison `Close left right (D n r)` holds even against tests that know the secret keys. The `result` predicate evaluates `unsound`, `Close left right (D n r)` and the combined bound on the same `actual` campaign law.

Inside `bad` (`Campaign.lean:24–35`), witness validity (`Spend e.pub e.wit`), `LedgerValidB3 d1 L`, integer `conserved L`, salt uniqueness (`¬ repeatedB3 L`), commitment and nullifier protection (`intact`), single consumption (`¬ spentTwice L`) and absence of a duplicate-origin nullifier claim (`¬ Settlement.reported L (report z)`) are quantified under a single existential simulator tape `sw ∈ (simWorldLaw v2EquivF_comp n r).support` satisfying `view g R z = v` and `R.ok x sw`. Redirect `win` and `altered ∧ ¬ conflict` refer to the same `g`, `x` and `v`. In `settlement` (`Bound.lean:58–80`), all six bad events are bounded on the same joint tape distribution `μ = Live.simTapeJoint law n r` via union bounds (`splitMass`), requiring no independence between searches.

Four genuine limitations on this coupling remain, and each is stated in [JOINT.md](JOINT.md) or follows from the signatures:

- The submission function `g.submit : start → View I → List Disclosure → Fin k → Offer` receives the query log and request indices (`View I = Trace × List I`), not the prover reply `Result` or the client output `V`. A reply can influence submissions only indirectly through later oracle queries or payment requests.
- The claim function `report : Sample N N r → Claim` operates on the simulator tape `Sample N N r` rather than on `Live.CampaignOut I V`.
- The caller SHA-256 budget `Q` is common across the campaign via `Meter g A law Q`, whereas the auxiliary allowance `U = 68,172,904,398,848` bounds each of the five Poseidon2 reductions separately (`Q + U + 4` or `Q + U + 6`) rather than jointly summing all five reductions under one `U`.
- The three execution relations `nfRun`, `saltRun` and `openRun` are unconstrained parameters of type `PMF Ω → (Ω → Option α) → (Ω → Receipt k) → Prop`, so Lean does not enforce that the reductions accounted for by `Costed` execute the actual client or evaluate the fixed Poseidon2 permutation.

The conservation predicate `conserved L` (`Bound.lean:15–17`) equates `∑ inputValue` with `∑ (outputValue + changeValue + feeAmount)` across `L.spends` only. It does not equate deposits against withdrawals and fees across the pool.

## 2. Recomputing the `M = 128` and `M = 155` bounds

In [JOINT.md](JOINT.md), the calculated `joint128` and `joint155` bounds agree to six significant figures (`4.7948564303 × 10⁻¹²` versus `4.7948561592 × 10⁻¹²`), whereas `REFEREE-D1CAMPAIGN` reported that setting Poseidon2 to its 128-bit design level loses `6.616` to `7.930` work-normalised bits at `Q = 2⁹⁶`. I recomputed all quantities from exact Python `Fraction` arithmetic and verified `python3 -B docs/v2-128/joint/figures.py --check` (exit `0`, exact match against [joint/figures.tsv](joint/figures.tsv), **calculated**).

Both documents are arithmetically correct for their respective collision curves. The discrepancy comes from choosing a quadratic curve versus a linear curve:

- `joint/Bound.lean:32` defines `birthday level t := min 1 (((t : ℝ) / 2^level)^2)`. At `Q = 2⁹⁶` and `t = Q + U`, `(t / 2¹²⁸)² ≈ 2⁻⁶⁴`, so the five-search sum `P₁₂₈` is `2.7105054312 × 10⁻¹⁹` (`2⁻⁶¹·⁶⁷⁸⁰⁷²`). That term is `24.076` bits smaller than the recovery term `A = 4.7948561491 × 10⁻¹²` (`2⁻³⁷·⁶⁰¹⁶⁵⁰`), which is dominated by the STARK algebra charge `s f · 659 / (1000 · 2¹³³)`. At `M = 155`, `P₁₅₅ = 1.5046327691 × 10⁻³⁵` (`2⁻¹¹⁵·⁶⁷⁸⁰⁷²`), which is `78.076` bits smaller than `A`. Adding either quantity to `A` changes only the seventh significant digit.
- `REFEREE-D1CAMPAIGN` (following [WORK.md](WORK.md) and the `B128` row in [b3model/grid.py](b3model/grid.py)) defines the linear curve `R(t) = min(1, t / 2¹²⁸)`. At `Q = 2⁹⁶`, `R(t + 6) ≈ 2⁻³²`. Putting only the two opening terms on `R` yields `2 R(t + 6) ≈ 2⁻³¹`, which exceeds `A` by a factor of `97` and drops the work-normalised figure from `133.601650` bits to `126.985221` bits (`−6.616` bits). Putting all five Poseidon2 terms on `R` yields `5 R(t) ≈ 2⁻²⁹·⁶⁷⁸⁰⁷²` and `125.672142` work-normalised bits (`−7.930` bits).

I proved both inequalities in Lean inside [JointRefProbe.lean](jointref/JointRefProbe.lean): `probe_linear128_below_126_work_bits` shows `(1 : ℝ) / 2³⁰ < ceiling linearDesign N0 N0 Q0 K0 Q0 U0 N0`, and `probe_linear128_refutes_price128` shows that `linearDesign` exceeds the `price 128` ceiling `0.659000100 · 2⁻³⁷` (**proved**).

| Curve at `Q = 2⁹⁶`, `n = h = m = 2²⁰`, `k = 2⁴⁰` | Five-search sum `P` | Joint bound `L` | `−log₂ L` | Work-normalised `−log₂(L / Q)` | Saturation `log₂ Q_sat` |
|---|---:|---:|---:|---:|---:|
| Quadratic `C₁₅₅(v) = min(1, (v/2¹⁵⁵)²)` (`JOINT.md`) | `1.5046327691 × 10⁻³⁵` | `4.7948561592 × 10⁻¹²` | `37.601650` | `133.601650` | `127.695390` |
| Ideal capacity `2·crBound + 3·saltCRBound` (`B = S`) | `4.6643616058 × 10⁻³⁵` | `4.7948561592 × 10⁻¹²` | `37.601650` | `133.601650` | `127.695390` |
| Quadratic `C₁₂₈(v) = min(1, (v/2¹²⁸)²)` (`JOINT.md`) | `2.7105054312 × 10⁻¹⁹` | `4.7948564303 × 10⁻¹²` | `37.601650` | `133.601650` | `126.643953` |
| Linear `R(v) = min(1, v/2¹²⁸)` on 2 openings only | `4.6566128731 × 10⁻¹⁰` | `4.7045614347 × 10⁻¹⁰` | `30.985221` | `126.985221` | `126.622616` |
| Linear `R(v) = min(1, v/2¹²⁸)` on all 5 searches | `1.1641532183 × 10⁻⁹` | `1.1689480744 × 10⁻⁹` | `29.672142` | `125.672142` | `125.593074` |

Which curve is appropriate depends on the assumption one accepts for fixed Plonky3 `0.6.1` Poseidon2-24 (`R_F = 8, R_P = 22`). A ten-limb Mersenne-31 output has `p⁵ ≈ 2¹⁵⁴·⁹⁹⁹⁹⁹⁹⁹⁹⁷` birthday scale, so an ideal random permutation yields a quadratic curve near `(v / p⁵)²`. The fixed permutation targets 128-bit classical security rather than 155-bit or 256-bit security. Under the standard concrete 128-bit attack-work assumption `Adv(t) ≤ t / 2¹²⁸`, the linear curve is right and the `M = 128` cost is `7.930` work-normalised bits (`125.672142` bits across all five terms, `126.985221` bits if only the two openings use `t / 2¹²⁸`). The quadratic curve `(t / 2¹²⁸)²` is strictly stronger by a factor of `2¹²⁸ / t ≈ 2³²` at `Q = 2⁹⁶` and matches a 256-bit hash birthday assumption, which requires an unproved claim that no non-generic collision attack beats generic 256-bit birthday search on width-24 Poseidon2 with `R_F = 8, R_P = 22`. In addition, [JOINT.md](JOINT.md) line 9 rounded both `joint128` (`4.7948564302769791 × 10⁻¹²`) and `joint155` (`4.7948561592264360 × 10⁻¹²`) upwards accurately; my exact check gave `f − 1 = 2.287678 × 10⁻²⁹` (from `(a p⁵)⁵⁸`) and confirmed `price 128` and `price 155` in `Limits.lean:21–23`.

Comparing `C₁₅₅` with the ideal-permutation curves reveals a second numerical gap. Because `p⁵ < 2¹⁵⁵`, `(2¹⁵⁵ / p⁵)² = 1.000000004657`, so `crBound(t + 4) / C₁₅₅(t + 4) = 1.000000005` and `saltCRBound(t + 6) / C₁₅₅(t + 6) = 4.500000021`. In [JointRefProbe.lean](jointref/JointRefProbe.lean), `probe_birthday155_below_saltCRBound` proves `birthday 155 (Q + U + 6) < saltCRBound (Q + U + 6)` (**proved**). Thus `M = 155` is slightly stronger than even an ideal random permutation for `NullifierHashCR_24` and `4.5×` stronger for `SaltFamilyCR_24`.

## 3. Audit of the premise list and satisfiability

I checked all 22 table rows in [JOINT.md](JOINT.md) against the parameters of `joint96` (`Limits.lean:39–74`). Every premise is present, no adopted runtime row enters the model theorem (confirmed by the 22 `#print axioms` reports), and the distinction between cryptographic assumptions and open refinements matches the Lean types:

- **Crypto assumptions (5 rows):** Shared random oracle (Bellare–Rogaway 1993, `doi.org/10.1145/168588.168596`); `D1Route.Model.law` (projected 6-limb ideal-permutation law for fixed Poseidon2-24, `eprint.iacr.org/2023/323`); and `nfSecure`, `saltSecure`, `openSecure` (`CR` games in Rogaway–Shrimpton 2004, `eprint.iacr.org/2004/035`, specialised to `capped level`). As [JOINT.md](JOINT.md) notes, neither citation proves these concrete curves for the fixed V2 Poseidon2-24 truncation.
- **Open refinements (17 rows):** `law` key independence/uniformity, `g` game/report correspondence, `menu`, `normalised`, `batch.validate`, `batch.fresh`, `Replay.projection`, `Replay.failure`, `Meter`, `Pool` history, `allSlots`/`p.markers`, `reg`, `complete`, `D1Route.Model` reader/routing construction, `D1Route.Model` meter/guesses, abstract `Runs` relations (`nfRun`, `saltRun`, `openRun`) and the five `Costed` records. Splitting `D1Route.Model` into its open routing construction and its cryptographic distributional assumption is accurate.

No premise hides the full conclusion of `joint96`, yet auditors should note where major conclusions enter directly as premises rather than being proved inside `joint96`:

- `Replay.failure` (`b3model/Privacy.lean:115`) supplies the entire adaptive STARK/RO extraction error bound `∀ x, mass τ (fun sw => ¬ R.ok x sw) ≤ overhead n Q` as an assumption. On the soundness side, `joint96` composes that premise with the collision reductions; on the privacy side, `Retry.campaign` genuinely discharges `Close actual ideal (D n r)` from `menu`, `normalised`, `B3COUPLE` and `B3RANK`.
- `allSlots : settles g batch p` yields the first conjunct of `joint96` (`g.accept → E.extractB3 z i ∈ (ledger ...).spends`) directly by `List.mem_map_of_mem`.
- `batch.fresh` supplies valid B3 witnesses for fresh acceptances and `batch.validate` supplies public payment validity on good tapes.

The hypotheses of `joint96` are consistent as abstract mathematical types (for instance, at `level = 0`, `capped 0 = 1` satisfies all three `CR` bounds trivially, and `t + 6 < 2¹²⁸` is proved inside `joint96`). However, no concrete Lean instantiation of `joint96` exists at `n = 2²⁰, Q = 2⁹⁶, k = 2⁴⁰`, and at `level = 155` the ideal-permutation salt bound `saltCRBound (t + 6)` exceeds `capped 155 (t + 6)` by `4.500000021×` (**proved**).

## 4. Non-vacuity of the instances

The instances in [Dialogue.lean](joint/Dialogue.lean), [Example.lean](joint/Example.lean), [Settled.lean](joint/Settled.lean) and [Linked.lean](joint/Linked.lean) are partially genuine and partially degenerate, in a specific way that differs from `One.experiment` and mirrors what `REFEREE-B3CHAIN2` found for `formatAccept` and `coupleGame`.

On the privacy side, `Dialogue.lean` genuinely executes the seeded, retrying B3 prover `Retry.real game menu`, queries the random oracle on `[]`, and stores `(res, d)` in `Out = Result × Digest`. Unlike `One.experiment`, which replaced `real` and `idealDraws` with a constant ignoring the prover output, `Example.instanceB3` exercises a non-trivial `Close actual ideal (D 1 1)` comparison.

On the soundness, acceptance, PIN-5 and collision-risk sides, the instances are degenerate:

- `Example.game.accept _ a := ∃ k, a = One.offer (Build.request k)` ignores the oracle trace completely and accepts empty-proof offers with `proof = []` and `claims = []` (`probe_example_degenerate_acceptance_and_extraction`, **proved**). That predicate is strictly weaker than `REFEREE-B3CHAIN2`'s `formatAccept`.
- `Example.batch.extract` always returns `none` (`probe_example_degenerate_acceptance_and_extraction`, **proved**), `Example.batch.validate` ignores the submitted offer and returns `(Build.request (x 0)).valid`, and `Example.batch.fresh` succeeds vacuously because `v.2 = [()]` rules out `Live.fresh`.
- Both `Example` and `Settled` reuse `Build.wTraceLog` (input `137`, withdrawal `100`, fee `37`, change `0`). `probe_example_zero_change` shows that `cellM _ 508 6 = 0` in both instances and `¬ Build.passesChange (Build.wTraceLog (x 0))` (**proved**), so the PIN-5 Rust prover guards reject every request from those menus.
- In `Example.risk`, all six search probabilities are proved equal to `0` via `One.impossible` because `inputs` has length `1`, `answers` is `none`, `notesB3` has length `1`, `spends` has length `1` and `Example.report` compares the deposit note to itself (`probe_example_report_self_pair`, **proved**).
- In `Settled.postCampaign`, adding the zero-value `changeNote` to `notesB3` prevents length-1 elimination, so `serial`, `salt` and `opening` remain unproved hypotheses (`Settled.lean:81–84`).
- In `Linked.linkedSlots`, the `D1Replay` PIN-4 offers enter only at the public offer boundary with `admitted : ∀ i, Pin3.accepts 2535 tr (offers i) → g.accept tr (offers i)` as an explicit hypothesis; no B3 `Game`, `Menu`, `Batch` or `Pool` is constructed.
- `Example.instanceB3` and `Settled.postCampaign` call `joint` at `(n = 1, r = 1, k = 1, h = 1, u = 4096, m = 1)`, not `joint96`.

## 5. Clean capped recompile and `#print axioms` audit

I verified all seven SHA-256 digests in [joint/sources.sha256](joint/sources.sha256) against the local worktree and confirmed zero occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `opaque`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern` or `partial` in `docs/v2-128/joint/*.lean` outside `#print axioms` lines (**measured**).

In a new sibling workspace on `BUILD_HOST` containing a symlink only to the untouched upstream `.olean` library (`upstream-lib`) and zero pre-existing `joint/*.olean` files, I compiled all seven `joint` modules plus [JointRefProbe.lean](jointref/JointRefProbe.lean) sequentially with Lean `4.36.0-rc2` (`b35cb10c`) via `lake env lean -j1 -M7000 -DElab.async=false` inside separate `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroups (**measured**):

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Warnings | SHA-256 | `#print axioms` |
|---|---:|---:|---:|---:|---:|---|---|
| `joint.Bound` | `0` | `1.87` | `4,884,532` | `0` | `0` | `bfd797de6cc2316455ad6362606aec4fbeea8c0e41e49fca721fd70f71cc745c` | `2/2` standard |
| `joint.Campaign` | `0` | `2.14` | `4,881,104` | `0` | `0` | `79dce2b8249793813d742d4d18aa46177b12db25dd0038f44e927b63ab16688a` | `4/4` standard |
| `joint.Limits` | `0` | `3.32` | `4,903,728` | `0` | `0` | `1b47d849eeb9c09d0e97992a2edd351e6e3ef6f21bda3b5eae6c0d48622d8566` | `2/2` standard |
| `joint.Dialogue` | `0` | `2.01` | `4,875,292` | `0` | `0` | `d598f8e81ba602a4b50eb687ca8d739556ec49ab4bb4490f699a5ae26da930b3` | `4/4` standard |
| `joint.Example` | `0` | `2.38` | `4,885,504` | `0` | `0` | `976bc8dff7473b3adf2140aa5aa46b94233470396836932036cf7b27f15f118a` | `5/5` standard |
| `joint.Settled` | `0` | `2.13` | `4,883,304` | `0` | `0` | `02a4c4d692c4520ef99ea9e98ea7036dabdbb27401b4ee223a1b87e4c30cdbac` | `3/3` standard |
| `joint.Linked` | `0` | `1.78` | `4,957,192` | `0` | `0` | `af0c8d6cfb6999f2265d89e0a6fc3d48a390a1e64761dfadd9d83e3f1ea6ad2b` | `2/2` standard |
| **Subtotal (7 `joint` modules)** | **`0`** | **`15.63`** | **`4,957,192`** | **`0`** | **`0`** | Exact match with [joint/sources.sha256](joint/sources.sha256) | **`22/22` standard** |
| `jointref.JointRefProbe` | `0` | `2.69` | `4,994,752` | `0` | `0` | `14b3ff2760154df26e53275af056cafb0b896adff43a2f2524f15ebb2e919082` | `6/6` standard |

Every `#print axioms` line across all `22` `joint` declarations and all `6` probe declarations reported `[propext, Classical.choice, Quot.sound]` only.

## 6. Remaining obligations

Before claiming more than 128 bits of classical security without grinding within 1,300,000 CU for verification and pool settlement in one Solana transaction:

1. Reconcile the quadratic `C_M(t) = min(1, (t/2^M)^2)` wording in [JOINT.md](JOINT.md) with the linear 128-bit attack-work assumption `R(t) = min(1, t/2¹²⁸)` (which drops `Q = 2⁹⁶` work-normalised security to `125.672142` bits across all five searches), and document that `C₁₅₅` is `4.5×` tighter than the ideal-permutation `saltCRBound`.
2. Resolve the SHA-256 `2¹²⁸` generic birthday limit and justify the cryptographic assumptions on the fixed Plonky3 `0.6.1` Poseidon2-24 permutation (`D1Route.Model.law`, `nfSecure`, `saltSecure`, `openSecure`).
3. Close the open model-to-code refinements listed in Section 3, especially proving `Replay.failure`, `batch.fresh` and operational metering of `Runs`/`Costed` (including a joint auxiliary budget across all five reductions), extending `g.submit` to depend on prover replies and client state, and relating `conserved L` to pool-wide deposits and withdrawals.
4. Build a non-degenerate B3 instance using nonzero-change PIN-5-admissible traces, full proof-byte verification in `game.accept` and non-vacuous `batch.extract` and `report` functions.
5. Prove correspondence to the pinned Aeneas translations (`AspisV2/Funs.lean` `ece31aa1`, `AspisV2Prover/Funs.lean` `24c8e54d`, `AspisV2Pool/Funs.lean` `d9243c1d`), SBF compilation and Solana runtime settlement within 1,300,000 CU after proof staging.

## Where this comes from

This report audits branch `v2-128-joint` at commit `4b7fb0b2538` (Lean sources at `aaf418f03c2`) from referee branch `v2-128-jointref`. The audited specification is [docs/v2-128/JOINT.md](JOINT.md), with Lean sources in [docs/v2-128/joint/](joint/), exact figures in [docs/v2-128/joint/figures.tsv](joint/figures.tsv), and the adversarial probe in [docs/v2-128/jointref/JointRefProbe.lean](jointref/JointRefProbe.lean). No Rust source, overlay, pin manifest or file outside `docs/v2-128` changed, and no CU measurement was performed.
