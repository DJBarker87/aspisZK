# Independent adversarial referee report on `HISTEXT.md`

**Verdict: ACCEPT-WITH-SCOPE.** I audited [HISTEXT.md](HISTEXT.md) and the fourteen Lean modules in [docs/v2-128/histext/](histext/) at commit `d0723d39daf` against candidate [V2-PIN-4](V2-PIN-4.md) and the joint-line gate [V2-PIN-5](V2-PIN-5.md). Both gate scripts passed before I began (`pin_check4.sh` `35/35` and `pin_check5.sh` `38/38`, **measured**). Clean compilation of all fourteen `histext` modules from zero pre-existing target object files succeeded on `BUILD_HOST` in isolated `6G/8G` zero-swap scopes (`32.30` s summed wall time, `4,961,860` KiB peak RSS, `0` swaps, `0` warnings, **measured**). All `60/60` `#print axioms` checks depended only on `propext`, `Classical.choice` and `Quot.sound` (or no axioms), reproducing the recorded `axioms.tsv` digest `a928fa7dc71c4f2c0e22907a3b219d4fee47786acbbad3b68f7a909c9f55e359` (**proved**). A new adversarial probe, [HistExtRefProbe.lean](histextref/HistExtRefProbe.lean), compiled cleanly with exit `0`, `0` warnings and `6/6` standard-axiom theorems (`2.75` s, `4,955,972` KiB peak RSS, `0` swaps, **measured**).

The model-level theorem `V2Model.B3.Hist.joint96` genuinely replaces four abstract inputs of `V2Model.B3.Together.joint96` with concrete constructions over one shared campaign tape: a shared-index byte-trace extractor charged at `W = 468,396,896,900,244,925,496,667,316,158,464` model operations, an inductive pool transition system authenticating historical anchors, an extended submission interface carrying the client's final output `V`, and a one-sided prefix-match routing comparison. Five material scope conditions govern acceptance:

1. **Quadratic versus linear Poseidon2 curves (item (a)).** Because [HISTEXT.md](HISTEXT.md) was built on [JOINT.md](JOINT.md) before `REFEREE-JOINT`, `histext/Joint.lean` inherits the quadratic curve `C_M(v) = min(1, (v/2^M)^2)`. Under the linear 128-bit attack-work curve `R₁₂₈(v) = min(1, v/2¹²⁸)` across all eight Poseidon2 searches at the extraction-shifted budget `t = Q + U + W`, the bound rises from `1.99579472 × 10⁻¹¹` (`131.544246` work-normalised bits) to `1.10138256 × 10⁻⁵` (`112.470325` work-normalised bits, a `19.073921`-bit drop), exceeding the `M = 128` illustration ceiling `2.743 × 2⁻³⁷` by more than `550,000×` (**proved** and **calculated**).
2. **Indexing dominates the `4.68 × 10³²`-operation charge (item (b)).** Of `W`, `99.999999975%` comes from `5,912 × (Q + 1,124n)` (indexing the byte trace once in dual tries), shifting `t` and `b` upward by `5,913×` (`12.529675` bits). The underlying `Cost3` extractor resolves the `REFEREE-XCOST` shared-trie and stereographic-scaling defects, while retaining unmetered `publicBytes` serialisation (now also inside `Select.matchesM`), omitted memory writes, and an unproved conversion premise (`recorded`) equating one elementary model operation to one Poseidon2-24 call.
3. **Wire and AIR mismatch between PIN-4 and PIN-5 (item (c)).** The imported `V2.Cost3` byte reader checks `ASPIS5F4`, `DOMAIN_TAG ...-fg4`, and the PIN-4 transcript grammar, whereas `Hist.Tree`, `Hist.History` and `Hist.Batch` model the B3 occupancy schedule (`138` links, `213` active rows, `pair_leaf_compress_24`). `probe_pin5_magic_rejected_by_cost3` proves that `V2.Cost3.checkMagicM` rejects any `ASPIS5F5` header at byte `7` (**proved**), so `Hist.joint96` matches neither `V2-PIN-4` nor `V2-PIN-5` end to end.
4. **Premises shifted into structures rather than discharged.** `Pool.prior` moves into `PaymentAt.valid` inside `Journal.actions`; `allSlots` moves into `Journal.slots` and `Journal.accepted`; `Batch.fresh` moves into `ReplayInputs.transfer` (via `online`, which retains the unconstructed B3 `OrderedTables` registration); and `Replay.failure` splits into a proved `clashBound` (`245ns/2²⁵⁶`), a proved `Exchange.reduction`, and a `1124ns/2²⁵⁶` slack inside `compareViews`.
5. **Unbounded history and separate per-search auxiliary budgets.** `Journal` places no upper bound on `(j.actions z).length` or `(previous z).length`, and `extra` bounds each of the three history searches separately from `U` and from each other.

Target not yet established. Reaching more than `128` bits of classical security without grinding within `1,300,000` CU for verification and pool settlement in one Solana transaction after proof staging requires closing the obligations in Section 6.

## 1. Before-and-after audit of the four changes

### 1.1 Batch extraction with a shared byte index and charged extraction work

**Before (`V2Model.B3.Together.joint96`, `joint/Limits.lean:57–78`).** The theorem took an opaque `batch : Batch g v2Geometry` (supplying `observe`, `extract`, `ok`, `validate` on `ok`, and `fresh`), a caller meter `a : Meter g A law Q`, a replay bundle `b : Replay g A R Q` (containing `projection` and `failure`), `route : D1Route.Model μ (answers g R) S O N (Q+U)`, and five `Costed` records each budgeted at `(Q, U)`. No extractor cost entered `t = Q + U`.

**After (`V2Model.B3.Hist.joint96`, `histext/Joint.lean:78–123`).** The theorem constructs `batch G P validate` (`Batch.lean:145–153`) using `Pin3.runBatch`, which runs `indexByteTraceM z` once and invokes `readD1M` per offer `i : Fin k` on the shared index. It removes `batch` and `b`, and introduces:

- `P : ReplayLog (I × Option V) V N r K` (`observe` and `trace`),
- `validate : ∀ tr a, g.accept tr a → Payment.validPublic a.pay` (global rather than conditioned on `ok`),
- `data : ReplayInputs G P` (`aux`, `log`, `transfer`),
- `shape : ∀ x t, t ∈ (simWorldLaw ...).support → (P.observe (plan G x) t).2.length = N`,
- `proj : compareViews g send R (replayLoss N r)`, and
- `recorded W` records for each of the eight reductions, lifted by `furnish` into `Costed ... Q (u + reserve)` with `reserve = work (Q + 1,124n) K + K(6,112n + 2)`.

**Did the premises really go away?** Partially, with clear progress on extraction correctness and cost. `Batch.extract` and its cost bound genuinely became constructive (`Pin3.runBatch`, `solve`, `cost`, `work96`). `Replay.failure` genuinely broke down into two proved probability bounds (`clashBound` at `245ns/2²⁵⁶` via `prob_txDigestHit_le`, and `probability` via `Exchange.reduction ... v2_proximity`) plus the remaining slack `replayLoss = 1,124ns/2²⁵⁶` in `compareViews`. By contrast, `Batch.fresh` moved into `ReplayInputs.transfer`, which requires every fresh acceptance outside `clash` on a separated trace to satisfy `online` (`Online.lean:33–47`). Inside `online`, the final conjunct requires an `OrderedTables` registration of the B3 `equations` inside `V2.Refine.Fwd8.Pin3.OrderedTables` for every lift `v`; [HISTEXT.md](HISTEXT.md) records that this concrete registration remains unconstructed. `ReplayInputs.aux` depends on `(x, t.1)` and is independent of the random-oracle word tape `t.2`, so `probability` validly conditions on `t.1` before invoking `Exchange.reduction`.

**Satisfiability and non-circularity.** `ReplayInputs.log` is satisfiable by taking `P.trace` to be `execSim.tr_pure_final`. `selectM` (`Select.lean:37–43`) reads the private menu `m.rows z.1` only when constructing the ledger via `allRows`; the public routing solver `Pin3.runBatch` receives no private menu. `matchesM` (`Select.lean:17–18`) invokes `publicBytes` without metering it inside `OpCost`, matching the boundary reported in [REFEREE-XCOST3.md](REFEREE-XCOST3.md). `recorded` does not hide the security conclusion, yet it remains an unproved operational premise converting `OpCost.total` (field operations, comparisons, memory reads and trie steps) one-for-one into Poseidon2-24 call counts.

### 1.2 Authenticated history by induction over pool events

**Before (`joint/Limits.lean:42, 58–61`; `b3model/Pool.lean:18–27`).** `joint96` took an opaque `p : Pool g` carrying `deposits`, `positions`, `distinct`, `slots`, `prior`, `accepted` (one direction) and `markers` (unique nullifiers), plus a separate `allSlots : settles g batch p` supplying the converse direction `accept → Sum.inr i ∈ p.slots`. Historical anchors were not checked against any prefix tree.

**After (`histext/Checkpoint.lean`, `History.lean`, `Ledger.lean`, `Tree.lean`, `Joint.lean:18–33`).** `joint96` replaces `p` and `allSlots` with `j : Journal G R E` (`Ledger.lean:81–91`) plus three collision assumptions (`nodeCR`, `pairCR.collision`, `pairCR.preimage`) and three `recorded W ... Q extra` records (`branches`, `occupied`, `vacant`). `Reach` (`Checkpoint.lean:25–30`) generates `List Action` by `start`, `publish` (recording `(xs.length, root 23 (leaves F))` in an archive `store`), and `add` (checking lane length `< 2²⁰`, `depositOK` and `pairIdx = length` for deposits, and archive membership plus `nullifier ∉ used xs` for spends). `invariant` proves by induction that `F = forest xs`, every stored publication equals its prefix root after subsequent appends, `ordered xs` holds, and `(used xs).Nodup` holds.

**Did the premises really go away?** `Pool.positions`, `Pool.distinct`, and `Pool.markers` genuinely disappear, derived from `j.run : executed (j.actions z)` via `invariant` and `Ledger.distinct`. Authentication of spent inputs against published prefixes genuinely becomes a reduction to three named events (`Comparison.node`, `PairLeafCR`, `PairLeafZeroPreimage`) via `Tree.check` and `History.campaign`. Three items moved into structures instead of disappearing:

- `Pool.prior` moved into `PaymentAt.valid : Spend e.pub e.wit` (`History.lean:14`), so every spend action in `j.actions z` still carries a pre-supplied valid spend witness.
- `allSlots` and `Pool.accepted` moved into `Journal.slots` and `Journal.accepted` (`Ledger.lean:85–88`). Notice `Journal.accepted` omits explicit `(indices z).Nodup`, because duplicate indices emitting identical nullifiers are ruled out automatically by `Journal.unique`.
- `Journal.run` allows an unbounded `archive` (unlike the finite rollover root-history buffer on Solana) and places no cap on `(j.actions z).length` or `(previous z).length`, and no check links `assetId` across actions in `conserved L`.

**Check on collision prices and `PAIR_EMPTY_ROOTS_24`.** In `model/SpendRelation.lean:74–97`, `modelPoseidon24Ops.noteCommitment` invokes two `blockState` permutations, `nodeCompress` invokes one, and `pair_leaf_compress_24` invokes one. Checking one `Child` plus its pair leaf takes `2 + 1 = 3` permutations, and folding a `23`-level path takes `23`, so `nodeCR` price `2 × (2 + 1 + 23) = 52`, `PairLeafCR` price `6`, and `PairLeafZeroPreimage` price `3` match `modelPoseidon24Ops` accurately. Likewise `pin5/patch_harnesses_pin5.py:128` confirms `PAIR_EMPTY_ROOTS_24[0]` is the all-zero digest, matching `historical none = zeroDigest24` (`Tree.lean:18`). Notice, however, that `nodeCR` (`Joint.lean:101`) assumes a `CR` game directly on the composite predicate `Comparison.node` under the fixed-permutation curve `capped level`, rather than reducing `Comparison.node` to a single-call `NodeHashCR_24` game.

**Satisfiability and cost realism.** `Reach` is satisfiable (for example, `Reach.start` followed by deposits and valid spends), and `Journal` allows `j.actions z` to depend on the simulation tape `z`, fixing the `Pool` limitation where deposits could depend only on `(x, v)`. On the cost side, `HISTEXT.md` sets `extra = U = 68,172,904,398,848` for illustration. Using a persistent copy-on-write Merkle forest, `k = 2⁴⁰` appends plus `23`-step path reads require roughly `46 × 2⁴⁰ ≈ 5.06 × 10¹³` hashes, fitting inside `U` only when `previous z` is small and incremental trees are used; naive recomputation of `root 23` per payment costs `O(k × 2²³) ≈ 2⁶³` hashes, exceeding `U` by `2¹⁷`. Because `Journal` puts no bound on `(previous z).length`, `extra` is an unconstrained parameter.

### 1.3 Adaptive submissions depending on the final prover reply

**Before (`joint/Limits.lean`; `redirect3/Game.lean`).** `g.submit : g.start → View I → List Disclosure → Fin k → Offer` took no argument for the client's final output `V`, so a prover reply could affect submissions only through subsequent oracle queries or payment requests.

**After (`histext/Adaptive.lean`, `Entries.lean`, `Checks.lean`).** `Submit` adds `V` (`g.start → View I → List Disclosure → V → Fin k → Offer`). `extended g send` changes the index type to `I × Option V`; during execution `relabel` attaches `none`, and after execution `label o` attaches `some o.2.2` to every recorded index in `o.2.1`. When `v.2` is nonempty (`realOffers`, requiring `0 < n`), `extended.submit` extracts `y` from `v.2.head?.bind Prod.snd` and invokes `send s (erase v) ds y`.

**Did the premise really go away?** Yes. `Example.separates` (`Checks.lean:54–61`) proves on a one-request trace that forwarding `.failedSeed` versus `.proof 0 [1]` yields distinct offers from identical old arguments, confirming a genuine strict extension of the submission interface. On the privacy side, `Adaptive.privacy` (`Adaptive.lean:83–89`) discharges `Close` at zero extra cost via `Close.map` because `Retry.campaign` already compares the full `Keys h × Live.CampaignOut I V` law including `o.2.2 : V`. On the recovery side, `actual` (labelled `Retry.real`) and `left` (unlabelled `Retry.real`) share the exact same underlying real sample `o`.

**Check on new premises and scope.** `compareViews g send R (replayLoss N r)` replaces `Replay.projection`, requiring `mass (sim.map (projectView ∘ label)) P ≤ mass τ (fun sw => P (view G R (x, sw))) + replayLoss N r`. Because `g.strategy` is deterministic in the dialogue answers, `execSim` reproduces `o.2.2` on `simWorldLaw` when `P.observe` emits the matching labelled list; for an arbitrary randomised client state not captured on `simWorldLaw`, `compareViews` would not hold. `Example.compare` (`Checks.lean:63–68`) proves only `privacy`, leaving `compareViews` and `joint96` uninstantiated on a concrete example. As [HISTEXT.md](HISTEXT.md) states, `Dialogue` still contains only `.ask` and `.pay`, with no intervening settlement feedback between requests.

### 1.4 Routing reduced to a one-sided prefix-match comparison

**Before (`joint/Limits.lean:63`; `d1route/Owner.lean:82–90`).** `D1Route.Model μ out S O m t` required an exact probability equality `law` between the fixed-permutation campaign and the weighted ideal permutation experiment for every test `E : Ideal.Test Tail a k`.

**After (`histext/Routing.lean:18–39`).** `Route μ out S O m t gap` keeps `coins`, `reader`, `path`, `meter` and `guess`, and replaces `law` with one inequality for the single event `Ideal.matchKey`:

```lean
compare : mass μ (fun z => Ideal.matchKey (D1.part ∘ z.1)
    (fun i => (out z i).map (D1.part ∘ keyPart))) ≤
  (∑ s, coins.weight s * projected (path s) (guess s) Ideal.matchKey) + gap
```

**Did the premise really go away?** Yes, `D1Route.Model.law` genuinely weakens to `compare`: `exactRoute` (`Routing.lean:28–29`) embeds every `D1Route.Model` into `Route` with `gap = 0`. `noUniversalLaw` (`Routing.lean:46–58`) proves that the candidate type alone cannot imply `D1Route.Model` (`privateInput` returns the secret key `z.1 0` directly, achieving probability `1 > keyCost 6 1 1 100 6`).

**Does `compare` hide the conclusion?** No, provided `gap` is bounded meaningfully. The right-hand side is bounded by `keyCost (h+5m) h k t 6` through the proved ideal-permutation theorem `listBound` (`d1route/Owner.lean:60–65`). Setting `gap = 1` makes `Route` trivially satisfiable and vacuously drives `limit` to `≥ 1`. Setting `gap = 0` (as in `HISTEXT.md`'s illustration) asserts that the fixed Plonky3 Poseidon2-24 permutation yields no higher prefix-match probability than the ideal permutation under the chosen `guess`. Because `Route` imposes no link tying `guess` to `out`, plausibility of small `gap` rests on supplying a real `guess` that simulates the public solver within `meter`.

## 2. Recomputing the Poseidon2 curves (item (a))

[HISTEXT.md](HISTEXT.md) uses `V2Model.B3.Together.birthday level v = min 1 ((v / 2^level)^2)` (inherited from `joint/Bound.lean:32`). As `REFEREE-JOINT` established, the quadratic curve `(v/2¹²⁸)²` is stronger than a 128-bit classical attack-work assumption by a factor of `2¹²⁸/v` (roughly `2¹⁹·⁴⁷` at `v = t = Q + U + W`), and matches a 256-bit birthday curve instead. Under the standard concrete 128-bit attack-work assumption `Adv(v) ≤ v / 2¹²⁸`, the linear curve `R_M(v) = min(1, v / 2^M)` is the appropriate reading.

I recomputed every quantity using exact Python `Fraction` arithmetic (and confirmed `python3 -B docs/v2-128/histext/figures.py --check`, exit `0`, **calculated**). Here `n = h = m = 2²⁰`, `Q = 2⁹⁶`, `k = 2⁴⁰`, `s = Q + 1,124n`, `U = 68,172,904,398,848`, `W = 468,396,896,900,244,925,496,667,316,158,464`, `t₀ = Q + U`, `t = b = Q + U + W = 468,476,125,062,759,189,902,433,764,507,648` (`v = U`, `ε = 0`), `D(n, Q) = 6.2090038396 × 10⁻⁴⁰`, `A = 4.7948561491 × 10⁻¹²`, `K(t₀) = 1.0164395395 × 10⁻²⁰`, and `K(t) = 6.0102069988 × 10⁻¹⁷` (`5,913.00×` increase from `W`).

| Curve (`v = U`, `ε = 0`) | Five-search `P(t)` | History `H(b)` | Before `L_bef` (`−log₂` / wn) | After `L_aft` (`−log₂` / wn) | `log₂ Q_sat` (after) |
|---|---:|---:|---:|---:|---:|
| Quadratic `C₁₅₅` ([HISTEXT.md](HISTEXT.md)) | `5.2607331666 × 10⁻²⁸` | `3.1564399000 × 10⁻²⁸` | `4.7948561592 × 10⁻¹²` (`37.601650` / `133.601650`) | `4.7949162511 × 10⁻¹²` (`37.601632` / `133.601632`) | `127.190366` |
| Linear `R₁₅₅` (all 8 searches) | `5.1287099580 × 10⁻¹⁴` | `3.0772259748 × 10⁻¹⁴` | `4.7948648328 × 10⁻¹²` (`37.601647` / `133.601647`) | `4.8769756105 × 10⁻¹²` (`37.577150` / `133.577150`) | `127.190072` |
| Quadratic `C₁₂₈` ([HISTEXT.md](HISTEXT.md)) | `9.4768943716 × 10⁻¹²` | `5.6861366230 × 10⁻¹²` | `4.7948564303 × 10⁻¹²` (`37.601650` / `133.601650`) | `1.9957947246 × 10⁻¹¹` (`35.544246` / `131.544246`) | `113.470324` |
| Linear `R₁₂₈` (2 open + 3 hist) | — | `4.1301827888 × 10⁻⁶` | — | `6.8836427762 × 10⁻⁶` (`17.148396` / `113.148396`) | — |
| Linear `R₁₂₈` (all 8 searches) | `6.8836379813 × 10⁻⁶` | `4.1301827888 × 10⁻⁶` | `1.1689480744 × 10⁻⁹` (`29.672142` / `125.672142`) | `1.1013825565 × 10⁻⁵` (`16.470325` / `112.470325`) | `111.470325` |

On the linear `R₁₂₈` curve, charging `W` drops the work-normalised figure by `13.201817` bits relative to `REFEREE-JOINT`'s linear before value (`125.672142` → `112.470325` bits) and by `19.073921` bits relative to [HISTEXT.md](HISTEXT.md)'s quadratic after value (`131.544246` → `112.470325` bits). Setting `v = 0` instead of `v = U` changes `H_lin128` by only `6.01 × 10⁻²⁵`, because `W` dominates `U`. In [HistExtRefProbe.lean](histextref/HistExtRefProbe.lean), `probe_linear128_hist_below_113_work_bits` proves `11/10⁶ < linLimit 128 U 0`, and `probe_linear128_hist_refutes_illustration128` proves `550000 × (2.743 × 2⁻³⁷) < linLimit 128 U 0` (`L_lin128_aft × 2³⁷ = 1,513,728.66` versus `2.743`, **proved** and **calculated**).

At `M = 155`, the gap between `C₁₅₅` and the ideal-permutation curves identified in `REFEREE-JOINT` persists unchanged at `t = Q + U + W`: `crBound(t + 4) / C₁₅₅(t + 4) = 1.000000004657` and `saltCRBound(t + 6) / C₁₅₅(t + 6) = 4.500000020955` (`1.0521466333 × 10⁻²⁸` vs `4.7346598720 × 10⁻²⁸`). `probe_birthday155_below_saltCRBound_shifted` proves `birthday 155 (Q + U + W + 6) < saltCRBound (Q + U + W + 6)` (**proved**).

## 3. Audit of the `4.68 × 10³²`-operation extraction charge (item (b))

Comparing `HISTEXT`'s `W` against [XCOST.md](XCOST.md), [REFEREE-XCOST.md](REFEREE-XCOST.md), and [REFEREE-XCOST3.md](REFEREE-XCOST3.md) at `s = Q + 1,124n` and `k = 2⁴⁰`:

| Component | Exact count (model ops) | Share of `W` | `log₂` |
|---|---:|---:|---:|
| Byte-trace dual-trie index (`5,912 × s`) | `468,396,896,784,330,763,859,999,714,181,120` | `99.9999999753%` | `108.529431` |
| Per-offer solves (`99,014,419,355 × k`) | `108,867,505,398,311,530,004,480` | `0.0000000232%` | `76.526920` |
| Replay selection (`k × (6,112n + 2)`) | `7,046,656,238,356,071,972,864` | `0.0000000015%` | `72.577456` |
| Total `W` (`batch + selection`) | `468,396,896,900,244,925,496,667,316,158,464` | `100.0000000000%` | `108.529431` |
| Prior `XCOST` (`513 × s + 94,471,424,239 × k`) | `40,644,047,473,690,034,629,432,620,089,344` | `0.08677× W` | `105.002815` |
| `XCOST3` with `3,840 × s` verifier charge | `772,633,040,947,973,325,622,045,835,264,000` | `1.64953× W` | `109.251482` |

Three points stand out against [REFEREE-XCOST.md](REFEREE-XCOST.md) and [REFEREE-XCOST3.md](REFEREE-XCOST3.md):

- **Resolved defects.** `Pin3.runBatch` shares one `indexByteTraceM` across all `k` offers (fixing `REFEREE-XCOST` Finding 2; `probe_unshared_batch_exceeds_2_128` proves `2¹²⁸ < K × work (Q + 1,124n) K ≈ 2¹⁴⁸·⁵³`, which would breach the `2¹²⁸` clamp). `Batch.lean` uses `v2ScaledLayout` and `v2Geometry_realizes` (fixing `REFEREE-XCOST` Finding 1), and `Joint.lean` wires the charge directly into the probabilistic reduction rather than standalone rational lemmas. Note that `d1sound/port.py:146–149` removes `checkWitnessFullM` from `readD1M` (validating via `extract_d1`) while retaining the `16,245,229`-op `checkWitnessFullCost` slack in `99,014,419,355`, which is conservative.
- **Indexing dominance and unit mismatch.** `probe_indexing_dominates_reserve` confirms `5,912 × s < W`. Moving from `XCOST`'s grouped-log trie (`513` ops/entry) to `Cost3`'s byte-trace dual tries (`5,912 = 124 field + 267 cmp + 2,667 memRead + 2,854 trieStep`) raises the shift by `11.524×` (`3.526616` bits). Charging `1` Poseidon2-24 permutation per `OpCost.total` unit is conservative for M31 arithmetic and memory reads, whereas the `recorded` assumption remains unproved and omits memory writes, allocations, and executable witness reconstruction.
- **Retained unmetered operations.** `publicBytes` serialisation occurs outside `CostM` in `replayByteTranscriptM` (inherited from `REFEREE-XCOST3` Finding 4) and now also inside `Select.matchesM` (`Select.lean:17–18`), which calls `decide (publicBytes a.pay a.env = publicBytes p.data p.envelope)` against the fixed `compareCost = ⟨0, 0, 0, 2,037, 4,075, 0⟩` (`6,112` ops/request). `sampleF5M` keeps its flat `13`-tick wrapper.

## 4. Effect of the PIN-4 byte reader versus the PIN-5 prefix (item (c))

[HISTEXT.md](HISTEXT.md) line 79 notes that `histext` imports the PIN-4 byte reader alongside the B3 (PIN-5) occupancy model, and `Checks.wire` proves `V2.Cost3.magicPrefix` equals `"ASPIS5F4"` rather than `"ASPIS5F5"`. The discrepancy extends beyond byte `7`:

| Layer | Imported `V2.Cost3` / `d1sound` (`V2-PIN-4`) | `Hist` model (`V2-PIN-5` / Option B3) | Effect |
|---|---|---|---|
| Proof magic | `ASPIS5F4` (`d1sound/wire.py:11`, `Checks.wire`) | `ASPIS5F5` (`V2-PIN-5.md:18`) | `parseProof` and `replayByteTranscriptM` reject every real PIN-5 proof at byte `7` (`probe_pin5_magic_rejected_by_cost3`). |
| Transcript domain tag | `...-fg4` (`d1sound/wire.py:11`) | `...-fg5` (`b3couple/stage.py:35,42`) | Initial transcript hash digest diverges for every real PIN-5 proof. |
| Adapter bindings | `a76c5825...` / `24b80457...` | `db47c8a2...` / `847c81e2...` | Cross-version proofs fail closed on chain. |
| AIR / copy schedule | `141` links, `215` active rows, rows `1018–1019` (`cm[9] ≠ 0` sentinel) | `138` links, `213` active rows, lane `22` occupancy bit (`Online.lean:40–47`) | `Online.online` demands `Pin3.OrderedTables` registration for B3 `equations` under a PIN-4 reader. |
| Pair-leaf compression | `merkle_node_compress_24` (`0x4153_1005`) | `pair_leaf_compress_24` (`0x4153_1006`, `secondOccupied`) | `Tree.lean`/`History.lean` authenticate a different Merkle leaf function from PIN-4. |

As an abstract Lean theorem, `V2Model.B3.Hist.joint96` remains type-consistent because `ReplayInputs.transfer` assumes `online` (including `parseProof ≠ none` and the unconstructed `OrderedTables` registration) for fresh acceptances. Operationally, however, the theorem fits neither pin end to end: real `V2-PIN-5` proofs fail `V2.Cost3.checkMagicM` immediately (`probe_pin5_magic_rejected_by_cost3`), while real `V2-PIN-4` proofs satisfy the `ASPIS5F4` reader yet obey the `141`-link sentinel AIR and `merkle_node_compress_24` pair leaves instead of the B3 occupancy model. Porting `V2.Cost3` / `d1sound` / `d1replay` to `V2-PIN-5` (`ASPIS5F5`, `...-fg5`, `138` links, `213` active rows, `pair_leaf_compress_24`) is required to align the reader and the model.

## 5. Clean capped recompile and `#print axioms` audit

I checked all fourteen SHA-256 digests in [histext/sources.sha256](histext/sources.sha256) against the local worktree (14/14 match, **measured**) and scanned `docs/v2-128/histext/*.lean` for `sorry`, `admit`, `axiom `, `opaque`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern` and `partial ` (zero code occurrences; one comment word `external` at `Batch.lean:130`). I ran `python3 -B docs/v2-128/histext/figures.py --check` (exit `0`, exact match against [histext/figures.tsv](histext/figures.tsv), **calculated**).

In a new sibling directory on `BUILD_HOST` under `BUILD_USER` containing zero pre-existing `histext/*.olean` files (reusing the pinned `joint`, `b3model`, `b3couple`, `b3rank`, `d1replay`, and `upstream-lib` caches via `LEAN_PATH`), I compiled all fourteen `histext` modules and [HistExtRefProbe.lean](histextref/HistExtRefProbe.lean) sequentially with Lean `4.36.0-rc2` inside separate `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroups (**measured**):

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Warnings | SHA-256 prefix | `#print axioms` |
|---|---:|---:|---:|---:|---:|---|---|
| `histext.Batch` | `0` | `2.22` | `4,936,636` | `0` | `0` | `0f1a047d` | `5/5` standard |
| `histext.Tree` | `0` | `1.97` | `4,933,052` | `0` | `0` | `8ec32a0a` | `3/3` standard |
| `histext.History` | `0` | `1.84` | `4,934,428` | `0` | `0` | `3a0bff5c` | `3/3` standard |
| `histext.Checkpoint` | `0` | `2.06` | `4,933,148` | `0` | `0` | `31d4a6a7` | `3/3` standard |
| `histext.Ledger` | `0` | `1.92` | `4,933,580` | `0` | `0` | `6c964831` | `7/7` standard |
| `histext.Adaptive` | `0` | `2.42` | `4,949,512` | `0` | `0` | `2b949e5a` | `7/7` standard |
| `histext.Routing` | `0` | `2.02` | `4,937,128` | `0` | `0` | `bd29e216` | `3/3` standard |
| `histext.Select` | `0` | `2.07` | `4,930,252` | `0` | `0` | `99ab8903` | `4/4` standard |
| `histext.Entries` | `0` | `2.05` | `4,930,968` | `0` | `0` | `ff4d2019` | `4/4` standard |
| `histext.Online` | `0` | `2.18` | `4,932,536` | `0` | `0` | `9eb5e83b` | `1/1` standard |
| `histext.Oracle` | `0` | `2.35` | `4,942,608` | `0` | `0` | `c018d906` | `6/6` standard |
| `histext.Reduction` | `0` | `2.67` | `4,959,876` | `0` | `0` | `e89c6360` | `4/4` standard |
| `histext.Joint` | `0` | `4.40` | `4,961,860` | `0` | `0` | `af293d82` | `3/3` standard |
| `histext.Checks` | `0` | `2.13` | `4,943,520` | `0` | `0` | `31eefb3b` | `7/7` standard |
| **Subtotal (14 `histext` modules)** | **`0`** | **`32.30`** | **`4,961,860`** | **`0`** | **`0`** | **14/14 match** | **`60/60` (`axioms.tsv` `a928fa7d...`)** |
| `histextref.HistExtRefProbe` | `0` | `2.75` | `4,955,972` | `0` | `0` | `5d306cb0` | `6/6` standard |

All `60` audited declarations in `histext` and all `6` declarations in `HistExtRefProbe` depend only on subsets of `[propext, Classical.choice, Quot.sound]` (with `probe_unshared_batch_exceeds_2_128` and `probe_indexing_dominates_reserve` using `[propext]`).

## 6. Remaining obligations

1. Re-state [HISTEXT.md](HISTEXT.md)'s `M = 128` bounds under the linear attack-work curve `R₁₂₈(v) = min(1, v/2¹²⁸)` (`112.470325` work-normalised bits across all eight searches at `t = Q + U + W`, `log₂ Q_sat = 111.470325`) or justify a stronger assumption for fixed Plonky3 Poseidon2-24 (`R_F = 8, R_P = 22`), and note the `4.50×` gap between `C₁₅₅` and `saltCRBound`.
2. Port `V2.Cost3` / `d1sound` / `d1replay` to `V2-PIN-5` (`ASPIS5F5`, `...-fg5`, `138` links, `213` active rows, `pair_leaf_compress_24`) and construct the concrete `OrderedTables` registration required by `Online.online`, eliminating the PIN-4/PIN-5 mismatch.
3. Reduce `Comparison.node` in `nodeCR` to single-call `NodeHashCR_24` (or justify the composite fixed-permutation curve), bound `(j.actions z).length` and `(previous z).length` so `extra` is operationally realistic, and model finite root-history rollover eviction and asset separation in `conserved L`.
4. Combine `U` and `extra` into one joint auxiliary budget across all eight reductions, meter `publicBytes` serialisation in `replayByteTranscriptM` and `Select.matchesM`, and prove the `recorded` cost-conversion premise (including memory writes and executable witness reconstruction).
5. Instantiate `compareViews` and `joint96` on a non-degenerate example, resolve the SHA-256 `2¹²⁸` generic birthday limit, justify the fixed-permutation routing comparison (`gap`), and prove correspondence to the pinned Aeneas translations, SBF compilation, and Solana runtime settlement within `1,300,000` CU in one transaction after proof staging.

## Where this comes from

This report audits branch `v2-128-histext` at commit `d0723d39daf8736f51115d1b79ddecb501604d83` from referee branch `v2-128-histextref`. Audited sources live in [docs/v2-128/histext/](histext/) and [docs/v2-128/HISTEXT.md](HISTEXT.md); exact figures match [docs/v2-128/histext/figures.tsv](histext/figures.tsv); the adversarial probe lives at [docs/v2-128/histextref/HistExtRefProbe.lean](histextref/HistExtRefProbe.lean). No Rust source, overlay, pin manifest or file outside `docs/v2-128` changed, and no CU measurement was performed.
