# Independent Referee Audit of Lean Pass 6 (`docs/v2-128/lean/P6`)

## Executive summary

I audited all 46 Lean 4 modules added in Pass 6 (`docs/v2-128/lean/P6/*.lean`, summarised in `docs/v2-128/LEAN-P6.md`) against the Pass 5 residual gaps for F9, F5, F8, and F6 recorded in `docs/v2-128/REFEREE-LEAN-P5.md`, against `docs/v2-128/PROOF128.md` and `docs/v2-128/ZK128.md`, and against the V2 Rust AIR overlays in `docs/v2-128/f5w24_statement.py`, `docs/v2-128/f5h_security.py`, and `docs/v2-128/bincu_gaff.py`. I did not rely on the classifications in `LEAN-P6.md`. All 91 prerequisite modules, all 46 Pass 6 modules, and 16 independent referee probes in `docs/v2-128/lean/Referee/P6Probe.lean` compiled one file at a time under Lean 4.32.0 (`lake env lean -M6144 -j1`), with exit status `0`, `0` swaps, zero `sorry`, and zero non-standard axioms (all `#print axioms` checks lie inside `[propext, Classical.choice, Quot.sound]`).

Pass 6 closes several concrete technical defects identified in Pass 5, while leaving all four residual gaps open end-to-end for Aspis V2.

- **F9 (publication events, circle/scan bounds, and concrete matrices).** Pass 6 genuinely fixes both Pass 5 event defects: `Chain.fails` (`P6/Failure.lean:23-24`) counts identically zero specialised polynomials as failures and requires a nonzero coefficient chain (`Chain`) for the root bound, and `noPublication` (`P6/Failure.lean:56`) tests `t.join.isNone` so that early `scan = none` aborts are counted inside the `1992 / 10^13` eight-attempt bound. `P6/Circle.lean` and `P6/Scan.lean` prove the `3(pa)^16 + 3c` and `2^-679` abort bounds directly on product draws (`Trial.publication`, `P6/Trial.lean:62-77`), and `P6/Guard.lean` through `P6/MaskMinor.lean` connect `P5/Matrices.lean` to `Honest.Tape`. The `0.9387089` and `1.992e-10` bounds still assume all four polynomial screens, their degree budgets, four `Chain` certificates, `Helpers` on `Words X`, and the implication to `Minors`. For the concrete V2 matrices, Pass 6 proves only lower bounds of rank `3` (trace), `64` (helper), and `64` (mask), leaving the required rank-119, rank-209, rank-319, spare-≥509, and joint-≤510 bounds, all four degree/chain screens, and challenge-to-`Points` wiring unproved.
- **F5 (payment AIR, 133 copy links, LogUp, payload parser, and squeeze reader).** On the 1,024 Boolean rows, `P6/Poseidon.lean`, `P6/Lanes.lean`, and `P6/Payment.lean` match V2's real width-24 Poseidon2 and 133-link dual-copy AIR from `f5w24_statement.py` and `f5h_security.py`, discharging `RowLayout`, both `LogUp` identities (`P6/Copy.lean:22-60`), `CopyTests` (`P6/CopyReader.lean:34-43`), canonical 2,560-byte final-coefficient parsing (`P6/Payload.lean:43-69`), and byte-path lifting (`P6/Lift.lean:33-50`). `P6/Squeeze.lean` defines a partial reader `squeeze` that returns `none` on any unmatched squeeze and equals the reserved bundle word under every `Lift` (`noFallback`, `P6/Squeeze.lean:52-55`). However, `Payment.air` leaves the five opening and extension-point fields (`terminal`, `weight`, `inactive`, `finalEval`, `queryWeight`) completely abstract, `Payment.Statement` omits `stmt.payment.validate()` and `validate_transition_24`, eight of the nine fields of `Tables` remain unconstructed, `Payment.relation` does not prove spend semantics, `Reserve.response` in Pass 5 still falls back on unmatched queries, and `transfer` in `Reader.payment` remains unproved.
- **F8 (private sampling, prior public digest, and 150,994,920 tree sites).** `PrivateDraws.independentBlocks` (`P6/Schedule.lean:63-69`) bounds independent per-attempt private digest sampling (including the three fixture checks, 21,345 legacy draws, 8,250 trace draws, and 3,072 extension-field draws) through stopping at eight attempts by `tail radix + 8 * 3072 * rejected radix f^2` (estimated in exact Python arithmetic as `2.66237e-67`). `Prior.publicDigest` (`P6/Prior.lean:39-46`) accounts for one unpinned public query before the private circuit at cost `(n^2 + m(a + 1 + q)) / U`. `P6/Forest.lean` and `P6/TreeSites.lean` prove exact site and label counts (`150,994,920` and `150,994,944`), key recovery, injectivity, and hidden-label protection for all 24 trees across eight attempts, matching `ZK128.md`'s 3/4-zero-padded folded tree. However, `Forest` omits the remaining `525,144` non-tree call sites in V2's `151,520,064`-site hash schedule, assumes 24 independent unlinked tree seeds, constructs no `Circuit` or `Wiring`, and `independentBlocks` assumes a guard independent of the private draws and a noncomputable linear retraction onto `Balanced P` without wiring into `Privacy.privacy` or `Joint.joint`.
- **F6 (dimension-derived metering, `Agreement`, and grouped-RO equivalence).** `P6/Pivot.lean` and `P6/Sweep.lean` genuinely remove Pass 5's arbitrary `(width, height)` parameters, materialise the normalised pivot row into arrays before updating the remaining 255 rows, and derive `186,005` operations per pivot (`47,617,280` across 256 pivots) and `32,896` pivot zero comparisons directly from `Mid` and `Mid ⊕ Channel`. `P6/Data.lean` discharges all six `Agreement` equations without an agreement premise, and `P6/Win.lean` proves that the metered extractor and `IOP.extract` return the same valid witness on clean accepting grouped-RO logs (`same`, `transform`). However, `Counts` does not count arithmetic inside the six callbacks (`d.good` over `2^21` fibres, `d.left` and `d.right` over `93,184` entries, `d.down` and `d.move` over `27,648` decodes, and `d.check` over `31,877` equations), mixes `G` field operations with callback counts and linear-scan Merkle digest comparisons, relies on `noncomputable` data inside `Metered.data` and `Metered.recover`, and applies `transform` only to the grouped oracle `RO.run` rather than `Packing.byteRun`.

**Target not yet established.** Classical attack-work security above 128 bits without grinding for Aspis V2 is not yet established; the open obligations are listed in Section 7.2.

---

## 1. Headline theorem statements, hidden hypotheses, and joint satisfiability

I inspected the complete signatures of the Pass 6 headline theorems and every field nested inside their structure parameters.

### 1.1 Publication and concrete matrices (F9)

1. **`V2.ZK.Honest.Trial.publication`** (`P6/Trial.lean:62-77`). Given a finite nonempty residual factor `X`, `e : Fin orderF ≃ F`, `maps : Words X → Trial.Attempt` where `Words X := (Triple × ScanWords) × X`, `μ := uniformOfFintype (Words X)`, and `run x := { maps x with circle := circles e x.1.1, scan := chooseSet x.1.2 }`, the theorem assumes:
   - four `Screen` structures (`lines` of degree `128,520` over `M` with `n = 21` and atom `1 / (2^21 - 20)`; `trace` of degree `15,870` over `M` with `n = 65` and atom `density / base`; `helper` of degree `47,770` over `F` with `n = 18` and atom `accepted`; `mask` of degree `70,386` over `F` with `n = 18` and atom `accepted`), each carrying `degree`, `total`, `other`, `point`, `test`, `small`, and the conditional prediction bound `fresh` (`P5/Screen.lean:29-36`);
   - four `Chain` structures (`hl`, `ht`, `hh`, `hm`, defined at `P6/Failure.lean:13-18`), each carrying `state : Fin (n+1) → A → K`, `initial : ∀ x, state 0 x ≠ 0`, `index : Fin n → ℕ`, `coeff : ∀ j x, (s.test j (s.other j x)).coeff (index j) = state j.castSucc x`, and `step : ∀ j x, (s.test j (s.other j x)).eval (s.point j x) = state j.succ x`;
   - `vectors : Helpers μ F atom` (`P5/Screen.lean:71-78`), asserting `chance (x = 0) ≤ atom` and `chance (w = g x y z) ≤ atom`;
   - `minors`: for every `i : Words X`, if `(run i).circle ≠ none`, `(run i).scan ≠ none`, none of the four `Chain.fails` predicates holds, and `¬Helpers.singular μ vectors i`, then `Minors (run i) G` (`P4/Minors.lean:13-41`, containing 25 fields specifying `traceRank = 119`, `helperRank = 209`, `spareRank = 319`, `fullBound ≤ 320`, `project` onto `V F 91`, injective `embed`, `lift`, `vanishes`, `selected`, and `upper ≤ 510`).

   From these hypotheses it proves `9387089 / 10000000 < chance μ (fun i => guard run i = .inr (some i))` and `yes (retry μ (guard run) noPublication 8 []) < 1992 / 10^13`.

2. **`V2.ZK.Concrete.publish`** (`P6/Guard.lean:73-78`). Given `p : Points` (`P5/Matrices.lean:11-18`), `c : Option (Fin 3 ↪ Outside Record.excluded)`, `s : Option Sample`, `hc : c ≠ none`, `hs : s ≠ none`, `rank : (traceMatrix p).rank = 119`, `lo : 509 ≤ finrank F (range (blocks p).spare)`, and `hi : (jointMatrix p).rank ≤ 510`, it proves `(attempt p c s).ready`.

### 1.2 Payment AIR, copy tests, byte paths, and squeeze reader (F5)

3. **`V2.Sound.IOP.Payment.layout`** (`P6/Payment.lean:97-104`) and **`V2.Sound.IOP.Payment.copyTests`** (`P6/Copy.lean:62-68`). Given `s : Payment.Statement`, `D : Geometry M F G`, `opening : Air F G`, `w : Coins D Record.excluded`, `C : Codes D`, `T : Messages M F G`, and `p : Strategy (Game D Record.excluded)`:
   - `Payment.layout` proves `RowLayout D (Payment.air s opening) Payment.perm (Payment.relation s D)` unconditionally.
   - `Payment.logUp` (`P6/Copy.lean:22-60`) proves both `LogUp` identities for `H1` (lane `31`, sums `0, 1`) and `H2` (lane `32`, sums `2, 3`) unconditionally.
   - `Payment.copyTests` proves `CopyTests D (Payment.air s opening) Record.excluded T w p (Payment.links s)` from `C : Codes D` and `msg D m w p .copy = Payment.copies s D C T.base`.
   - `CopyReader.atCopy` (`P6/CopyReader.lean:34-43`) discharges that `msg` equality for `combine D (readPrefix D layout pick Payload.decode (copyAux D C s layout rest)) b` given `(b .copy 0).pre = u.roots.first.pre` and `(b .copy 0).root = u.roots.first.digest`.

4. **`V2.Sound.RO.Exchange.bytePaths`** (`P6/Lift.lean:33-50`) and **`V2.Sound.RO.Exchange.noFallback`** (`P6/Squeeze.lean:52-55`). Given `v : Lift e u Q t l`:
   - `bytePaths` constructs `roots` satisfying `Paths D Record.excluded w layout roots leaves l` from three `acceptedRecord` premises (each requiring `36 ≤ r.data.length`, `parse r.data = .ask i 0 ...`, and `∃ y, (r.data, y) ∈ t`) and 21 triples of `Checked` byte-oracle Merkle paths.
   - `noFallback` proves that whenever `squeeze e t x r = some y`, `y = bundle e ((v.calls r.1).2, v.noise r.1) r.2`.

### 1.3 Private sampling, prior digest, and tree sites (F8)

5. **`V2.ZK.Hybrid.Lazy.PrivateDraws.independentBlocks`** (`P6/Schedule.lean:63-69`). Given `e : Fin f ≃ F`, `pub`, `priv`, `encode`, `error`, `failure`, a finite challenge law `p : PMF A`, and a guard `g : A → R ⊕ Option T`, it proves `Close (hashed e pub priv encode error failure p g 8 []) (retry p g (actual pub priv encode error) 8 []) (tail radix + 8 * 3072 * rejected radix f^2)`.
6. **`V2.ZK.Hybrid.Lazy.publicDigest`** (`P6/Prior.lean:39-46`). Given `h : History K U a`, `k : K`, `build : Fin U → Circuit K S V B Z U n m q`, and `d : ∀ b, Wiring (build (h.base k)) b`, it proves `Close (experiment (execute (prefetch h k).2 (build (prefetch h k).1))) (((uniformOfFintype B).map (build (h.base k)).observe).bind (applyPublic (prefetch h k).2 (build (h.base k)).publicView)) (cost n m (a + 1) q / U)`.
7. **`V2.ZK.Hybrid.Lazy.Forest.protects`**, **`separate`**, **`sizes`**, and **`hidden`** (`P6/Forest.lean:61-79`, `P6/TreeSites.lean:8-60`). Over `Site := (Fin 8 × Fin 3) × (Fin N ⊕ Fin N ⊕ Fin (N - 1))` and `Label := (Fin 8 × Fin 3) × (Unit ⊕ Fin N ⊕ Fin (2 * N - 1))`, these prove `field (key x p i) = x (pin i)`, injectivity of `key x p` for injective `x`, `Fintype.card Site = 150994920` and `Fintype.card Label = 150994944`, and `¬publish opened through i → ¬visible opened through (pin i)`.

### 1.4 Metered extraction and grouped-RO transform (F6)

8. **`V2.Dense.Metered.agreement`** (`P6/Data.lean:40-45`), **`V2.Dense.Metered.runSpec`** (`P6/Run.lean:65-82`), **`V2.Sound.RO.Metered.same`** (`P6/Win.lean:35-59`), and **`V2.Sound.RO.Metered.transform`** (`P6/Win.lean:69-79`). `agreement` discharges all six `Agreement` equations for `Metered.data D T w perm R`. `runSpec` proves `(Metered.run d s).1 = (Dense.run d s).1` and `(Metered.run d s).2.bounded`. `same` and `transform` take `C : Codes D`, `restore : Restoration D layout submit sample book C`, `bch : BCH25_Theorem_4_6 G`, `Density`, and `b i * cost i ≤ ε`, proving that on clean accepting grouped-RO logs the metered extractor and `IOP.extract` return the same valid witness and that `prob (RO.win ∨ Metered.win) ≤ Q * ε + J Q`.

### 1.5 Circularity check and joint satisfiability probes

None of the Pass 6 headline hypotheses is unsatisfiable or equivalent to the conclusion on abstract models. Every retained bridge hypothesis (`Trial.publication`'s `Screen`/`Chain`/`Helpers`/`minors`, `Concrete.publish`'s rank-119/509/510 premises, `CopyReader.atCopy`'s root-prefix equalities, `Prior.publicDigest`'s `Wiring`, and `Metered.transform`'s `Codes`/`Restoration`/`BCH25`) states a genuine mathematical obligation that remains unproved for Aspis V2.

To verify non-degeneracy and joint satisfiability over the concrete field tower `(M, F, G)` (`p = 2^31 - 1`, `F = F_p^5`, `G = F_p^10`) and concrete `probeGeometry` / `probeCodes` (`Referee/SoundGeometry.lean`), I wrote 16 probes in `docs/v2-128/lean/Referee/P6Probe.lean`:

- `f9_trial_publication_joint_probe` (`Referee/P6Probe.lean:630-650`) jointly instantiates `Trial.publication` over `Words ((M × M) × (F × F))` with non-constant degree-1 `Screen`s (`X - 1`), non-trivial `Chain`s, non-trivial `Helpers`, and `Minors`.
- `f9_concrete_matrices_probe` (`Referee/P6Probe.lean:672-691`) jointly instantiates `trace_minor`, `helper_minor`, `mask_minor`, `mask_strict`, `constant_unit`, `joint_strict`, and `balanced` on concrete nonzero `Points`.
- `f5_payment_transfer_withdrawal_probe` (`Referee/P6Probe.lean:746-771`) jointly instantiates `Payment.layout`, `Payment.logUp`, `Payment.copyTests`, and `CopyReader.atCopy` on concrete transfer and withdrawal statements over `probeGeometry` and `probeCodes`.
- `f5_payload_exact_probe` (`Referee/P6Probe.lean:811-849`) and `f5_lift_and_squeeze_probe` (`Referee/P6Probe.lean:896-901`) instantiate `Payload.exactPayload`, `Payload.coeffs`, and `Squeeze.noFallback`.
- `f8_independent_blocks_probe` (`Referee/P6Probe.lean:921-932`), `f8_prior_public_digest_probe` (`Referee/P6Probe.lean:936-947`), and `f8_forest_tree_sites_probe` (`Referee/P6Probe.lean:952-977`) jointly instantiate `independentBlocks`, `publicDigest` (over `P5/Tree.lean`'s 9-slot hidden-DAG `Circuit`/`Wiring`), and `Forest`'s protection, injectivity, hiding, and cardinality theorems.
- `f6_metered_computable_eval` (`Referee/P6Probe.lean:96-101`) and `f6_metered_win_transform_probe` (`Referee/P6Probe.lean:995-1022`) verify computable evaluation without `Classical.choice` (`[propext]` only) and jointly instantiate `agreement`, `runSpec`, `counts`, and `transform`.

Six additional diagnostic probes (`f9_chain_catches_zero_poly`, `f9_noPublication_counts_scan_abort`, `f5_payment_air_opening_unconstrained_diagnostic`, `f5_payment_statement_unvalidated_diagnostic`, `f5_squeeze_no_fallback_vs_reserve_diagnostic`, and `f6_uncounted_callback_diagnostic`) directly witness the repaired and remaining behaviours analysed below. All 16 probes compiled with exit `0` and standard axioms only.

---

## 2. Audit of F9: publication defects, abort bounds, and concrete matrices

### 2.1 Resolution of the two Pass 5 event defects

Pass 6 genuinely fixes both event defects identified in `REFEREE-LEAN-P5.md` Section 4.2:

1. **Zero specialised polynomials (`P6/Failure.lean:13-52`).** `Chain.fails` defines failure as `∃ j, (s.test j (s.other j x)).eval (s.point j x) = 0`, removing Pass 5's `s.test j (s.other j x) ≠ 0` guard. `Chain.zero` (`P6/Failure.lean:26-27`) proves that any identically zero specialised polynomial fails immediately, and `f9_chain_catches_zero_poly` (`Referee/P6Probe.lean:385-401`) verifies that the `d * a` root bound fails without `Chain`. Supplying `Chain s` forces a nonzero initial scalar `state 0 x ≠ 0` and links each step's coefficient at fixed degree `index j` to the previous evaluation, so `Chain.survives` and `Chain.firstRoot` (`P6/Failure.lean:29-46`) prove `Chain.fails s x ↔ Screen.fails p s x` by induction up to the first zero. Note that `index : Fin n → ℕ` is fixed across `x` (a fixed monomial path), which is standard for leading-coefficient specialisation and slightly stricter than allowing `index` to vary with `s.other j x`.
2. **Early `scan = none` aborts (`P6/Failure.lean:56-130`).** `noPublication` defines the terminal indicator as `PMF.pure t.join.isNone`. When `Honest.guard` returns `.inr none` (which `early` proves implies `scan = none`), `retry` passes `some none`, whose `join` is `none`; when eight retries exhaust, `retry` passes `none`, whose `join` is also `none`. `recurrence` and `allErrors` (`P6/Failure.lean:59-93`) prove `yes (retry p g noPublication k rs) ≤ b^k + k * e` for `rejectRate ≤ b ≤ 1` and `chance (g = .inr none) ≤ e`. `f9_noPublication_counts_scan_abort` (`Referee/P6Probe.lean:405-413`) verifies that when `scan = none` always, `yes (retry μ (Honest.guard draw) noPublication 8 []) = 1`.

In addition, `P6/Scan.lean` (`scan_abort`, proving `C(N, 20) * (20/N)^64 ≤ 2^-679` using `20! ≥ 2^60`) and `P6/Circle.lean` (`circle_abort`, proving `≤ 3(pa)^16 + 3c` for three 16-digest streams) genuinely discharge `Certificate.scan` and `Certificate.circle` on the product space `Words X = (Triple × ScanWords) × X` in `Trial.publication`. Exact rational recomputation in Python confirms every numerical inequality in `P6/Failure.lean` and `P6/Scan.lean`: `20! = 2,432,902,008,176,640,000 ≥ 2^60`, `C(2^21, 20) * (20 / 2^21)^64 ≈ 2^-708.474 ≤ 2^-679`, `D = 0.061291086... < 612911 / 10^7`, `1 - D > 9387089 / 10^7`, and `(612911 / 10^7)^8 + 8 / 2^70 = 1.99149548502e-10 < 1992 / 10^13`.

### 2.2 What remains assumed for `0.9387089` and `1.992e-10`

The quantitative liveness bounds remain conditional on unproved algebraic premises for Aspis V2:

1. **Uninstantiated screens, chains, `Helpers`, and `minors` in `Trial.publication`.** `Trial.publication` (`P6/Trial.lean:62-77`) still assumes all four `Screen` instances with degree budgets `128,520`, `15,870`, `47,770`, and `70,386`, all four `Chain` certificates, `vectors : Helpers μ F atom`, and the implication `minors` from avoiding the screens and helper singularity to `Minors (run i) G`. Because `Trial.publication` replaces `Draws t` with an abstract product `Words X`, it re-assumes `Helpers` (which `P5/Basis.lean` had discharged on `Draws t`), and `Trial.publication` is not yet wired into `P5/Joint.lean`'s combined privacy-and-liveness theorem (which still invokes Pass 5's `Honest.publication` with `Screen.fails` and `t.isNone`).
2. **Concrete matrix rank gaps (`P6/Minors.lean`, `P6/MaskMinor.lean`, `P6/Terminal.lean`, `P6/Joint.lean`, `P6/Guard.lean`).** Pass 6 connects `P5/Matrices.lean` to `Trial.Attempt`: it constructs the 8,250-dimensional `freeMap` (`P6/Free.lean:30-36`), proves `balanced` (`P6/Noise.lean:49-67`), proves `tracePass` (`(traceMatrix p).rank = 119 → range ((full p).comp freeMap) = range (full p)`, `P6/Guard.lean:56-66`), proves `mask_strict` (`P6/Terminal.lean:86-90`), proves `spare_zero`, `active_zero`, `constant_unit`, and `joint_strict` for terminal coordinate `188` (`P6/Joint.lean:47-99`), and reduces `(attempt p c s).ready` to `rank(traceMatrix p) = 119`, `509 ≤ finrank(range (blocks p).spare)`, and `rank(jointMatrix p) ≤ 510` (`Concrete.publish`, `P6/Guard.lean:73-78`). However, the concrete rank theorems proved in Lean are only `3 ≤ (traceMatrix p).rank` (`P6/Minors.lean:57-71`), `64 ≤ (helperMatrix p).rank` (`P6/Minors.lean:40-55`), and `64 ≤ (maskMatrix p).rank` (`P6/MaskMinor.lean:29-51`). The required rank-119 trace minor, rank-209 helper minor and 45 equations, rank-319 mask minor, mask upper bound `320`, projection onto `91` coordinates, spare rank `≥ 509`, joint rank `≤ 510`, derivation of `p : Points` from V2's sampled challenges, and polynomial degree/chain bounds after denominator clearing remain unproved.

---

## 3. Audit of F5: V2 payment AIR, 133 copy links, LogUp, and the squeeze reader

### 3.1 Comparison of `Payment` against `PROOF128.md` and the V2 Rust AIR

I compared `P6/Parameters.lean`, `P6/Poseidon.lean`, `P6/Lanes.lean`, and `P6/Payment.lean` line by line against `docs/v2-128/PROOF128.md`, `docs/v2-128/f5w24_statement.py`, `docs/v2-128/f5h_security.py`, and `docs/v2-128/quint_bench.py`:

- **Constants and 133 copy links (`P6/Parameters.lean`, `P6/parameters.py`).** `python3 -B docs/v2-128/lean/P6/parameters.py --check` exits `0`, confirming that `fullConstants` (`EXTERNAL_INITIAL_24 ++ EXTERNAL_FINAL_24`), `partialConstants` (`INTERNAL_24`), `emptyRoots` (`PAIR_EMPTY_ROOTS_24`), and all `133` copy edges (`0x44000000 + i`, kinds `0..4`, levels, rows, slots, starts, and widths) match `f5w24_statement.py:20-231` verbatim.
- **Row permutation and Poseidon2-24 (`P6/Poseidon.lean:12-107`).** `swapDigits` matches the 5-digit base-4 involution of `transport.rs:4-23` (`involution`). `pack` (`∑ i : Fin 4, X^i * f(4g + i)`) matches `qm31_pack_base4` (`quint_bench.py:241-255`). `external`, `full`, `partialRound`, `quad`, `step`, and `poseidon` match `evaluate_poseidon24_quad_f` (`f5w24_statement.py:1940-2229`) on every Boolean row `r ∈ 0..1023`, including rate-14 `xor12` absorption on local row `0`, quad-partial auxiliary residuals `z 24 - u 0`, `z 25 - v 0`, `z 26 - w 0` on local rows `2..5`, double-partial rounds on local rows `6..8`, and final full rounds on local rows `9..10`.
- **Semantic lanes (`P6/Lanes.lean:25-124`).** On every Boolean row `r ∈ 0..1023`, `initial` (node tweak `0x41531005`, owner/nullifier/note domain tags `0x41530001..3` and lengths `10, 20, 22`, fixed zero blocks), `chunk` (absorption zeroing at local row `12`), `path` (24 membership/super-root levels on blocks `57..62` local rows `1, 5, 9, 13`), `amount` (30-bit decomposition on rows `1008, 1010, 1012` via `z, succ_z, xor12_z`), `conservation` (row `1014`), `occupancy` (rows `1017, 1018`), `digests` (anchor, nullifier, recipient, change, `nextRoot`, `carry`, `frontier`, and `emptyRoots`), and `scalar` (lanes `94, 95` for `asset` at rows `44, 460, 508` and withdrawal `amount` at row `1010`) match `semantic_packed_24` (`f5w24_statement.py:2832-3205`).
- **Dual copy lanes, `LogUp`, `sums`, and `maskTotal` (`P6/Payment.lean:45-81`, `P6/Endpoints.lean`, `P6/CopyDegree.lean`, `P6/CopyList.lean`, `P6/Residues.lean`, `P6/Slots.lean`, `P6/Active.lean`, `P6/Copy.lean`).** `copyLane` implements `pd * cd * (pd * (h * cd + cn) - cd * pn)`, matching `copy_residual_24` (`f5w24_statement.py:2493-2511`). `rows` evaluates lanes `0..30` and both copy helpers `H1` (column `27`, lane `31`) and `H2` (column `28`, lane `32`), matching `f5h_security.py:185-282`. `Endpoints` verifies by kernel reduction that every link endpoint sits on an active row (`< 1024`, slot `< 2`) and that producer and consumer addresses are pairwise distinct. `CopyDegree` proves degree bounds `≤ 3192` (`compare`), `≤ 267` (`guard`), `≤ 265` (`numerator`), and `≤ 532` (`guard * numerator`). `Copy.logUp` proves both `LogUp` rational identities without extra nonvanishing hypotheses beyond the guard in `LogUp`, and `CopyReader.atCopy` discharges `CopyTests` from `Codes D` and equality of the C1 prefix log and root digest.

Four material gaps separate `Payment` from the full V2 AIR and spend relation:

1. **Five fields of `Air F G` remain abstract (`P6/Payment.lean:80-81`).** `Payment.air s opening` populates only `rows`, `sums`, `link`, and `maskTotal` on the 1,024 Boolean rows, inheriting `terminal`, `weight`, `inactive`, `finalEval`, and `queryWeight` from an unconstrained parameter `opening : Air F G` (`Sound/Decision.lean:70-80`). As witnessed in `f5_payment_air_opening_unconstrained_diagnostic` (`Referee/P6Probe.lean:776-792`), two `opening` records with distinct `terminal` functions both satisfy `RowLayout`. Consequently, V2's extension-point terminal polynomial `terminal_f5w24` (multilinear `Selectors24`, `eq(z, alpha)`, Horner combination in `theta`, and degree-4 `mu` term in `f5h_security.py:263-282`) is not yet formalised, and eight of the nine fields of `Tables` (`Sound/Registered.lean:17-31`: `final`, `parity`, `values`, `kappa`, `first`, `second`, `endpoint`, and `semantic`) remain open.
2. **Public statement and transition validation are absent (`P6/Lanes.lean:9-21`).** `Payment.Statement` omits `stmt.payment.validate()` (`f5w24_statement.py:3227`, requiring positive withdrawal amount and values below `2^30`) and `validate_transition_24` (`f5w24_statement.py:2796-2828`, requiring `next_pair_index < 2^20`, `aft.next_pair_index = idx + 1`, and unchanged frontier levels outside `carry`). As witnessed in `f5_payment_statement_unvalidated_diagnostic` (`Referee/P6Probe.lean:797-807`), a withdrawal with `amount = 0` and `appendIndex = 2^20 + 5` still satisfies `RowLayout`.
3. **No spend-relation semantics (`P6/Payment.lean:87-89`).** `Payment.relation` states only that `lanes` and `difference` vanish on the unpermuted witness; Pass 6 does not prove that a valid trace satisfies Poseidon2 commitments, nullifier derivation, 24-level Merkle membership, integer value conservation, or append-frontier updates (`PROOF128.md:183-195`).
4. **Canonical final-payload parsing vs total registration (`P6/Payload.lean:31-69`).** `Payload.parseFinal` checks exact length `2560` and canonical M31 words (`< p`) and rejects malformed inputs (`f5_payload_exact_probe`, `Referee/P6Probe.lean:811-849`), while `CopyReader` passes the total function `Payload.decode`, leaving malformed-payload rejection to the unconstructed byte verifier.

### 3.2 Status of the squeeze reader and `transfer`

`P6/Route.lean` and `P6/Squeeze.lean` reconstruct the Pass 5 reservation router `proposed` and `once` from the byte-oracle trace alone (`routes`, `assignedAt`, `P6/Route.lean:45-62`). `squeeze e t x r : Option Digest` (`P6/Squeeze.lean:15-16`) returns `some y` iff there is a first-occurrence byte query `i` with `entry t i = some (x, y)`, `(beforeRead t i).lookup x = none`, and `assignment e t i = some r`, and returns `none` otherwise (`unmatched`). Under every `Lift`, `noFallback` (`P6/Squeeze.lean:52-55`) proves `squeeze e t x r = some y → y = bundle e ((v.calls r.1).2, v.noise r.1) r.2`.

Thus the partial reader `squeeze` itself has **no fallback**. However, two qualifications remain:

- **Pass 5's oracle exchange still falls back.** Pass 6 does not alter `P5/Reserve.lean`: on any unmatched length-33..35 squeeze, `Reserve.response` (`P5/Reserve.lean:107-110`) still returns the unreserved raw digest `(w i).1`, while `squeeze` returns `none` (`f5_squeeze_no_fallback_vs_reserve_diagnostic`, `Referee/P6Probe.lean:855-892`).
- **`Squeeze` and `Lift.bytePaths` are not wired into `Reader.payment`.** `squeeze` takes the producer's oracle-log index `r.1 : Fin Q` (inside `r : Reservoir e Q`) as an input rather than deriving it from a proof byte stream, and Pass 6 constructs no byte-level V2 verifier execution proving `transfer` in `Reader.payment` (connecting an accepting byte transcript to matched squeezes, `Paths`, `Wire`, `Decoded`, and `Tables`).

---

## 4. Audit of F8: tree-call protection, private sampling, and remaining gaps

### 4.1 Coverage of V2's real hash schedule (`P6/Forest.lean`, `P6/TreeSites.lean`)

`P6/Forest.lean` and `P6/TreeSites.lean` model all three binary Merkle trees (`C1` with tag `0x71` and 512-byte payloads, `C2` with tag `0xf1` and 160-byte payloads, and the folded tree with tag `0x72` and 160-byte payloads) across all eight prover attempts (`Tree := Fin 8 × Fin 3`), with `N = 2^21` leaves per tree. Comparison with `ZK128.md:150-159` and `bincu_gaff.py:2803-2866` confirms that V2 hashes `N = 2^21` salted leaves even for the folded tree (padding the upper three quarters with zero payloads), derives salts via `H(k_t ∥ LE32(u))`, hashes leaves via `H(0x10 ∥ tag ∥ payload ∥ salt)`, and hashes parents via `H(0x52 ∥ 0x02 ∥ left ∥ right)`. `Forest.protects`, `Forest.separate`, `Forest.hidden`, and `Forest.sizes` prove exact cardinality `24 * (3N - 1) = 150,994,920` call sites and `24 * 3N = 150,994,944` labels, field recovery of the pinned seed/salt/left child, injectivity of `key` under injective labels, and hidden-label protection for arbitrary `opened` and `through` sets.

The `150,994,920` tree sites do **not** cover V2's full `151,520,064`-site hash schedule (`ZK128.md:159`). Exactly `525,144` non-tree call sites (`f8_forest_tree_sites_probe`, `Referee/P6Probe.lean:952-977`) remain outside `Forest`:

| Omitted site class (`ZK128.md:157-159`) | Formula (8 attempts) | Sites omitted |
|---|---|---:|
| Legacy reservation expander | `8 * 2 * 21,345` | `341,520` |
| Base-trace noise expander | `8 * 2 * 8,250` | `132,000` |
| Private `F`-column expander (`D`, `H1`, `H2`) | `8 * 2 * 3,072` | `49,152` |
| Fiat-Shamir transcript calls | `8 * 245` | `1,960` |
| Master/retry/fixture/public/binding/tree-seed derivations | `8 * 64` | `512` |
| **Total omitted from `Forest`** | **`151,520,064 - 150,994,920`** | **`525,144`** |

In addition, four structural assumptions remain open in F8:

1. **No `Circuit` or `Wiring` for V2.** `Forest` proves algebraic input separation on an abstract `Site`/`Label` pair; it does not construct a causal `Circuit` (`P5/Session.lean:46-50`) or `Wiring` (`P5/Session.lean:59-69`) scheduling the `151,520,064` calls together, nor does it link the `24` tree seeds (`150,994,944 - 150,994,920 = 24`) to a single master/attempt seed derivation chain.
2. **Single pre-circuit unpinned query only (`P6/Prior.lean`).** `Prior.publicDigest` (`P6/Prior.lean:39-46`) allows one unpinned public read (`prefetch h k`, charging `a + 1`) before `execute`, leaving any subsequent unpinned or `B`-only oracle queries unaddressed.
3. **Disconnected independent-blocks sampling (`P6/Samples.lean`–`P6/Schedule.lean`).** `PrivateDraws.independentBlocks` (`P6/Schedule.lean:63-69`) genuinely eliminates Pass 5's defect where a future unused attempt's reserve failure aborted an earlier attempt, and formalises the 16-word low-31-bit base-word unpacking (`P6/Words.lean:33-53`), three fixture words, 21,345 legacy draws, 8,250 trace draws, and 3,072 private `F` draws, bounding distance to `retry p g (actual ...) 8 []` by `tail radix + 8 * 3072 * rejected radix f^2` (exact Python evaluation confirms `2.662370e-67 ≈ 2^-221.1565`, with `tail radix = 2.072680e-76`, `f = 45671926060252476630107084286792841360213803007`, `U mod f = 381116250383543610507298442165971595567872`, and `ceil(U/f) = 2535301206359416914826800145153`). However, `hashed` draws the challenge `a` from `p` independently of the private draws `(x, y)` (before any hybrid simulation), projects `V F 3072` onto `Balanced P` via a noncomputable `leftInverse` retraction (`P6/Attempts.lean:67-68`) rather than V2's balancing assignment, is not wired into `Privacy.privacy` or `Joint.joint` (whose `blocks` hypothesis still requires bound `tail radix` without the `2.66237e-67` term), and leaves the `2.66237e-67` evaluation and any updated privacy exponent outside Lean.
4. **Static `(a, q)` query split and `Perturbation` offset/affine.** Adaptive splitting of `Q` between pre-publication and post-publication queries, as well as the `offset` and `affine` components of `Perturbation` (`P5/Joint.lean:23-35`), remain open.

---

## 5. Audit of F6: dimension-derived operation counts and uncounted arithmetic

### 5.1 Fixes to Pass 5's elimination defects

Pass 6 genuinely fixes the three core defects of Pass 5's `Eliminate.counted` (`REFEREE-LEAN-P5.md` Section 5.2):

1. **Elimination count derived from matrix dimensions (`P6/Pivot.lean:21-59`, `P6/Sweep.lean:21-60`).** `Dense.Metered.step A i k` takes no caller-supplied `width` or `height` parameters. It computes `z := (A k (.inl i))⁻¹` (charging `1`), builds `u := row (fun j => (z * A k j, 1))` by summing `1` over every cell of `Mid ⊕ Channel` (`256 + 108 = 364`), and builds the updated rows via `grid` over `Mid` (`255` non-pivot rows × `364` columns × `2` ops = `185,640`), giving `1 + 364 + 185,640 = 186,005` per pivot (`stepSpec`) and `≤ 256 * 186,005 = 47,617,280` across `order` (`allSpec`). `search` (`P6/Sweep.lean:7-19`) counts pivot zero tests directly, yielding `≤ 256 * 257 / 2 = 32,896`.
2. **Array-materialised pivot row (`P6/Pivot.lean:7-43`, `P5/Dense.lean:11-17`).** Because `row` calls `grid` and `pair` / `table` (`Array.ofFn`), `u` is stored in arrays before updating any other row, removing Pass 5's unmaterialised closure defect.
3. **Discharged `Agreement` and grouped-RO wiring (`P6/Project.lean`, `P6/Data.lean`, `P6/Merkle.lean`, `P6/Win.lean`).** `Metered.data` implements all six fields of `Dense.Data M G` using `project : G → M` (`P6/Project.lean:21-32`), `perm`, and `inspect 0 R`, proving `Agreement` with no agreement premise (`P6/Data.lean:40-45`). `Sound.RO.Metered.collect` materialises all three leaf tables via `Lookup.descend` in `≤ 22 * (2,097,152 * (l₁ + l₂) + 524,288 * l₃)` digest comparisons (`P6/Merkle.lean:15-38`), and `Sound.RO.Metered.same` and `transform` (`P6/Win.lean:35-79`) prove that `Metered.recover` and `IOP.extract` return the same valid witness on clean accepting grouped-RO logs.

### 5.2 Uncounted arithmetic and remaining F6 gaps

Despite these fixes, `Counts` (`P6/Run.lean:39-48`) does **not** establish a full operational arithmetic bound matching `PROOF128.md:161-175`:

1. **Uncounted callback arithmetic (`f6_uncounted_callback_diagnostic`, `Referee/P6Probe.lean:1027-1052`).** `Counts` charges `1` per call to `d.good` (`tests = 2,097,152`), `1` per matrix entry assembled via `d.left` and `d.right` (`entries ≤ 93,184`), `1` per decoded witness coordinate via `d.down` and `d.move` (`outputs ≤ 27,648`), and `1` per `d.check` invocation (`checks ≤ 1`, covering `31,877` scalar/polynomial zero tests in `Data.size`). None of the field arithmetic inside those callbacks is counted:
   - evaluating `IOP.left` and `IOP.right` inside `d.good` across `2^21` fibres (`PROOF128.md:165, 173` estimates `45` `M`-ops and `402` `G`-ops per fibre, or up to `187,300,613,572` `M`-ops);
   - evaluating the `256 × 256` line-basis polynomials `d.left` and `256 × 108` inverse circle transforms `d.right` (`PROOF128.md:167` estimates `181,248` `M`-ops);
   - evaluating `Payment.relation` (`54` Poseidon2-24 permutations, semantic constraints, and `133` copy-link polynomials) inside `d.check` (`PROOF128.md:169` estimates `210,372` `M`-ops);
   - applying `project` and `perm` across `27,648` entries.
2. **Mixed units and `G`-vs-`M` elimination cost.** `fieldOps ≤ 47,617,280` counts operations in `G = F_p^10` (charging `1` for inversion in `G`, `1` for multiplication in `G`, `2` for fused multiply-subtract in `G`, and `0` for row swaps `A ∘ Equiv.swap i k`), whereas `PROOF128.md:167, 171` interpolates in `M` and prices a single `G` multiplication at `222` `M`-ops. `tests`, `entries`, `fieldOps`, `search`, `outputs`, `checks`, and `comparisons` have incompatible units and are not combined into a single base-field or RAM complexity bound; array/list allocation and memory usage are uncounted.
3. **Noncomputability of the assembled instance and grouped-RO scope.** While `Pivot`, `Sweep`, `Run`, `Merkle`, and `inspect` are computable (`f6_metered_computable_eval`, `[propext]` only), `Metered.data` (`P6/Data.lean:27-38`), `project` (`P6/Project.lean:4, 21-22`), and `Metered.recover` (`P6/Win.lean:5, 15-19`) are `noncomputable` because `D.line.poly`, `observation`, `AdjoinRoot.powerBasis`, and `DecidableEq` on `F`/`G`/`Polynomial` use classical Mathlib APIs. Moreover, `Merkle.collect` performs an `O(N * Q)` linear scan rather than `PROOF128.md:175`'s `O(Q + N)` binary trie, and `Metered.transform` applies only to the grouped oracle `RO.run`, not the byte-string oracle `Packing.byteRun`.

---

## 6. Before-and-after comparison for each claimed discharge

| Gap | Before (Pass 5) | After (Pass 6) | Referee assessment |
|---|---|---|---|
| **F9** (`Failure`, `Scan`, `Circle`, `Trial`, `Layout`, `Minors`, `Free`, `Noise`, `Terminal`, `Joint`, `Guard`, `MaskMinor`) | `Screen.fails` ignored zero specialised polynomials; `retry` exhaustion excluded `scan = none` aborts; `circle` and `scan` bounds were assumed in `Certificate`; `P5/Matrices.lean` had zero proofs and zero importers. | `Chain.fails` catches zero polynomials via `Chain`; `noPublication` (`t.join.isNone`) includes `scan = none` aborts (`eightErrors < 1992/10^13`); `Circle` and `Scan` prove `3(pa)^16 + 3c` and `2^-679` on `Words X` (`Trial.publication`); `Free`/`Noise`/`Terminal`/`Joint`/`Guard`/`Minors`/`MaskMinor` wire `P5/Matrices.lean` to `Concrete.publish` and prove ranks `≥ 3`, `≥ 64`, `≥ 64` plus `mask_strict`, `constant_unit`, `balanced`, `tracePass`. | **Genuine fix of both event defects and `circle`/`scan` bounds; partial closure of F9.** `Trial.publication` still assumes 4 `Screen`s, 4 `Chain`s, `Helpers`, and `minors` (and is unwired from `P5/Joint.lean`); concrete rank-119/209/319/509/510 minors, degree/chain proofs, and challenge-to-`Points` wiring remain open. |
| **F5** (`Parameters`, `Poseidon`, `Lanes`, `Payment`, `Endpoints`, `CopyDegree`, `CopyList`, `Residues`, `Slots`, `Active`, `Copy`, `CopyReader`, `Payload`, `Trace`, `Paths`, `Lift`, `Route`, `Squeeze`) | `decode`, `aux`, `RowLayout`, and `Tables` were completely abstract; byte-path lifting and partial squeeze reading did not exist; `Reserve.response` fell back on unmatched squeezes; `transfer` in `Reader.payment` was assumed. | Real V2 width-24 Poseidon2, Boolean-row payment lanes, and 133 copy links formalised (`parameters.py --check` green), discharging `RowLayout`, both `LogUp` identities, and `CopyTests` (`CopyReader.atCopy`); canonical 2,560-byte `parseFinal` proved; `Lift.bytePaths` lifts checked byte paths; `Squeeze.squeeze` rejects unmatched squeezes (`none`) and matches reserved bundles (`noFallback`). | **Genuine construction of V2 Boolean-row AIR, copy/LogUp tests, payload parser, path lift, and no-fallback squeeze reader; partial closure of F5.** Five fields of `Air F G` (`terminal`, `weight`, `inactive`, `finalEval`, `queryWeight`) and 8/9 fields of `Tables` remain open; statement/transition validation and spend semantics are omitted; `Reserve.response` still falls back; `transfer`, `Codes D`, `BCH25`, Poseidon2 binding, and `Q = 2^128` vacuity remain open. |
| **F8** (`Samples`, `Attempts`, `Stop`, `Words`, `Schedule`, `Prior`, `Forest`, `TreeSites`) | `blocks` assumed raw-to-ideal proximity for the prover while Pass 5's `supply` aborted on unused later attempts' reserve failures; `Wiring.protects` barred all pure-`B` calls; only a 9-slot toy tree existed (`P5/Tree.lean`). | `PrivateDraws.independentBlocks` bounds per-attempt raw digest sampling (fixture, 21,345 legacy, 8,250 trace, 3,072 `F` draws, stopping on first terminal) within `tail radix + 8*3072*r_f^2` (`≈ 2.66237e-67`); `Prior.publicDigest` handles one pre-circuit unpinned query; `Forest`/`TreeSites` prove field recovery, separation, hiding, and exact counts (`150,994,920` sites / `150,994,944` labels) for all 24 trees. | **Genuine progress on stopping-time private sampling, one prior public query, and 24-tree key separation; partial closure of F8.** `525,144` non-tree hash sites (expanders, transcript, seed derivations) and `Circuit`/`Wiring` assembly remain open; `Forest` assumes 24 independent tree seeds; `independentBlocks` uses an independent guard `p` and noncomputable retraction and is unwired from `Privacy.privacy`/`Joint.joint`; adaptive `(a, q)` split remains open. |
| **F6** (`Pivot`, `Merkle`, `Project`, `Sweep`, `Run`, `Data`, `Win`) | `Eliminate.counted` took caller-supplied `(width, height)` literals, left pivot row `u` unmaterialised, omitted pivot search/filtering/assembly/lookup counts, left all six `Agreement` functions unimplemented, and was unwired from `RO.win`. | `Metered.step`/`solve`/`run` derive `47,617,280` elimination ops and `32,896` pivot comparisons from `Mid`/`Channel` with array-stored pivot row `u`; `Merkle.collect` counts digest comparisons (`≤ 22*(2097152*(l₁+l₂)+524288*l₃)`); `Data.agreement` discharges all six `Agreement` equations; `Win.same`/`transform` prove equal witness extraction with `IOP.extract` under grouped `RO.run`. | **Genuine fix of elimination metering, pivot materialisation, `Agreement`, and grouped-RO equivalence; partial closure of F6.** Arithmetic inside callbacks (`d.good`, `d.left`, `d.right`, `d.down`, `d.move`, `d.check`), `G`-vs-`M` unit conversion, swaps, and memory remain uncounted; `Metered.data`/`recover` are `noncomputable`; `Merkle.collect` is `O(N * Q)`; byte-oracle `Reader.payment` wiring remains open. |

---

## 7. Classified findings and verdict

### 7.1 Findings summary

| ID | Classification | Scope | Citation | Finding |
|---|---|---|---|---|
| P6-F9a | **NOT AN ISSUE** | F9 (Zero-poly fix, `scan = none` fix, `Circle`/`Scan` bounds, concrete matrix wiring) | `P6/Failure.lean:13-130`, `P6/Scan.lean:33-68`, `P6/Circle.lean:10-106`, `P6/Trial.lean:62-77`, `P6/Free.lean:30-75`, `P6/Noise.lean:49-67`, `P6/Terminal.lean:68-90`, `P6/Joint.lean:47-118`, `P6/Guard.lean:56-78`, `Referee/P6Probe.lean:385-413, 630-691` | Both Pass 5 event defects are genuinely repaired (`Chain.fails` catches zero polynomials; `noPublication` counts `scan = none` aborts inside `1992/10^13`), `circle` and `scan` abort bounds are proved on `Words X`, and `P5/Matrices.lean` is wired to `Concrete.publish`. |
| P6-F9b | **CONFIRMED** | F9 (Unproved large minors, screens/chains, and unwired `Trial.publication`) | `P6/Trial.lean:62-77`, `P6/Minors.lean:40-71`, `P6/MaskMinor.lean:29-51`, `P6/Guard.lean:73-78` | `Trial.publication` still assumes all four `Screen`s, four `Chain`s, `Helpers`, and `minors`, and is not wired into `P5/Joint.lean`; concrete proofs reach only ranks `3`, `64`, `64` instead of `119`, `209`, `319`, `≥ 509`, `≤ 510`, and `Points` is not derived from sampled challenges. |
| P6-F5a | **NOT AN ISSUE** | F5 (V2 Boolean-row AIR, 133 copy links, dual `LogUp`, `CopyReader`, `Payload`, `Lift`, `Squeeze`) | `P6/Parameters.lean`, `P6/Poseidon.lean:12-107`, `P6/Lanes.lean:25-124`, `P6/Payment.lean:45-104`, `P6/Endpoints.lean:13-54`, `P6/Copy.lean:22-68`, `P6/CopyReader.lean:34-43`, `P6/Payload.lean:34-69`, `P6/Lift.lean:33-50`, `P6/Squeeze.lean:15-55`, `Referee/P6Probe.lean:746-771, 811-849, 896-901` | Boolean-row Poseidon2-24, semantic lanes, 133 copy links, and dual `LogUp` identities match `f5w24_statement.py` and `f5h_security.py`; `RowLayout`, `CopyTests`, canonical 2,560-byte payload parsing, checked byte-path lifting, and no-fallback partial squeeze reading are proved and jointly satisfiable. |
| P6-F5b | **CONFIRMED** | F5 (Abstract `opening`, missing statement validation, spend semantics, `Reserve` fallback, `transfer`) | `P6/Payment.lean:80-89`, `P6/Lanes.lean:9-21`, `P5/Reserve.lean:107-110`, `P6/Squeeze.lean:15-16`, `P5/Reader.lean:70-81`, `Referee/P6Probe.lean:776-807, 855-892` | `Payment.air` leaves `terminal`, `weight`, `inactive`, `finalEval`, and `queryWeight` abstract (8/9 `Tables` fields remain open); `Statement` omits `validate()` and `validate_transition_24`; spend semantics is unproved; `Reserve.response` still falls back while `Squeeze` is unwired from `Reader.payment`; `transfer`, `Codes D`, `BCH25`, Poseidon2 binding, and `E(2^128) > 1` remain open. |
| P6-F8a | **NOT AN ISSUE** | F8 (Stopping-time private sampling, prior public query, 24-tree site protection) | `P6/Samples.lean:11-88`, `P6/Attempts.lean:16-80`, `P6/Stop.lean:21-55`, `P6/Words.lean:33-72`, `P6/Schedule.lean:39-69`, `P6/Prior.lean:11-46`, `P6/Forest.lean:9-91`, `P6/TreeSites.lean:8-60`, `Referee/P6Probe.lean:921-977` | Stopping-time private digest sampling (`independentBlocks`), one pre-circuit public read (`publicDigest`), and exact separation/hiding/cardinalities (`150,994,920` sites / `150,994,944` labels) for all 24 trees are proved and jointly satisfiable. |
| P6-F8b | **CONFIRMED** | F8 (525,144 omitted hash sites, independent seeds/guard, missing V2 `Circuit`/`Wiring`) | `P6/Forest.lean:13-41`, `P6/TreeSites.lean:30-31`, `P6/Attempts.lean:67-68`, `P6/Schedule.lean:47-66`, `P6/Prior.lean:39-46`, `Referee/P6Probe.lean:952-977` | `Forest` omits `525,144` non-tree call sites (`341,520` legacy, `132,000` trace, `49,152` `F`, `1,960` transcript, `512` seed/retry/binding), assumes 24 independent tree seeds, and builds no `Circuit` or `Wiring`; `independentBlocks` assumes an independent guard `p` and noncomputable retraction and is unwired from `Privacy.privacy`/`Joint.joint`; adaptive `(a, q)` split remains open. |
| P6-F6a | **NOT AN ISSUE** | F6 (Dimension-derived elimination metering, array pivot row, `Agreement`, grouped-RO equivalence) | `P6/Pivot.lean:21-59`, `P6/Sweep.lean:7-60`, `P6/Run.lean:8-82`, `P6/Merkle.lean:9-48`, `P6/Project.lean:8-32`, `P6/Data.lean:17-45`, `P6/Win.lean:15-79`, `Referee/P6Probe.lean:96-101, 995-1022` | Elimination ops (`47,617,280`) and pivot comparisons (`32,896`) are genuinely derived from matrix dimensions with an array-stored pivot row; all six `Agreement` equations are proved; `Metered.recover` and `IOP.extract` return the same valid witness on clean accepting grouped-RO logs. |
| P6-F6b | **CONFIRMED** | F6 (Uncounted callback arithmetic, mixed units, `noncomputable` assembly, grouped-RO scope) | `P6/Run.lean:39-48`, `P6/Data.lean:27-38`, `P6/Merkle.lean:15-22`, `P6/Win.lean:5-19, 69-79`, `Referee/P6Probe.lean:1027-1052` | Field operations inside `d.good` (`2^21` fibres), `d.left`/`d.right` (`93,184` entries), `d.down`/`d.move` (`27,648` decodes), and `d.check` (`31,877` equations) are uncounted; `Counts` mixes `G` ops with callback counts and `O(N * Q)` Merkle comparisons; `Metered.data` and `recover` are `noncomputable`; `transform` is not wired into the byte-string oracle `Reader.payment`. |

### 7.2 Verdict

**Now proved (kernel-checked under `[propext, Classical.choice, Quot.sound]`):**

1. **Corrected publication failure accounting and abort bounds (`P6/Failure.lean`, `P6/Scan.lean`, `P6/Circle.lean`, `P6/Trial.lean`):** Zero specialised polynomials count as failures under `Chain.fails`, early `scan = none` aborts are counted inside `noPublication` (`< 1992 / 10^13`), and the circle (`≤ 3(pa)^16 + 3c`) and scan (`≤ 2^-679`) abort probabilities are proved on product draws `Words X`.
2. **Concrete matrix structure and small minors (`P6/Layout.lean`, `P6/Free.lean`, `P6/Noise.lean`, `P6/Terminal.lean`, `P6/Joint.lean`, `P6/Guard.lean`, `P6/Minors.lean`, `P6/MaskMinor.lean`):** `P5/Matrices.lean` is wired to `Concrete.publish` with proved 8,250-dimensional balanced `freeMap`, `tracePass`, `mask_strict`, `constant_unit`, `joint_strict`, and rank lower bounds `3` (trace), `64` (helper), and `64` (mask).
3. **V2 Boolean-row AIR, 133 copy links, dual `LogUp`, payload parser, path lift, and no-fallback squeeze reader (`P6/Parameters.lean`–`P6/Squeeze.lean`):** `RowLayout`, both `LogUp` identities, and `CopyTests` hold for V2's width-24 Poseidon2, semantic lanes, and 133 copy links; `Payload.parseFinal` validates canonical 2,560-byte final payloads; `Lift.bytePaths` lifts checked byte paths; and `Squeeze.squeeze` returns `none` on unmatched squeezes and matches reserved bundles under every `Lift`.
4. **Stopping-time private sampling, prior public read, and 24-tree key protection (`P6/Samples.lean`–`P6/TreeSites.lean`):** `independentBlocks` bounds independent private digest draws through stopping at eight attempts by `tail radix + 8 * 3072 * rejected radix f^2`; `publicDigest` accounts for one pre-circuit public query; and `Forest`/`TreeSites` prove field recovery, separation, hiding, and exact counts (`150,994,920` sites / `150,994,944` labels) for all 24 trees.
5. **Dimension-derived elimination metering, `Agreement`, and grouped-RO extractor equivalence (`P6/Pivot.lean`–`P6/Win.lean`):** `Metered.step`/`solve`/`run` derive `47,617,280` `G`-ops and `32,896` pivot comparisons from matrix dimensions with an array-stored pivot row; `Data.agreement` discharges all six `Agreement` equations; and `Win.same`/`transform` prove equal witness extraction with `IOP.extract` on clean accepting grouped-RO logs.

**Still remaining before >128-bit classical security for Aspis V2 is established:**

1. **F9:** Prove the concrete rank-119 (trace), rank-209 (helper and 45 equations), rank-319 (mask, upper bound 320, 91-coordinate projection), spare-≥509, and joint-≤510 bounds, derive `Points` from V2's sampled challenges, prove the four polynomial `Screen`s and `Chain`s with their degree budgets, and wire `Trial.publication` into `P5/Joint.lean`.
2. **F5:** Formalise V2's extension-point `terminal`, `weight`, `inactive`, `finalEval`, and `queryWeight` inside `Air F G`, discharge the remaining eight fields of `Tables`, add `validate()` and `validate_transition_24` plus spend-relation semantics, formalise the byte-level verifier to prove `transfer` in `Reader.payment` (connecting matched squeezes to `Wire`), instantiate `Codes D`, resolve `BCH25_Theorem_4_6 G`, add Poseidon2 note-commitment binding, and tighten the vacuous `Q = 2^128` collision bound (`J(2^128) = 1.5 + 2^-129`).
3. **F8:** Construct a single causal `Circuit` and `Wiring` covering all `151,520,064` call sites (adding the `525,144` omitted expander, transcript, and seed-derivation calls and linking the 24 tree seeds to one master seed), wire `independentBlocks` into `Privacy.privacy` / `Joint.joint` with V2's actual balancing map and updated numerical exponent, discharge `offset`/`affine` in `Perturbation`, and model adaptive `(a, q)` query splitting.
4. **F6:** Account for all field arithmetic inside `d.good`, `d.left`, `d.right`, `d.down`, `d.move`, and `d.check` in a single base-field unit, replace the `O(N * Q)` Merkle scan with a linear-time trie index, make the assembled extractor computable, and wire it into the byte-string soundness theorem `Reader.payment`.
5. **Source-to-model refinement:** Connect the Lean prover, verifier, and settlement models to the compiled Rust / SBF v3 implementation.

---

## 8. Independent compilation receipts

All modules were compiled sequentially, one file at a time, from base revision `70a2abb96e3116307ee40cacc0ce034138e39c9f` on arm64 Darwin under Lean 4.32.0 with `/usr/bin/time -l lake env lean -M6144 -j1` against the prepared `AspisFormal` Mathlib cache. No package build was run. Source integrity checks passed before compilation: `python3 -B docs/v2-128/lean/Sound/quintic_certificate.py --check` exited `0`; `python3 -B docs/v2-128/lean/P6/parameters.py --check` exited `0`; `shasum -a 256 -c` passed `7/7` on `ZK.sha256`, `19/19` on `P4.sha256`, `31/31` on `P5.sha256`, and `47/47` on `P6.sha256` (`P6.sha256` SHA-256: `deb9455df6c5f348a01022d1425cb978dca269e5ac32bee3968594d512552a5e`); and `grep` confirmed zero occurrences of `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `partial` in `docs/v2-128/lean/P6/*.lean` and `docs/v2-128/lean/Referee/P6Probe.lean`.

- **Prerequisite modules (91 files across `Sound/`, `ZK/`, `P4/`, `P5/`, and `Referee/SoundGeometry`, `P4Probe`, `P5Probe`):** all exited `0`, `0` swaps, summed wall `861.20 s`, peak RSS `3,828,809,728` bytes (`3.57 GiB`), all `349/349` `#print axioms` checks strictly within `[propext, Classical.choice, Quot.sound]`.
- **Pass 6 modules (`docs/v2-128/lean/P6/*.lean`, 46 files; summed wall `136.23 s`, peak RSS `3,834,249,216` bytes / `3.57 GiB`, `0` swaps, all `186/186` `#print axioms` checks strictly within `[propext, Classical.choice, Quot.sound]`):**

| Target | Exit | Wall (s) | Peak RSS (bytes) | Swaps | `#print axioms` checks |
|---|---:|---:|---:|---:|---:|
| `docs/v2-128/lean/P6/Parameters.lean` | 0 | 3.90 | 2,786,131,968 | 0 | 1 |
| `docs/v2-128/lean/P6/Poseidon.lean` | 0 | 3.34 | 3,031,171,072 | 0 | 3 |
| `docs/v2-128/lean/P6/Lanes.lean` | 0 | 3.27 | 3,014,410,240 | 0 | 1 |
| `docs/v2-128/lean/P6/Payment.lean` | 0 | 3.29 | 3,016,933,376 | 0 | 7 |
| `docs/v2-128/lean/P6/Endpoints.lean` | 0 | 3.85 | 3,069,952,000 | 0 | 6 |
| `docs/v2-128/lean/P6/CopyDegree.lean` | 0 | 3.21 | 3,014,459,392 | 0 | 7 |
| `docs/v2-128/lean/P6/CopyList.lean` | 0 | 3.11 | 3,005,644,800 | 0 | 4 |
| `docs/v2-128/lean/P6/Residues.lean` | 0 | 3.10 | 3,021,832,192 | 0 | 4 |
| `docs/v2-128/lean/P6/Slots.lean` | 0 | 2.97 | 3,013,754,880 | 0 | 2 |
| `docs/v2-128/lean/P6/Active.lean` | 0 | 3.21 | 3,012,919,296 | 0 | 3 |
| `docs/v2-128/lean/P6/Copy.lean` | 0 | 2.71 | 3,012,329,472 | 0 | 3 |
| `docs/v2-128/lean/P6/Payload.lean` | 0 | 2.52 | 2,772,074,496 | 0 | 4 |
| `docs/v2-128/lean/P6/Trace.lean` | 0 | 2.39 | 2,775,597,056 | 0 | 3 |
| `docs/v2-128/lean/P6/Paths.lean` | 0 | 2.84 | 2,789,163,008 | 0 | 7 |
| `docs/v2-128/lean/P6/Lift.lean` | 0 | 2.38 | 2,772,942,848 | 0 | 4 |
| `docs/v2-128/lean/P6/CopyReader.lean` | 0 | 2.54 | 3,013,935,104 | 0 | 2 |
| `docs/v2-128/lean/P6/Terminal.lean` | 0 | 3.14 | 3,042,721,792 | 0 | 10 |
| `docs/v2-128/lean/P6/Layout.lean` | 0 | 7.70 | 3,042,263,040 | 0 | 6 |
| `docs/v2-128/lean/P6/Minors.lean` | 0 | 2.72 | 3,026,337,792 | 0 | 5 |
| `docs/v2-128/lean/P6/Free.lean` | 0 | 3.11 | 3,018,833,920 | 0 | 5 |
| `docs/v2-128/lean/P6/Noise.lean` | 0 | 8.64 | 3,834,249,216 | 0 | 4 |
| `docs/v2-128/lean/P6/Joint.lean` | 0 | 2.98 | 3,028,582,400 | 0 | 8 |
| `docs/v2-128/lean/P6/Failure.lean` | 0 | 2.76 | 3,029,909,504 | 0 | 8 |
| `docs/v2-128/lean/P6/Scan.lean` | 0 | 2.31 | 2,770,583,552 | 0 | 3 |
| `docs/v2-128/lean/P6/Circle.lean` | 0 | 2.58 | 2,784,657,408 | 0 | 3 |
| `docs/v2-128/lean/P6/Trial.lean` | 0 | 2.59 | 3,019,571,200 | 0 | 5 |
| `docs/v2-128/lean/P6/Guard.lean` | 0 | 3.03 | 3,150,561,280 | 0 | 5 |
| `docs/v2-128/lean/P6/MaskMinor.lean` | 0 | 2.65 | 3,016,835,072 | 0 | 1 |
| `docs/v2-128/lean/P6/Samples.lean` | 0 | 2.67 | 3,022,389,248 | 0 | 5 |
| `docs/v2-128/lean/P6/Attempts.lean` | 0 | 2.68 | 3,022,159,872 | 0 | 4 |
| `docs/v2-128/lean/P6/Stop.lean` | 0 | 2.55 | 3,019,718,656 | 0 | 1 |
| `docs/v2-128/lean/P6/Words.lean` | 0 | 2.54 | 3,014,639,616 | 0 | 4 |
| `docs/v2-128/lean/P6/Schedule.lean` | 0 | 2.50 | 3,017,441,280 | 0 | 3 |
| `docs/v2-128/lean/P6/Route.lean` | 0 | 2.39 | 2,773,876,736 | 0 | 5 |
| `docs/v2-128/lean/P6/Squeeze.lean` | 0 | 2.21 | 2,763,948,032 | 0 | 4 |
| `docs/v2-128/lean/P6/Prior.lean` | 0 | 2.19 | 2,664,890,368 | 0 | 2 |
| `docs/v2-128/lean/P6/Forest.lean` | 0 | 2.88 | 3,032,154,112 | 0 | 3 |
| `docs/v2-128/lean/P6/TreeSites.lean` | 0 | 2.80 | 3,025,256,448 | 0 | 4 |
| `docs/v2-128/lean/P6/Pivot.lean` | 0 | 2.00 | 2,012,823,552 | 0 | 4 |
| `docs/v2-128/lean/P6/Merkle.lean` | 0 | 1.89 | 2,012,463,104 | 0 | 2 |
| `docs/v2-128/lean/P6/Project.lean` | 0 | 2.50 | 3,003,744,256 | 0 | 2 |
| `docs/v2-128/lean/P6/Sweep.lean` | 0 | 2.08 | 2,022,227,968 | 0 | 3 |
| `docs/v2-128/lean/P6/Run.lean` | 0 | 1.99 | 2,038,071,296 | 0 | 4 |
| `docs/v2-128/lean/P6/Data.lean` | 0 | 2.46 | 3,010,904,064 | 0 | 4 |
| `docs/v2-128/lean/P6/Win.lean` | 0 | 2.51 | 3,015,557,120 | 0 | 4 |
| `docs/v2-128/lean/P6/Audit.lean` | 0 | 2.55 | 2,962,505,728 | 0 | 4 |

- **New referee probe file:**

| Target | Exit | Wall (s) | Peak RSS (bytes) | Swaps | `#print axioms` (16 theorems) | SHA-256 |
|---|---:|---:|---:|---:|---|---|
| `docs/v2-128/lean/Referee/P6Probe.lean` | 0 | 6.47 | 3,143,090,176 | 0 | `1` `[propext]`, `15` `[propext, Classical.choice, Quot.sound]` | `05aadd344df98daf225ab9f7dde62ad724f078ba3cba64eb1154352c408091d0` |
