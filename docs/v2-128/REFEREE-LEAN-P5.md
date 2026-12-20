# Independent Referee Audit of Lean Pass 5 (`docs/v2-128/lean/P5`)

## Executive Summary

I audited all 31 Lean 4 modules introduced in Pass 5 (`docs/v2-128/lean/P5/*.lean`, summarised in `docs/v2-128/LEAN-P5.md`) against the Pass 4 residual gaps for F5, F8, F9, and F6 recorded in `docs/v2-128/REFEREE-LEAN-P4.md`. I did not rely on the classifications in `LEAN-P5.md`. Every Pass 5 module and its 56 prerequisite modules compiled individually under Lean 4.32.0 (`lake env lean -j1 -M6144`), with zero swaps, zero `sorry`, and zero non-standard axioms (`[propext, Classical.choice, Quot.sound]`, or subsets thereof). Twelve independent referee probes in `docs/v2-128/lean/Referee/P5Probe.lean` compiled cleanly under the same command and axiom set.

Pass 5 makes genuine mathematical progress on all four residual gaps, and none of the four gaps is closed end-to-end for Aspis V2.

- **F8 (`P5/Lazy.lean`, `P5/Session.lean`, `P5/Conflict.lean`, `P5/Rows.lean`, `P5/RawRows.lean`, `P5/Privacy.lean`, `P5/Tree.lean`, `P5/Joint.lean`).** Pass 5 replaces Pass 4's collision-aborting independent-label model with a cached lazy-sampling execution (`execute`) over a general causal DAG (`Circuit` and `Wiring`), proves `Conflict.sameGuard` directly on `execute`, instantiates a 9-slot salted-tree and retry-chain example (`Tree.lean`), and proves the uniform-row commutation identity (`Rows.uniform`) for the constructed `supply` continuation. Two obligations remain open: `uniform` is partly relocated into the `blocks` hypothesis linking the prover's raw observation to `supply`, and `Wiring.protects` forbids any oracle slot whose key depends only on fixed `B` without an `x`-coordinate, while no full V2 circuit over all eight attempts and `2^21`-leaf trees is constructed.
- **F5 (`P5/Exchange.lean`, `P5/Packing.lean`, `P5/Causal.lean`, `P5/Grammar.lean`, `P5/Reserve.lean`, `P5/Transport.lean`, `P5/Predecessor.lean`, `P5/Book.lean`, `P5/Recovery.lean`, `P5/Reader.lean`, `P5/Wire.lean`, `P5/Numbers.lean`).** Pass 5 replaces the typed multi-output soundness oracle with a single untyped 256-bit byte-string random oracle (`Packing.byteRun`), formalises V2's exact domain prefixes and row shapes in `Grammar.lean`, proves `factor - 1 < 2^-95` and `factor * readLimit < R` in Lean (`Numbers.lean`), and constructs the pre-query `book` and `Restoration` for tree, coin, and final-coefficient registration (`Predecessor.lean`, `Book.lean`, `Recovery.lean`, `Wire.lean`). Three obligations remain open: `Reader.payment` still assumes `transfer` connecting an accepting byte-string verifier execution to `Paths`, `Wire`, and clean lifts; `Restoration` still leaves `aux` (discrepancy polynomials for all non-registered stages), `decode`, and `algebra` (`RowLayout` and `Tables`) unconstructed; and `Codes D`, `BCH25_Theorem_4_6 G`, Poseidon2 note-commitment binding, and the vacuity of `Q * factor * readLimit + J(Q) > 1` at `Q = 2^128` remain open.
- **F9 (`P5/Rate.lean`, `P5/Screen.lean`, `P5/Liveness.lean`, `P5/Basis.lean`, `P5/Directions.lean`, `P5/Matrices.lean`, `P5/Joint.lean`).** Pass 5 proves `Basis.basis` (`<= 2a`) and `Basis.fresh` (`<= a`) on the uniform draw tape, invokes `ZK/Ranks.lean`'s `Blocks.cancellations` via `Directions.variation` and `Joint.simultaneous`, and proves publication probability `> 0.9387089` and 8-retry exhaustion `< 1.992e-10` inside Lean (`Liveness.publication`). Both bounds rest on the uninstantiated `Certificate` hypothesis containing four polynomial `Screen` structures and `Certificate.minors`. `Matrices.lean` defines V2's four concrete matrices (`traceMatrix`, `helperMatrix`, `maskMatrix`, `jointMatrix`) and proves no theorem about them, and no other Pass 5 module imports `Matrices.lean`.
- **F6 (`P5/Eliminate.lean`, `P5/Dense.lean`, `P5/Extract.lean`, `P5/Lookup.lean`).** Pass 5 provides genuinely computable functions for dense Gaussian elimination (`V2.Eliminate.counted`, `V2.Dense.run`) and Merkle log descent (`V2.Sound.RO.seek`, `V2.Sound.RO.descend`), together with correctness proofs against `Solution` (`Extract.extract_solution`) and `RO.read` (`Lookup.lookup`). However, the `47,617,280`-operation bound in `V2.Dense.cost` is not an operational-semantics proof about `pivot` and `storeRows`: `Eliminate.counted` adds a caller-supplied literal formula `1 + width + (height - 1) * (2 * width)` per pivot step, decoupled from the matrix dimensions and omitting pivot search, fibre filtering, matrix assembly, relation checking, and Merkle lookup. Neither executable routine is wired into `RO.win`, and none of the six V2 functions in `Agreement` is implemented.

**Target not yet established.** Exceeding 128 bits of classical security without grinding for Aspis V2 is not yet established by the formalisation; the missing obligations are listed in Section 7.2.

---

## 1. Headline Theorem Statements, Hidden Hypotheses, and Joint Satisfiability

I inspected the exact Lean signatures of the seven Pass 5 headline theorems together with every field hidden inside their record parameters.

### 1.1 Soundness over a byte-string oracle: `V2.Sound.RO.Exchange.payment` and `Wire.wireRestoration`

`V2.Sound.RO.Exchange.payment` (`P5/Reader.lean:66-88`) states that for a concrete `Geometry M F G` (`D`), `Layout M F G Bytes` (`layout`), `e : Fin orderF ≃ F`, `user : User`, `order : Scan`, `packing : Packing (v2 e) S`, `decode : Bytes → Tail → G`, `aux : Auxiliary D R₀`, `C : Codes D`, `bch : BCH25_Theorem_4_6 G`, `Q : ℕ`, `valid : Log Bytes R₀ → Submission D Bytes R₀ → Prop`, and `E : Exchange.Trace → Prop`, if `algebra` and `transfer` hold then

```lean
prob (event fun y => E (byteRun user Q [] y)) ≤ Q * (factor * readLimit) + J Q ∧
  factor - 1 < 1/(2:ℚ)^95 ∧ factor * readLimit < R
```

The theorem takes the following hypotheses, including fields nested inside structures:

1. `D : Geometry M F G` and `layout : Layout M F G Bytes` (`P4/Paths.lean:12-22`), which supply circle evaluation nodes, embeddings `M → F → G`, leaf decoders `c1`, `c2`, `fold`, and injective 21-bit Merkle paths (`height`, `distinct`, `foldedHeight`, `foldedDistinct`).
2. `C : Codes D` (`Sound/Registered.lean`), asserting the Reed-Solomon / circle-code minimum-distance and list-decoding parameters for `D`'s evaluation domain.
3. `bch : BCH25_Theorem_4_6 G` (`Sound/BCH25.lean`), the external list-decoding / correlated-agreement axiom over `G = F_p^10`.
4. `packing : Packing (v2 e) S` (`P5/Packing.lean:10-20`), which embeds each stage's grouped raw response into `256`-bit digests via injective encoding into `Fin (width i) → Digest` (discharged in `P5/Packing.lean` via `encodable`).
5. `decode : Bytes → Tail → G` and `aux : Auxiliary D R₀ := Log Bytes R₀ → List (Cell R₀) → Key Bytes → ∀ i, (S i).message` (`P5/Reader.lean:55`), supplying the final-coefficient decoder and all non-registered discrepancy messages to `readPrefix`.
6. `algebra` (`P5/Reader.lean:70-77`): for every `log`, `u`, `b` satisfying `valid log u`, `Paths ... log`, `Clean ... log`, and `Decoded D sample reader b log (completed D layout u) u.w`, both `RowLayout D u.A u.perm u.air` and `∃ bits perm, Tables D u.A Record.excluded (completed D layout u) u.w (combine D reader b) bits perm` hold.
7. `transfer` (`P5/Reader.lean:78-81`): for every byte-oracle trace `t` and grouped log `l` satisfying `Lift e user Q t l` and `Clean (fun _ _ _ => False) l`, `E t` implies `win D layout order (parsed D sample reader layout valid) l`, where `parsed` requires `valid log u` together with `∃ b, Decoded D sample reader b log (completed D layout u) u.w`.

`V2.Sound.RO.Exchange.wireRestoration` (`P5/Wire.lean:75-90`) discharges `Restoration D layout (submitted D pick decode valid) pick (book D C (readPrefix ...)) C` from `C`, `valid`, and `algebra` (quantified over `Wire` instead of `Decoded`), via `Wire.decodeWire` (`P5/Wire.lean:39-69`). Inside `Wire` (`P5/Wire.lean:21-37`), nine conditions are required:

- `single`, `semantic` (`Fin 10`), and `last` (`Fin 6`): every selected absorption cell satisfies `Present l a i j` (its bytes parse to `.ask i j`, the cell appears in `l`, its predecessor chain is `Linked` in `l`, and its path length is at most `64`) and its sampled raw output yields `u.w` (or matches `u.w` at coordinate `j`).
- `trees`, `fold`, `current`, `batch`, `draws`: `recordedAt` finds the earlier `.copy`, `.theta`, `.affineBatch`, `.fold₀`, and `.fold₁` absorptions along the predecessor chain, matching `u.roots`.
- `coeffs`: `decode ((b .queries 0).bytes.drop 38) = u.messages.final`.

### 1.2 Zero-knowledge and quantitative liveness: `Privacy.privacy`, `Liveness.publication`, and `Joint.joint`

`V2.ZK.Hybrid.Lazy.joint` (`P5/Joint.lean:63-86`) combines `Liveness.publication` (`P5/Liveness.lean:75-125`), `Joint.simultaneous` (`P5/Joint.lean:37-57`), `Basis.basis` (`P5/Basis.lean:79-102`), `Basis.fresh` (`P5/Basis.lean:58-77`), and `Privacy.privacy` (`P5/Privacy.lean:56-109`). Given `e : Fin orderF ≃ F`, `k : Fin t`, `j : Fin 4 ↪ Fin t`, `setup`, `air`, `c : Honest.Computation (setup ∘ Honest.other k) air`, `h : History K radix a`, `encode`, `error`, `cert`, `pert`, budgets `Q ≤ 2^96`, `n ≤ m`, `m ≤ internal` (`151,520,064`), `a + q ≤ Q + 1`, `s`, `prover`, `shared : ∀ v, (prover v).publicView = s`, `d : ∀ v b, Wiring (prover v) b`, `failure`, and `blocks`, it proves for every `v : ValidTrace air` and `test : View → PMF Bool` that:

1. `9387089 / 10000000 < chance (uniformOfFintype (Draws t)) (fun i => guard (setup ∘ Honest.other k) i = .inr (some i))`;
2. `yes (retry (uniformOfFintype (Draws t)) (guard (setup ∘ Honest.other k)) (fun _ t => PMF.pure t.isNone) 8 []) < 1992 / 10^13`;
3. `|yes ((experiment (execute h (prover v))).bind test) - yes ((simulator h (setup ∘ Honest.other k) (uniformOfFintype (Draws t)) encode error s).bind test)| < (2 : ℝ) ^ (-130.9998 : ℝ)`.

The hypotheses embedded inside `cert`, `pert`, `prover`, `d`, and `blocks` are:

- `Certificate` (`P5/Liveness.lean:19-29`): a helper-pair structure `Helpers`, four polynomial `Screen` instances (`lines` of degree `128,520` with atom `1/(2^21 - 20)`, `trace` of degree `15,870` with atom `density / base`, `helper` of degree `47,770` with atom `accepted`, `mask` of degree `70,386` with atom `accepted`), explicit upper bounds on circle-draw rejection (`≤ 3 * (base * atom)^16 + 3 * accepted`) and scan failure (`≤ 2^-679`), and `minors` asserting that avoiding the roots of all four screens and helper singularity implies `Minors (draw i) H`.
- `Perturbation` (`P5/Joint.lean:23-35`): `(2 : F) ≠ 0`, a terminal linear functional `terminal r : V F 600 →ₗ[F] F` vanishing on `spare` (`vanish`) and taking value `1` on a non-positive vector in `selected` (`unit`), a linear map `slope`, an `offset` membership/balance condition on `c.batch`, and an `affine` decomposition `c.linear = maskPart + value e k i • slope` on passing, non-singular trials.
- `Circuit` (`P5/Session.lean:46-50`) and `Wiring` (`P5/Session.lean:59-69`): causal query-key generation (`causal`), bijection `split : Labels m U ≃ B × Labels n U`, observation map `observe : B → Z`, shared `publicView : Z → Session K S V U n q`, and for every `b : B`, `pin : Fin m → Fin n` and `field : Fin m → K → Fin U` satisfying `separate` (distinct slots yield distinct keys on injective `x`), `protects` (`field i k = x (pin i)`), `start` compatibility, `publicEntry` (every `saved` key comes from a slot whose value matches), and `hidden` (unsaved keys pin hidden indices).
- `blocks` (`P5/Joint.lean:70-72`): for every valid trace `v`, total variation distance between `(uniformOfFintype B).map (prover v).observe` and `rows (twice e radix) (supply ... failure) reserve []` is at most `tail radix = 8 * (3 / 2^256 + 29595 / 2^496)`.

### 1.3 Computable extraction: `Extract.extract_solution` and `Lookup.lookup`

- `V2.Dense.extract_solution` (`P5/Extract.lean:88-124`) assumes `Agreement D excluded T w perm R d` (`P5/Extract.lean:12-18`, six extensional equalities linking executable `good`, `left`, `right`, `down`, `move`, `check` to the mathematical objects `support`, `line.poly`, `observation`, `e ∘ b`, `perm`, and `Valid R`), `Codes D`, `RowLayout D air perm R`, and a valid `Solution D air excluded T w v`. It proves `∃ a, (V2.Dense.run d scan).1 = some a ∧ Valid R a ∧ ∀ j i, D.b (a j i) = trace D v j i`. `V2.Dense.run_cost` (`P5/Dense.lean:85-96`) proves `(V2.Dense.run d scan).2 ≤ 47617280`.
- `V2.Sound.RO.lookup` (`P5/Lookup.lean:90-105`) assumes `Clean bad l` and proves that `(descend l d bs).1 = some (read l d bs zero)` when `Opens l d bs v`, `(descend l d bs).1 = none` or matches `read`, and `(descend l d bs).2 ≤ (bs.length + 1) * l.length`.

### 1.4 Circularity check and joint satisfiability probes

None of the headline hypotheses is unsatisfiable or trivially equivalent to the conclusion on abstract models, though `transfer` in `Reader.payment`, `blocks` in `Privacy.privacy` / `Joint.joint`, and `Certificate.minors` in `Liveness.publication` each carry unverified bridge obligations for V2 (analysed in Sections 2 to 5).

To verify non-degeneracy and joint satisfiability over the concrete Aspis field tower `(M, F, G)` (`p = 2^31 - 1`, `F = F_p^5`, `G = F_p^10`), I wrote twelve probes in `docs/v2-128/lean/Referee/P5Probe.lean`:

- `f5_payment_wire_joint_probe` (`Referee/P5Probe.lean:382-596`) jointly instantiates `Reader.payment` and `Wire.wireRestoration` over `probeGeometry`, `p5Layout`, `p4Air`/`p4Relation`, and `p5Packing` with `Q = 2^96` and non-vacuous `E`.
- `f5_wire_nonvacuous` (`Referee/P5Probe.lean:624-986`) builds an explicit hash-clean log containing a 21-level binary Merkle tree and a 29-step `Linked` V2-framed absorption chain rooted at `.ask .copy 0`, proving `Clean ∧ Paths ∧ Wire ∧ Decoded` holds simultaneously.
- `zk_joint_probe` (`Referee/P5Probe.lean:2096-2114`) jointly instantiates `V2.ZK.Hybrid.Lazy.joint` over `(M, F, G)` at `Q = 2^96` with non-trivial `Certificate`, `Perturbation`, a 9-slot hidden-DAG `Circuit` (seed, retry chain, two salts, two leaves, two-child parent, and public squeeze coupled to `B` via `RawRows.blocks` with 512-bit base-trace sampling), and `p5_zk_witnesses_separated` (`Referee/P5Probe.lean:1570-1574`) confirming two distinct valid witnesses have distinct `full` offsets.
- `f6_dense_extract_probe` (`Referee/P5Probe.lean:2174-2196`) instantiates `V2.Dense.extract_solution` and `V2.Dense.run_cost` over `probeGeometry` and `p4Relation`.

All twelve probes compiled with exit `0` and axioms `[propext, Classical.choice, Quot.sound]`.

---

## 2. Audit of F8: Generalised Lazy-Sampling Session and `uniform`

### 2.1 Expressing V2's private hash schedule

Pass 5 removes the first two structural objections from Pass 4 (`REFEREE-LEAN-P4.md`, Section 3.3). `Lazy.run` (`P5/Lazy.lean:36-40`) executes a genuine cached lazy-sampling random oracle: if slot `i` produces a key `k` already present in `Cache K U` (seeded with the adversary's `a` prior queries `h.prior`), it replays the cached digest instead of aborting to an artificial `conflict` distribution; otherwise it assigns fresh word `w i` and inserts `(k, w i)`. `Conflict.sameGuard` (`P5/Conflict.lean:45-58`) proves `Fresh h g (run h g w m).1 ↔ Fresh h g w` (no collision occurs in the real lazy execution iff no collision occurs on the untouched random tape), and `Session.compare` (`P5/Session.lean:156-168`) proves the distinguishing advantage between `execute h c` and the witness-independent `simulator` is bounded by `(n^2 + m * (a + q)) / U` plus the base-distribution error (`Privacy.coupled`, `P5/Privacy.lean:17-54`).

Because `Circuit.input : Fin m → Labels m U → Option K` takes the entire label vector `w` subject only to causality (`i`'s key depends only on coordinates `< i`), a `Circuit` can express hidden-dependent hash DAGs. `P5/Tree.lean` constructs a 9-slot example (`n = 8`, `m = 9`, `P5/Tree.lean:32-101`) containing a private seed (`slot 0`), a two-step discarded retry chain (`slots 1, 2`), two indexed salts under the same seed (`slots 3, 4`), two salted leaves with possibly equal payloads (`slots 5, 6`), a two-child hidden Merkle parent (`slot 7`), and a public squeeze reading the root (`slot 8`), and proves `Wiring` (`Tree.wire`, `P5/Tree.lean:50-91`) and the coupled bound (`Tree.tree`, `P5/Tree.lean:93-101`).

Two genuine limitations remain in `Circuit` / `Wiring`:

1. **No pure-`B` oracle calls (`Wiring.protects`).** `Wiring.protects` (`P5/Session.lean:64`) requires that every slot `i` making an oracle call (`c.input i (c.split.symm (b, x)) = some k`) carries a field `field i k = x (pin i)` from `Labels n U`. As proved in `wiring_forbids_unpinned_b_query` (`Referee/P5Probe.lean:2121-2132`), if any slot `i` makes a query whose key is independent of `x` (for example, a Fiat-Shamir absorption whose input is derived solely from `b : B` rather than from `Labels n U`), then `Wiring c b` is empty. Consequently, to place V2's Fiat-Shamir chain inside `Circuit`, every chained transcript state digest must be placed in `Labels n U` (visible) and registered in `Session.saved`, rather than kept in `B`, and `n` must stay below `internal = 151,520,064`.
2. **Toy instantiation and static `(a, q)` only.** Pass 5 constructs no V2 `Circuit` or `Wiring` covering V2's actual `2^21`-leaf salted Merkle trees, 8-attempt retry loop with discarded branches, or Fiat-Shamir transcript coupling (`Tree.lean` has 9 slots). In addition, `History K U a` fixes `a` and `q` per instance; `Privacy.histories` (`P5/Privacy.lean:116-120`) and `Conflict.recorded` (`P5/Conflict.lean:96-99`) only take a mixture over a distribution of fixed-`a` histories rather than modelling an adversary that adaptively splits a total budget `Q` between pre-publication and post-publication queries.

### 2.2 Status of `uniform`

`uniform` is **partly discharged and partly relocated**.

- **Discharged part:** `Rows.uniform` (`P5/Rows.lean:112-136`) proves the exact commutation identity `rows ((uniformOfFintype F).map some) (supply pub priv encode error p g failure) reserve [] = retry p g (actual pub priv encode error) 8 []`. Here `supply` (`P5/Rows.lean:107-110`) decodes `24,576` reserved field draws via `((Balanced P).subtype.leftInverse).comp takeCoins` (consuming the first `2,658` rows for the active opening mask and discarding the rest) and returns `failure` if any of the `24,576` reserved pairs fails to decode. `RawRows.bulkLaw` (`P5/RawRows.lean:75-85`) and `RawRows.blocks` (`P5/RawRows.lean:89-98`) then decompose `B ≃ Bulk U A × X` (`Pairs U reserve × (Fin 8 → A) × X`) so that raw 512-bit field draws replace `rows (twice e U)` within `tail U`.
- **Relocated part:** Neither `Privacy.privacy` (`P5/Privacy.lean:70-72`) nor `Joint.joint` (`P5/Joint.lean:70-72`) proves that the actual V2 prover's observation map `(uniformOfFintype B).map (prover v).observe` is within `tail radix` of `rows (twice e radix) (supply ...) reserve []`. That equivalence is assumed via the `blocks` hypothesis. In particular, V2's actual base-trace sampler, legacy truncation, zero-input fixture checks, and per-attempt fresh reserve draws (which do not abort an active attempt when a later unused attempt's reserve pair rejects) are not instantiated into `blocks`.

---

## 3. Audit of F5: Byte-String RO, Domain Prefixes, `Restoration`, and Exact Arithmetic

### 3.1 Single untyped SHA-256 byte-string oracle and V2 prefixes

Pass 5 genuinely replaces Pass 4's typed grouped oracle with a single untyped byte-string random oracle `Packing.byteRun` (`P5/Packing.lean:69-75`), in which `user : User` submits arbitrary byte lists `Bytes := List UInt8` and receives 256-bit `Digest := Fin (2^256)` outputs (`Exchange.lean`, `Packing.lean`, `Causal.lean`, `Reserve.lean`, `Transport.lean`). `Exchange.law` (`P5/Exchange.lean:102-119`) proves an exact measure-preserving bijection between the byte oracle's response tape and an exchanged tape that serves pre-allocated words to causal reserved queries. `Reserve.causal` (`P5/Reserve.lean:115-133`) proves that `once (proposed e u)` is causal and uses each reserved slot at most once, and `Transport.reduction` (`P5/Transport.lean:45-67`) and `Transport.transportWin` (`P5/Transport.lean:69-85`) transport `RO.scheduled` to `byteRun`.

I checked every constant in `P5/Grammar.lean` against `docs/v2-128/V2-RECORD.md` and `bincu_gaff.py` / `r1_wire.rs` (at base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`):

- `header` (`P5/Grammar.lean:7-9`): `"UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2v2-f5h-a2t-gaff-b21-q21"` (`65` bytes) followed by `[0, 245, 7, 0, 0]` (`5` bytes, `0x00` plus little-endian `2037`), total `70` bytes; total header record length `70 + 2037 + 32 = 2139`, with `c1_root` at offset `2107`. Matches V2's wire header.
- `reseed` (`P5/Grammar.lean:10`): `"UNPROVED:V2:F5G:PRIVATE-SALTED:P3"` (`33` bytes) plus `[2]`, total `34` bytes; total reseed record length `66` with previous state at offset `34`. Matches V2's reseed record.
- `branch` (`P5/Grammar.lean:44`): `[0x52, 2] ++ octets l ++ octets r` (`66` bytes); `leaf` (`P5/Grammar.lean:46-48`): `546` bytes starting with `[0x10, 0x71]` (first commitment tree) or `194` bytes starting with `[0x10, 0xf1]` or `[0x10, 0x72]` (second and folded trees). Matches V2's Merkle domain tags and leaf byte lengths.
- `shape` (`P5/Grammar.lean:15-30`): encodes framed rows `r ∈ {0..27, 30..35, 49..55}` with `[0, (160 + r).toUInt8] ++ tag ++ le32 n` at offset `32`, `c2_root` at offset `39` (`r = 4`), `folded_root` at offset `38` (`r = 33`), and `final` coefficients at offset `38` (`r = 34`).
- `Grammar.roundtrip`, `distinct`, `separated` (`P5/Grammar.lean:90-108`) and `grammar_v2_prefixes_probe` (`Referee/P5Probe.lean:157-267`) verify that `parse` uniquely decodes every V2 prefix class without collision across branches, leaves, header, reseed, and framed transcript rows.

### 3.2 Remaining gaps in `transfer` and `Restoration`

Two substantial gaps remain in F5:

1. **Unproved `transfer` and `Reserve.once` fallback.** In `Reserve.lean`, a squeeze call `x` of length `33..35` with `x[32]? = some 1` is routed to a reserved grouped slot via `proposed` (`P5/Reserve.lean:57-68`) only when `locate` finds a prior `framed` (or `header`/`reseed`) producer matching the squeezed digest, the byte index matches `step`, and `once` sees no earlier collision on that slot. Whenever `once (proposed e u)` returns `none`, `Reserve.response` (`P5/Reserve.lean:102-112`) falls back to the unreserved raw digest `(calls i).1` (`reserve_fallback_diagnostic`, `Referee/P5Probe.lean:275-318`). `Reader.payment` (`P5/Reader.lean:78-81`) assumes `transfer`: it never proves that an accepting execution of the real V2 byte-string verifier implies `Paths`, `Wire`, and `Decoded` on every clean `Lift`, nor does it formalise the V2 verifier's byte-level transcript checks.
2. **Partial construction of `Restoration`.** `Predecessor.parseChain` (`P5/Predecessor.lean:76-92`), `Book.freeze` (`P5/Book.lean:61-101`), `Recovery.reconstruct` (`P5/Recovery.lean:62-99`), and `Wire.decodeWire` / `Wire.wireRestoration` (`P5/Wire.lean:39-90`) genuinely construct the pre-query `book` and discharge the `Restoration` registration obligations for Merkle tree openings, sampled coins, and `final` coefficients from `Wire`. However, three pieces of `Restoration` remain unconstructed:
   - `aux : Auxiliary D R₀` (`P5/Reader.lean:55`) is passed as an unconstrained parameter supplying all non-registered stage messages (including the 10 semantic rounds and 469 truth polynomials);
   - `decode : Bytes → Tail → G` is left abstract rather than instantiated with V2's little-endian `M31^10` decoder;
   - `algebra` (`P5/Reader.lean:70-77`, `P5/Wire.lean:77-82`) is still assumed verbatim: Pass 5 does not construct `RowLayout` or `Tables` for V2's payment and Poseidon2 AIR.
3. **External soundness assumptions and `Q = 2^128` vacuity.** `Codes D` (F4), `BCH25_Theorem_4_6 G` (F3), and Poseidon2 note-commitment binding remain unproved. In addition, the theorem bound `Q * (factor * readLimit) + J(Q)` counts attacker and verifier reads together and remains vacuous at `Q = 2^128` (where `J(2^128) = (3 * 2^256 + 2^128) / 2^257 = 1.5 + 2^-129 > 1`).

### 3.3 Independent exact arithmetic check for F5

I recomputed every F5 rational quantity in exact Python `fractions.Fraction` arithmetic (`p = 2^31 - 1`, `f = p^5`, `U = 2^256`, `a = ceil(U / f) / U`, `c = a / (1 - p * a)`, `L = 659 / (1000 * 2^133)`):

| Quantity | Exact / high-precision value | Pass 5 Lean proof | Independent check |
|---|---|---|---|
| `f * a - 1` | `≈ 2^-101.000012042` | `P5/Numbers.lean:40` (`rounding`) | Confirmed |
| `(f - p) * c - 1` | `≈ 2^-101.000012042` | `P5/Numbers.lean:46` (`circle_rounding`) | Confirmed |
| `(f * a)^58 - 1` | `≈ 2^-95.142031047` | `P5/Numbers.lean:52` (`factor_small`) | Confirmed (`< 2^-95`) |
| `((f - p) * c)^3 - 1` | `≈ 2^-99.415049541` | `P5/Numbers.lean:52` (`factor_small`) | Confirmed (`< 2^-95`) |
| `factor` | `max(1, (f*a)^58, ((f-p)*c)^3) = (f*a)^58` | `P5/Numbers.lean:52` | Confirmed (`factor - 1 < 2^-95`) |
| `-log2(factor * L)` | `133.601649630` | `P5/Numbers.lean:89` (`factor_read`) | Confirmed (`factor * L < R_lower ≤ R`) |
| `E(2^96) = 2^96 * factor * L + J(2^96)` | `4.794856e-12` (`2^-37.6016`) | `P5/Reader.lean:82` | Confirmed |
| `E(2^127)` | `0.385297` (`2^-1.3760`) | `P5/Reader.lean:82` | Confirmed |
| `E(2^128)` | `1.520594 > 1` (vacuous) | `P5/Reader.lean:82` | Confirmed |

Pass 5 genuinely moves the Pass 4 Python arithmetic checks (`factor - 1 < 2^-95` and `factor * readLimit < R`) into kernel-checked Lean proofs over `ℚ` in `P5/Numbers.lean`.

---

## 4. Audit of F9: Publication Probability, Exhaustion, Polynomial Screens, and Concrete Matrices

### 4.1 Independent recomputation of publication probability and exhaustion

Using exact `fractions.Fraction` arithmetic on the definitions in `P5/Rate.lean:6-44` (`density = (a * f)^10 * (c * f)^3`, `line = 128520 / (2^21 - 20)`, `trace = (15870 / p) * density`, `helper = 47770 * c`, `mask = 70386 * c`, `basis = 2 * a`, `circle = 3 * (p * a)^16 + 3 * c`, `scan = 2^-679`):

| Component | Exact value (decimal) | Role in `Rate.lean` / `Liveness.lean` |
|---|---|---|
| `density - 1` | `≈ 2^-97.299572284` (`≤ 2^-95`) | `Rate.density_bound` (`P5/Rate.lean:13-21`) |
| `line` (`128520 / (2^21 - 20)`) | `0.06128369601913471` | 99.988% of `D` |
| `trace` (`(15870 / p) * density`) | `0.00000739004463302` | 0.012% of `D` |
| `helper + mask` | `2.587060e-42` | Negligible |
| `basis` (`2 * a`) | `4.379058e-47` | Discharged by `Basis.basis` (`P5/Basis.lean:79`) |
| `circle` (`3*(p*a)^16 + 3*c`) | `6.568587e-47` | Assumed in `Certificate.circle` |
| `scan` (`2^-679`) | `3.986878e-205` | Assumed in `Certificate.scan` |
| `D = sum` | `0.06129108606376772` | `< 612911 / 10^7` (`Rate.upper`, `P5/Rate.lean:23-38`) |
| `1 - D` (single-attempt publication) | `0.93870891393623224` | `> 9387089 / 10^7` (`Liveness.publication`, `P5/Liveness.lean:75-92`) |
| `D^8` (8-retry exhaustion) | `1.991491862383884e-10` | `< (612911/10^7)^8 = 1.991495484955067e-10 < 1992 / 10^13` (`Rate.eight`, `P5/Rate.lean:40`) |

All arithmetic bounds in `P5/Rate.lean` and `P5/Liveness.lean` are verified and exact.

### 4.2 Dependence on polynomial screens and unverified concrete matrices

Pass 5 genuinely closes three abstract sub-gaps from Pass 4: `Basis.basis` (`P5/Basis.lean:79-102`) and `Basis.fresh` (`P5/Basis.lean:58-77`) discharge the `<= 2a` and `<= a` sampling bounds on `uniformOfFintype (Draws t)` instead of assuming them; `Directions.variation` (`P5/Directions.lean:32-64`) invokes `ZK/Ranks.lean`'s `Blocks.cancellations` (`P5/Directions.lean:45`); and `Joint.simultaneous` (`P5/Joint.lean:37-57`) builds `L` and `Directions` from `Perturbation`.

Three critical gaps keep F9 open for Aspis V2:

1. **Both numerical liveness bounds rest directly on `Certificate` (`P5/Liveness.lean:19-29`).** `Liveness.publication` does not compute any determinant or Schwartz-Zippel degree from V2's circuit. It takes as input four `Screen` records (`lines`, `trace`, `helper`, `mask`) with assumed degree budgets `128,520`, `15,870`, `47,770`, `70,386`, assumed `circle` and `scan` failure probabilities, and the unproved implication `Certificate.minors` asserting that avoiding those four screens' roots implies `Minors (draw i) H`.
2. **Subtle semantic caveats in `Screen.fails` and `exhaustion`.**
   - `Screen.fails` (`P5/Screen.lean:40-41`) is defined as `∃ j, s.test j (s.other j i) ≠ 0 ∧ (s.test j (s.other j i)).eval (s.coord j i) = 0`. A coordinate whose specialised polynomial vanishes identically never triggers `Screen.fails`, as confirmed in `screen_zero_poly_vacuous` (`Referee/P5Probe.lean:2138-2143`). Therefore, the non-vanishing of every leading-coefficient chain must be proved inside `Certificate.minors` (alongside the polynomial degree bounds) when instantiating V2.
   - The `< 1992 / 10^13` bound in `Liveness.publication` (`P5/Liveness.lean:77-78`) bounds only `retry ... (fun _ t => PMF.pure t.isNone) 8 []` (reaching 8 retries without hitting `.inr`), and does not count early aborts where `Honest.guard` returns `.inr none` (such as `scan = none`, proved in `exhaustion_excludes_scan_abort`, `Referee/P5Probe.lean:2149-2158`). Because `publication`'s first conjunct separately bounds `guard = .inr (some i)` by `> 0.9387089`, the early-abort probability is implicitly bounded by `D` (`< 0.0613`), not by `1.992e-10`; the theorem proves 8-attempt exhaustion `< 1.992e-10`, whereas total non-publication probability is bounded via the first conjunct unless `scan = none` is explicitly ruled out or bounded separately at `2^-679`.
3. **`Matrices.lean` is completely disconnected.** `docs/v2-128/lean/P5/Matrices.lean` explicitly defines V2's four matrix families, `traceMatrix` (`119 × 221`, `P5/Matrices.lean:104`), `helperMatrix` (`254 × 817`, `P5/Matrices.lean:109`), `maskMatrix` (`416 × 744`, `P5/Matrices.lean:114`), and `jointMatrix` (`600 × 3072`, `P5/Matrices.lean:120`), with verified filter counts (`len(active) = 64`, `count(common) = 221`, `count(inactive) = 817`, `count(selected) = 280`, `count(!selected) = 744`). However, `P5/Matrices.lean` proves zero theorems about any of these four matrices (no rank, no determinant polynomial, no degree bound, no `Certificate`, no `Perturbation`), and zero files in `docs/v2-128/lean/P5/` import `P5.Matrices`.

---

## 5. Audit of F6: Executability and the `47,617,280`-Operation Count

### 5.1 Executability

`V2.Eliminate.counted` (`P5/Eliminate.lean:135-142`), `V2.Dense.run` (`P5/Dense.lean:78-83`), `V2.Sound.RO.seek` (`P5/Lookup.lean:7-11`), and `V2.Sound.RO.descend` (`P5/Lookup.lean:45-56`) are genuinely computable Lean definitions. None of them is marked `noncomputable`. As a direct witness, `runSmallElim` and `runSmallDescend` (`Referee/P5Probe.lean:2216-2222`) compile as computable `def`s outside `noncomputable section`, and `f6_executable_eval_probe` (`Referee/P5Probe.lean:2228-2280`) proves `runSmallElim = (some (1, 2), 20)` on a concrete `2 × 2` system over `M = ZMod (2^31 - 1)` and `runSmallDescend = (some [0x10, 0x71], 6)` by `rfl` on a 2-level binary Merkle log. `Extract.extract_solution` (`P5/Extract.lean:88-124`) genuinely proves that `V2.Dense.run` recovers a valid witness whenever `Agreement`, `Codes`, `RowLayout`, and `Solution` hold, and `Lookup.lookup` (`P5/Lookup.lean:90-105`) proves `descend` matches `RO.read` on clean logs with at most `(bs.length + 1) * l.length` digest comparisons.

### 5.2 Assessment of the `47,617,280`-operation count

The `47,617,280`-operation count (`256 * (1 + 364 + 255 * 2 * 364) = 256 * 186005`) in `V2.Dense.cost` (`P5/Dense.lean:38-41`) and `V2.Dense.run_cost` (`P5/Dense.lean:85-96`) is **not** a proof of the actual operational work performed by `pivot` and `storeRows`. Four concrete defects establish this:

1. **Caller-supplied constants decoupled from matrix dimensions.** In `V2.Eliminate.counted` (`P5/Eliminate.lean:135-142`), `width` and `height` are arbitrary `ℕ` parameters passed by the caller (`364` and `256` in `V2.Dense.solve`, `P5/Dense.lean:35`), and each recursive pivot step adds the literal integer `1 + width + (height - 1) * (2 * width)` to the accumulator. As proved in `f6_counted_width_decoupled_diagnostic` (`Referee/P5Probe.lean:2289-2293`), calling `V2.Eliminate.counted id 0 0 A V2.Dense.order` on a full `256 × 364` matrix executes the exact same 256-pivot elimination while reporting cost `≤ 256`.
2. **Unmaterialised pivot-row closure.** In `V2.Eliminate.pivot` (`P5/Eliminate.lean:31-34`), `let u := (A k (.inl i))⁻¹ • A k` defines a function closure `u : Row I J K`, not a cached vector. When `storeRows` (`P5/Dense.lean:19-25`) materialises each row `r ≠ i` by evaluating `B r c - B r (.inl i) * u c` across all `364` columns `c`, it recomputes `(A k (.inl i))⁻¹` and `u c` at every `(r, c)` entry unless an external compiler lifts and memoises `u` across both loops. The `1 + 364 + 255 * 2 * 364` formula assumes one inversion and one normalised-row materialisation per pivot, which does not match the unmemoised Lean term.
3. **Omitted cost components.** `V2.Dense.run_cost` counts only the formal `counted` accumulator inside `solve`. It does not charge for pivot search (`(i :: is).find?` zero checks), scanning `2^21` fibres in `scan.order.filter d.good` (`P5/Dense.lean:79`), evaluating the `256 × 256` Vandermonde/line matrix `d.left` and `256 × 108` right-hand side `d.right`, running `d.down` / `d.move` / `d.check`, or executing `Lookup.descend` across the oracle log.
4. **Unwired extractor and uninstantiated `Agreement`.** `V2.Dense.run` and `V2.Sound.RO.descend` are neither composed into a single end-to-end extractor nor wired into `RO.win` (`P4/Transform.lean` still calls noncomputable `IOP.extract` and `RO.read`). None of the six concrete V2 executable functions in `Agreement` (`P5/Extract.lean:12-18`) is implemented in Lean.

---

## 6. Before-and-After Comparison for Each Claimed Discharge

| Finding | Before (Pass 4) | After (Pass 5) | Assessment |
|---|---|---|---|
| **F8** (`P5/Lazy.lean`, `Session.lean`, `Conflict.lean`, `Rows.lean`, `RawRows.lean`, `Privacy.lean`, `Tree.lean`, `Joint.lean`) | `Hybrid.Session` assumed independent labels, forbade hidden-dependent keys (`suffix`/`value` took only `Visible`), aborted to a shared `conflict` on collisions, treated `tail U` as unused slack, and assumed `uniform` verbatim. | `execute` runs a cached lazy-sampling RO over a causal `Circuit`/`Wiring` DAG (`Conflict.sameGuard`, `Session.compare`, `Privacy.coupled`), `Tree.lean` demonstrates a 9-slot hidden-seed/retry/two-salt/two-child-parent/squeeze DAG, `Rows.uniform` proves uniform-row commutation for `supply`, and `RawRows.blocks` bridges raw 512-bit draws within `tail U`. | **Genuine strengthening of the inner hybrid model; partial closure of F8.** `uniform` is discharged for `supply` but relocated into the uninstantiated `blocks` hypothesis for the real prover; `Wiring.protects` bars unpinned `B`-only calls; no full V2 circuit or adaptive `(a, q)` split is constructed. |
| **F5** (`P5/Exchange.lean` .. `Wire.lean`, `Numbers.lean`) | `RO.scheduled` used a typed multi-output grouped oracle, assumed `Restoration` wholesale, and checked `factor - 1 < 2^-95` and `factor * readLimit < R` only in Python (`bounds.py`). | `Reader.payment` operates on a single untyped 256-bit byte-string oracle (`Packing.byteRun`), `Grammar.lean` formalises V2's exact domain prefixes and row shapes, `Numbers.lean` proves `factor - 1 < 2^-95` and `factor * readLimit < R` in Lean, and `Predecessor`/`Book`/`Recovery`/`Wire` construct `book` and `Restoration` for tree/coin/final-coeff registration from `Wire`. | **Genuine strengthening on byte-RO transport, V2 prefix grammar, Lean numerics, and partial `book` construction; partial closure of F5.** `Reader.payment` still assumes `transfer` (and `Reserve.once` falls back on unmatched queries), `aux`/`decode`/`algebra` (`RowLayout`, `Tables`) remain unconstructed, and `Codes`, `BCH25`, Poseidon2 binding, and `Q = 2^128` vacuity remain open. |
| **F9** (`P5/Rate.lean`, `Screen.lean`, `Liveness.lean`, `Basis.lean`, `Directions.lean`, `Matrices.lean`, `Joint.lean`) | `Honest.privacy` / `Publication.from_minors` assumed `basis`, `fresh`, `L`, `dirs`, and `Minors` with only qualitative `∃ a ∈ p.support, ready` (allowing publication probability `≈ 2^-155`), and never invoked `Blocks.cancellations`. | `Basis.basis`/`fresh` prove `≤ 2a` and `≤ a` on `uniformOfFintype (Draws t)`; `Directions.variation` invokes `Blocks.cancellations` (`Joint.simultaneous`); `Liveness.publication` proves `chance (publish) > 0.9387089` and 8-retry exhaustion `< 1.992e-10` from `Certificate`; `Matrices.lean` defines V2's 4 concrete matrices. | **Genuine weakening on `basis`/`fresh`, `Blocks.cancellations` wiring, and abstract liveness arithmetic; partial closure of F9.** Quantitative liveness rests on uninstantiated `Certificate` polynomial screens and `minors`, `Screen.fails` ignores identically zero specialised polynomials, exhaustion excludes `scan = none` aborts, and `Matrices.lean` has zero proofs and zero importers. |
| **F6** (`P5/Eliminate.lean`, `Dense.lean`, `Extract.lean`, `Lookup.lean`) | `IOP.extract` and `RO.read` were noncomputable with no explicit algorithm and no complexity bound. | Computable `V2.Eliminate.counted`, `V2.Dense.run`, `V2.Sound.RO.seek`, and `V2.Sound.RO.descend`, with correctness proofs `Extract.extract_solution` and `Lookup.lookup` and a `47,617,280` bound in `V2.Dense.run_cost`. | **Different (new) standalone computable modules; partial closure of F6.** Algorithms are genuinely computable and mathematically correct, but the `47,617,280` counter is a caller-supplied per-pivot constant decoupled from `pivot`/`storeRows` and omitting fibre search, assembly, and Merkle lookup; `run` and `descend` are not composed, wired into `RO.win`, or instantiated with V2's `Agreement` functions. |

---

## 7. Classified Findings and Verdict

### 7.1 Findings summary

| ID | Classification | Scope | Citation | Finding |
|---|---|---|---|---|
| P5-F8a | **NOT AN ISSUE** | F8 (Cached lazy RO, hidden DAGs, `Rows.uniform`, `RawRows.blocks`) | `P5/Lazy.lean:36-49`, `P5/Session.lean:46-168`, `P5/Conflict.lean:45-58`, `P5/Rows.lean:107-136`, `P5/RawRows.lean:75-98`, `P5/Tree.lean:32-101` | Cached lazy-sampling execution (`execute`), `Conflict.sameGuard`, hidden-dependent DAG support (demonstrated on a 9-slot salted-tree and retry-chain circuit), `Rows.uniform` for `supply`, and `RawRows.blocks` are sound and jointly satisfiable (`Referee/P5Probe.lean:2096-2114`). |
| P5-F8b | **CONFIRMED** | F8 (Relocated `uniform`, `Wiring.protects`, missing V2 circuit) | `P5/Session.lean:64`, `P5/Privacy.lean:70-72, 116-120`, `P5/Joint.lean:70-72`, `Referee/P5Probe.lean:2121-2132` | `uniform` is relocated into the uninstantiated `blocks` hypothesis for the real V2 prover (leaving base-trace, legacy, truncation, and per-attempt reserve draws unmodelled); `Wiring.protects` bars any pure-`B` oracle call; no full V2 `Circuit`/`Wiring` or adaptive `(a, q)` split exists. |
| P5-F5a | **NOT AN ISSUE** | F5 (Byte-string RO transport, V2 prefix grammar, Lean numerics, partial `book`) | `P5/Exchange.lean:102-119`, `P5/Packing.lean:69-94`, `P5/Grammar.lean:7-108`, `P5/Reserve.lean:115-133`, `P5/Transport.lean:45-85`, `P5/Predecessor.lean:76-92`, `P5/Book.lean:61-101`, `P5/Numbers.lean:52-112`, `Referee/P5Probe.lean:157-267, 382-986` | Untyped 256-bit byte-RO tape exchange, exact V2 domain prefixes and row shapes, `factor - 1 < 2^-95` and `factor * readLimit < R` in Lean over `ℚ`, and pre-query `book` construction for tree/coin/final-coeff registration from `Wire` are sound, non-vacuous, and independently verified. |
| P5-F5b | **CONFIRMED** | F5 (Unproved `transfer`, partial `Restoration`, external axioms, `Q = 2^128` vacuity) | `P5/Reserve.lean:57-112`, `P5/Reader.lean:55-88`, `P5/Wire.lean:75-90`, `Referee/P5Probe.lean:275-318` | `Reader.payment` still assumes `transfer` from accepting byte-oracle traces to `Paths` and `Wire` on clean lifts (and `Reserve.once` falls back on unmatched queries); `aux`, `decode`, and `algebra` (`RowLayout`, `Tables`) remain unconstructed; `Codes D`, `BCH25_Theorem_4_6 G`, Poseidon2 binding, and `E(2^128) = 1.5206 > 1` remain open. |
| P5-F9a | **NOT AN ISSUE** | F9 (`Basis`, `Directions`, abstract liveness arithmetic) | `P5/Basis.lean:58-102`, `P5/Directions.lean:32-78`, `P5/Rate.lean:6-44`, `P5/Liveness.lean:75-125`, `P5/Joint.lean:37-57` | `Basis.basis`/`fresh` discharge `≤ 2a` and `≤ a` on `uniformOfFintype (Draws t)`; `Directions.variation` invokes `Blocks.cancellations`; exact rational arithmetic for `1 - D > 0.9387089` and `D^8 < 1.992e-10` is verified inside Lean. |
| P5-F9b | **CONFIRMED** | F9 (`Certificate` screens assumed, `Matrices.lean` disconnected, zero-poly and scan-abort caveats) | `P5/Screen.lean:40-41`, `P5/Liveness.lean:19-29, 75-125`, `P5/Matrices.lean:104-131`, `Referee/P5Probe.lean:2138-2158` | Both numerical liveness bounds rest on uninstantiated `Certificate` screens and `minors`; `Screen.fails` ignores identically zero specialised polynomials; `1992/10^13` bounds 8-retry exhaustion only (excluding `scan = none` aborts); `Matrices.lean` defines V2's 4 matrices with zero proofs and is imported nowhere. |
| P5-F6a | **NOT AN ISSUE** | F6 (Executability and mathematical correctness of `Dense.run` and `Lookup.descend`) | `P5/Eliminate.lean:135-179`, `P5/Dense.lean:19-96`, `P5/Extract.lean:88-124`, `P5/Lookup.lean:7-105`, `Referee/P5Probe.lean:2174-2280` | `Eliminate.counted`, `Dense.run`, `seek`, and `descend` compile as computable functions without `noncomputable`, evaluate accurately on concrete inputs over `M` and `Digest`, and satisfy `Extract.extract_solution` and `Lookup.lookup`. |
| P5-F6b | **CONFIRMED** | F6 (Decoupled `47,617,280` counter, unmaterialised closure, omitted costs, unwired extractor) | `P5/Eliminate.lean:31-34, 135-142`, `P5/Dense.lean:19-41, 78-96`, `P5/Extract.lean:12-18`, `Referee/P5Probe.lean:2289-2293` | `47,617,280` is a caller-supplied per-pivot constant decoupled from actual matrix dimensions and operational work (`counted id 0 0` reports `≤ 256` on a `256 × 364` matrix); `pivot` leaves `u` unmaterialised across `storeRows`; pivot search, `2^21`-fibre filtering, assembly, `check`, and Merkle lookup are uncounted; `run` and `descend` are not wired into `RO.win` and V2's `Agreement` functions are absent. |

### 7.2 Verdict

**Now proved (kernel-checked under `[propext, Classical.choice, Quot.sound]`):**

1. **Byte-string RO transport and Lean soundness numerics (`P5/Reader.lean`, `P5/Wire.lean`, `P5/Numbers.lean`):** For an adaptive `Q`-query byte-string random-oracle adversary (`byteRun`), conditional on `Codes D`, `BCH25_Theorem_4_6 G`, `algebra`, and `transfer`, the probability of `E` is at most `Q * (factor * readLimit) + J(Q)`, with `factor - 1 < 2^-95` and `factor * readLimit < R` proved in Lean over `ℚ`, V2's exact byte prefixes parsed unambiguously in `Grammar.lean`, and the pre-query `book` constructed for Merkle/coin/final-coefficient registration from `Wire`.
2. **Cached lazy-sampling ZK hybrid, `Rows.uniform`, and conditional quantitative liveness (`P5/Joint.lean`, `P5/Liveness.lean`, `P5/Basis.lean`, `P5/Directions.lean`, `P5/Rows.lean`, `P5/RawRows.lean`):** For a causal `Circuit` with `Wiring`, `m ≤ 151,520,064`, `Q ≤ 2^96`, `a + q ≤ Q + 1`, conditional on `Certificate`, `Perturbation`, and `blocks`, single-attempt publication probability exceeds `0.9387089`, 8-retry exhaustion probability is below `1.992e-10`, and distinguishing advantage between `execute` and the witness-independent simulator is below `2^-130.9998`, with `Basis.basis`/`fresh` and `Blocks.cancellations` discharged.
3. **Standalone computable dense elimination and Merkle log descent (`P5/Extract.lean`, `P5/Lookup.lean`):** Computable `V2.Dense.run` recovers a valid witness from `Solution` under `Agreement`, `Codes`, and `RowLayout`, and computable `V2.Sound.RO.descend` matches `RO.read` on clean logs in at most `(bs.length + 1) * l.length` digest comparisons.

**Still remaining before >128-bit classical security for Aspis V2 is established:**

1. **F5 residual:** Formalise V2's byte-level verifier execution and prove `transfer` (showing accepting byte-oracle traces yield `Paths`, `Wire`, and matched `Reserve.once` squeezes on clean lifts), construct `aux`, `decode`, `RowLayout`, and `Tables` for V2's payment and Poseidon2 AIR, instantiate `Codes D`, resolve `BCH25_Theorem_4_6 G`, add Poseidon2 note-commitment binding, and tighten the `Q = 2^128` bound (currently vacuous at `1.5206 > 1`).
2. **F8 residual:** Construct a full V2 `Circuit` and `Wiring` covering all 8 attempts, `2^21`-leaf salted Merkle trees, and Fiat-Shamir transcript coupling, prove `blocks` for V2's actual base-trace, legacy, truncation, and per-attempt reserve samplers, and model adaptive `(a, q)` query splitting.
3. **F9 residual:** Prove `Certificate` (degree bounds, non-vanishing leading-coefficient chains, and `minors`, plus `circle`/`scan` failure bounds) and `Perturbation` for the concrete V2 matrices defined in `P5/Matrices.lean`.
4. **F6 residual:** Implement V2's six `Agreement` functions, compose `Dense.run` and `Lookup.descend` into `RO.win`, materialise the pivot row cleanly, and prove an operational complexity bound covering all steps (pivot search, row updates, `2^21`-fibre filtering, assembly, checking, and Merkle lookup).
5. **Source-to-model refinement:** Connect the Lean verifier and prover models to the compiled Rust / SBF v3 implementation.

---

## 8. Independent Compilation Receipts

All files were compiled sequentially, one file at a time, from base revision `83434350755fe622186f2ef433d2d807a602d0c3` on arm64 Darwin under Lean 4.32.0 with `/usr/bin/time -l lake env lean -M6144 -j1` against the prepared `AspisFormal` Mathlib cache. No package build was run. Source integrity checks passed before compilation: `python3 -B docs/v2-128/lean/Sound/quintic_certificate.py --check` exited `0`; `shasum -a 256 -c docs/v2-128/lean/P4.sha256` passed `19/19`; `shasum -a 256 -c docs/v2-128/lean/P5.sha256` passed `31/31` (`P5.sha256` SHA-256: `a04c4af7c6de8e56f5856ddc6d3fca2320d69edb08d1443d41bdd0c6d735d6b0`); and `grep` confirmed zero occurrences of `sorry`, `axiom`, `native_decide`, `unsafe`, or `implemented_by` in `docs/v2-128/lean/P5/*.lean` and `docs/v2-128/lean/Referee/P5Probe.lean`.

- **Prerequisite modules (56 files across `docs/v2-128/lean/ZK/`, `Sound/`, and `P4/`, plus `Sound/FreshCampaign.lean`, `P4/Publication.lean`, `Referee/SoundGeometry.lean`, and `Referee/P4Probe.lean`):** all exited `0`, `0` swaps, summed wall `145.32 s` for the 56 direct P5 prerequisites (peak RSS `2,791,964,672` bytes / `2.60 GiB`), all `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.
- **Pass 5 modules (`docs/v2-128/lean/P5/*.lean`, 31 files; summed wall `77.98 s`, peak RSS `3,044,556,800` bytes / `2.84 GiB`, `0` swaps, all `115/115` `#print axioms` checks strictly within `[propext, Classical.choice, Quot.sound]`: `110` `[propext, Classical.choice, Quot.sound]`, `4` `[propext, Quot.sound]`, `1` `[propext]`):**

| Target | Exit | Wall (s) | Peak RSS (bytes) | Swaps | `#print axioms` checks |
|---|---:|---:|---:|---:|---:|
| `docs/v2-128/lean/P5/Exchange.lean` | 0 | 3.61 | 2,775,449,600 | 0 | 5 |
| `docs/v2-128/lean/P5/Packing.lean` | 0 | 2.30 | 2,773,090,304 | 0 | 2 |
| `docs/v2-128/lean/P5/Eliminate.lean` | 0 | 2.18 | 1,643,413,504 | 0 | 7 |
| `docs/v2-128/lean/P5/Audit.lean` | 0 | 2.10 | 2,705,539,072 | 0 | 2 |
| `docs/v2-128/lean/P5/Numbers.lean` | 0 | 2.81 | 2,788,950,016 | 0 | 7 |
| `docs/v2-128/lean/P5/Rate.lean` | 0 | 2.43 | 2,778,546,176 | 0 | 3 |
| `docs/v2-128/lean/P5/Screen.lean` | 0 | 2.76 | 3,026,632,704 | 0 | 3 |
| `docs/v2-128/lean/P5/Liveness.lean` | 0 | 2.89 | 3,044,556,800 | 0 | 2 |
| `docs/v2-128/lean/P5/Rows.lean` | 0 | 2.51 | 2,676,850,688 | 0 | 7 |
| `docs/v2-128/lean/P5/Lazy.lean` | 0 | 2.30 | 2,669,740,032 | 0 | 1 |
| `docs/v2-128/lean/P5/Session.lean` | 0 | 2.93 | 2,694,545,408 | 0 | 3 |
| `docs/v2-128/lean/P5/Privacy.lean` | 0 | 2.59 | 2,676,473,856 | 0 | 5 |
| `docs/v2-128/lean/P5/Basis.lean` | 0 | 2.53 | 3,023,732,736 | 0 | 5 |
| `docs/v2-128/lean/P5/Causal.lean` | 0 | 2.42 | 2,775,252,992 | 0 | 4 |
| `docs/v2-128/lean/P5/Grammar.lean` | 0 | 2.62 | 2,774,990,848 | 0 | 3 |
| `docs/v2-128/lean/P5/Reserve.lean` | 0 | 2.30 | 2,776,645,632 | 0 | 5 |
| `docs/v2-128/lean/P5/Transport.lean` | 0 | 2.63 | 2,780,004,352 | 0 | 3 |
| `docs/v2-128/lean/P5/Predecessor.lean` | 0 | 2.29 | 2,776,317,952 | 0 | 3 |
| `docs/v2-128/lean/P5/Book.lean` | 0 | 2.61 | 2,787,786,752 | 0 | 2 |
| `docs/v2-128/lean/P5/Conflict.lean` | 0 | 2.28 | 2,679,652,352 | 0 | 6 |
| `docs/v2-128/lean/P5/Dense.lean` | 0 | 2.14 | 2,082,799,616 | 0 | 6 |
| `docs/v2-128/lean/P5/Directions.lean` | 0 | 2.65 | 2,677,325,824 | 0 | 3 |
| `docs/v2-128/lean/P5/Extract.lean` | 0 | 2.14 | 2,040,004,608 | 0 | 5 |
| `docs/v2-128/lean/P5/Joint.lean` | 0 | 2.89 | 3,032,285,184 | 0 | 2 |
| `docs/v2-128/lean/P5/Lookup.lean` | 0 | 1.88 | 1,802,190,848 | 0 | 5 |
| `docs/v2-128/lean/P5/Matrices.lean` | 0 | 2.59 | 3,018,244,096 | 0 | 4 |
| `docs/v2-128/lean/P5/RawRows.lean` | 0 | 2.36 | 2,678,374,400 | 0 | 5 |
| `docs/v2-128/lean/P5/Recovery.lean` | 0 | 2.48 | 2,783,313,920 | 0 | 2 |
| `docs/v2-128/lean/P5/Reader.lean` | 0 | 2.33 | 2,774,302,720 | 0 | 1 |
| `docs/v2-128/lean/P5/Tree.lean` | 0 | 2.94 | 2,708,373,504 | 0 | 2 |
| `docs/v2-128/lean/P5/Wire.lean` | 0 | 2.49 | 2,781,691,904 | 0 | 2 |

- **New referee probe file:**

| Target | Exit | Wall (s) | Peak RSS (bytes) | Swaps | `#print axioms` (12 theorems) | SHA-256 |
|---|---:|---:|---:|---:|---|---|
| `docs/v2-128/lean/Referee/P5Probe.lean` | 0 | 20.61 | 3,535,749,120 | 0 | `[propext, Classical.choice, Quot.sound]` | `8e04eb32e81222bd0e76f78246c83e31dad88171c2790c75b8e8684bb65145ff` |
