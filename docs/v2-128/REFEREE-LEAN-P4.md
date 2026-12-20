# Referee report on the Pass 4 Lean 4 models

This report audits Pass 4 (`docs/v2-128/lean/P4/`, 18 Lean 4 files and `bounds.py`, summarised in `docs/v2-128/LEAN-P4.md`) against the predecessor findings F5, F8, F9, and F11 in `docs/v2-128/REFEREE-LEAN.md`, the paper derivations in `docs/v2-128/PROOF128.md` and `docs/v2-128/ZK128.md`, and `AGENTS.md` section 3. Every file in `docs/v2-128/lean/P4/` and its 40 dependencies was compiled independently one file at a time from revision `738677259347d45607624eb72e6d999cec9577ca` under Lean 4 / Mathlib v4.32.0 with `-j1 -M6144`, alongside a new referee probe file `docs/v2-128/lean/Referee/P4Probe.lean`. All rational bounds were recomputed independently in exact arithmetic.

Target not yet established. Pass 4 genuinely closes F11, strengthens the interactive random-oracle and privacy models inside Lean, and removes the always-rejecting guard degeneracy in F9, while leaving substantive obligations open in F5, F8, and F9 before more than 128 bits of classical security without grinding can be claimed for the implemented Aspis V2 protocol.

Throughout this report we separate proved statements (verified by the Lean kernel under `[propext, Classical.choice, Quot.sound]`), measured quantities (independent compilation timings, peak RSS, zero swaps, SHA-256 digests, and exact rational evaluations), and external or unformalised obligations (published theorems taken as hypotheses, numerical bounds checked only in Python, and bridges between abstract Lean models and the byte-level SHA-256 protocol and Rust implementation).

---

## 1. Full headline statements, hidden hypotheses, and satisfiability probes

### 1.1 Exact registered soundness (`P4/Exact.lean:27-37`)

```lean
theorem V2.Sound.Concrete.exact_registered
    (D : Geometry M F G) (A : Air F G)
    (s : Strategy (Game D Record.excluded)) (P : Prover D Record.excluded)
    (scan : Scan) (perm : IOP.Row ≃ IOP.Row) (air : Relation M F) {bits layout}
    (C : Codes D) (rows : RowLayout D A perm air)
    (tables : ∀ r, Tables D A Record.excluded (run D Record.excluded P r) r s bits layout)
    (bch : BCH25_Theorem_4_6 G) :
    prob (event fun r : Coins D Record.excluded =>
      Unexplained D A Record.excluded (run D Record.excluded P r) r scan perm air) ≤ R ∧
    R < unit133
```

The scoped instances in `P4/Exact.lean:8-22` supply `Fact (Irreducible (quadratic F))`, `Fintype F`, `Fintype G`, and `Nonempty (Outside Record.excluded)` from the proved field tower (`card_f`, `field_tower`, `Record.excluded_size`). The remaining hypotheses inside structures are `Codes D` (three coding layers and invertible 4-to-1 fibre transforms), `RowLayout D A perm air` (agreement of the 31 lifted AIR lanes and 133 copy links with `air`), `Tables` (bounded-degree polynomial discrepancy tables in `s` across `FinalTests`, `parity`, `values`, `kappa`, `first`, `second`, `EndpointLaw`, `SemanticTests`, and `CopyTests`), and `BCH25_Theorem_4_6 G` (mutual correlated agreement in `Sound/Query.lean:70-73`). None of these hypotheses implies the conclusion directly.

**Joint satisfiability probe.** In `docs/v2-128/lean/Referee/P4Probe.lean:868-878`, `exact_registered_probe` instantiates `exact_registered` over `(M, F, G)` with `probeGeometry` and `probeCodes` (from `Referee/SoundGeometry.lean`), a concrete unsatisfiable relation `p4Relation`, matching `p4Air` and `p4RowLayout`, and `p4Tables P` for every adaptive prover `P`. Combining `exact_registered` with `Guarantee.no_witness` bounds raw acceptance probability by `R < 2⁻¹³³` for every adaptive prover `P`.

### 1.2 Grouped random-oracle soundness (`P4/Transform.lean:68-96`, `P4/Schedule.lean:147-160`)

The generic transform (`P4/Transform.lean:68-75`), exact-draw transform (`P4/Transform.lean:77-86`), biased transform (`P4/Transform.lean:89-96`), and V2 scheduled transform (`P4/Schedule.lean:147-160`) share the same event and restoration interface. The V2 headline theorem is:

```lean
theorem V2.Sound.RO.scheduled
    (e : Fin orderF ≃ F) (D : IOP.Geometry M F G) {P : Type}
    (layout : Layout M F G P) (order : IOP.Scan)
    (submit : Log P (Raw (v2 e)) → Submission D P (Raw (v2 e)) → Prop)
    (book : Book (Game D Record.excluded) P (Raw (v2 e)))
    (decode : Packing (v2 e) (Game D Record.excluded))
    (C : IOP.Codes D)
    (restore : Restoration D layout submit (grouped (v2 e) (Game D Record.excluded) decode) book C)
    (bch : BCH25_Theorem_4_6 G)
    (policy : Policy P (Raw (v2 e))) (Q : ℕ) :
    prob (event fun w => win D layout order submit (run policy Q [] w)) ≤
      Q * (factor * readLimit) + J Q
```

Unfolding every structure and typeclass hidden in the signature gives the complete hypothesis set.

1. `Layout M F G P` (`P4/Paths.lean:12-22`) specifies a default payload `zero : P`, leaf decoders `c1`, `c2`, `fold`, injective path maps `path : Line₁ → List Bool` of length 21, and injective `foldedPath : Line₂ → List Bool` of length 21. In V2 the folded tree has depth 21 with active indices in the low quarter (`PROOF128.md:143`, `V2-RECORD.md:79`), so length 21 matches the design of record.
2. `Packing (v2 e) S` (`P4/Schedule.lean:37`) supplies bijections from each stream's output tuple `(Fin (v2 e i).count → (v2 e i).Y)` to `(S i).coins`; `Schedule.encodable` (`P4/Schedule.lean:105-111`) proves `Nonempty (Packing (v2 e) S)` from `card_f` and `field_tower.2`.
3. `Book S P X := Log P X → Key P → ∀ i, (S i).message` (`P4/Draw.lean:29`) assigns discrepancy tables deterministically from the prior log `pre` and query key `k` before the oracle answers `k`.
4. `Submission D P X` (`P4/Transform.lean:15-22`) packages `(A, air, perm, w, roots, leaves, messages)`. Because `A`, `air`, and `perm` live inside `Submission`, the public statement and AIR may vary adaptively across submissions.
5. `Paths D m w layout roots leaves l` (`P4/Paths.lean:68-75`) requires that `roots.first`, `roots.second`, and `roots.folded` are absorbed at `.copy`, `.theta`, and `.fold₁` respectively (`At l r.pre (.ask i 0 r.payload r.state r.digest) r.answer`), and that all 21 sampled query indices open in `l` to `leaves.first`, `leaves.second`, and `leaves.folded`.
6. `Restoration D layout submit sample book C` (`P4/Transform.lean:39-44`, unfolding `Registered` in `P4/Restoration.lean:77-80` and `Restored` in `P4/Restoration.lean:32-44`) requires that whenever `submit l u`, `Paths ... l`, and hash-only cleanliness `Clean (fun _ _ _ => False) l` hold, two properties follow: `RowLayout D u.A u.perm u.air` holds, and there exist `(prover, p, bits, layout')` such that the log-completed transcript `fill layout u.messages (complete layout u.roots)` equals `IOP.run D m prover u.w`, satisfies `Tables`, and satisfies `Restored` for `register D m C prover p`. Specifically, `Restored` requires every non-sumcheck stage `i` to have a logged `.ask i 0` call whose sampled coin equals `u.w i` and whose `book pre k i` equals `play S s i u.w`, every semantic round `j : Fin 10` to have a logged `.ask .masked j.val` call whose `j`-th coin coordinate, round polynomial, and 469 truth polynomials agree at `prefixAt j`, and every final round `j : Fin 6` to have a logged `.ask .finalRounds j.val` call whose `j`-th coordinate and discrepancy polynomial agree at `prefixAt j`.
7. `Codes D` and `BCH25_Theorem_4_6 G` remain as in Pass 3.

**Is `Restoration` circular or unsatisfiable?** `Restoration` is neither circular nor unsatisfiable. Its assumption is purely hash-cleanliness `Clean (fun _ _ _ => False) l` (no `fault` cleanliness and no `Accept`), and `book` is fixed before `policy` and cannot inspect any oracle answer `a`. Thus `Restoration` does not assume soundness or `¬ win`. Because Pass 4 shipped no satisfiability example for `RO.scheduled`, we constructed a full non-degenerate probe over `(M, F, G)` in `docs/v2-128/lean/Referee/P4Probe.lean:880-1560`. We defined a concrete `ProbePayload`, `probeLayout`, `probeSubmit`, and deterministic pre-query `probeBook` that reads Merkle leaves from `pre` via `RO.read` and fixes multi-round sumcheck polynomials from the committed prefix; proved `probeRestoration`; instantiated `RO.scheduled` (`ro_scheduled_probe`, `P4Probe.lean:1155-1161`); proved that `win` reduces to authenticated acceptance on `p4Relation` (`ro_scheduled_accept_bound`, `P4Probe.lean:1166-1180`); and explicitly constructed a hash-clean log `l` (with 21-level binary Merkle paths and all 29 `.ask` entries) and submission `u` satisfying `Clean (fun _ _ _ => False) l ∧ probeSubmit l u ∧ Paths ... l` (`ro_submit_nonvacuous`, `P4Probe.lean:1473-1560`).

### 1.3 Honest prover, independent-label hybrid, and minors (`P4/Honest.lean:84-129`, `P4/Hybrid.lean:18-105`, `P4/Composition.lean:55-109`, `P4/Minors.lean:13-80`, `P4/Publication.lean:21-44`)

Pass 4 introduces three nested zero-knowledge headline theorems: `V2.ZK.Honest.privacy` (`P4/Honest.lean:84-104`), `V2.ZK.Hybrid.joint` (`P4/Composition.lean:55-73`), and `V2.ZK.Hybrid.from_minors` (`P4/Publication.lean:21-40`). The strongest composed statement is `from_minors`:

```lean
theorem V2.ZK.Hybrid.from_minors
    (s : V₀ → Session U n a q P State View)
    (draw : A → Honest.Tape M F m) (air : Relation M F) (c : Computation draw air)
    (p : PMF A) (other : A → E) (eta : A → F) (fail : A → Prop)
    (encode : List Reason → A → Decode M F V₀) (error : List Reason → Bool → PMF V₀)
    {G : Type} [Field G] [Algebra F G] [FiniteDimensional F G] {f Q : ℕ} [NeZero f]
    (hu : (U : ℝ) = 2^256) (hf : (f : ℝ) = ((2 : ℝ)^31 - 1)^5) (hq : Q ≤ 2^96)
    (hn : n ≤ internal) (budget : a + q ≤ Q + 1) (decode : Fin f ≃ F)
    (i : A) (hi : i ∈ p.support) (r : Minors (draw i) G)
    (basis : avg p (fun i => if fail i then 1 else 0) ≤ 2 * atom U f)
    (fresh : ∀ g : E → F, avg p (fun i => if g (other i) = eta i then 1 else 0) ≤ atom U f)
    (L : ValidTrace air → V M 8250 → E → Module.End F (V F 270))
    (dirs : ∀ v x i, (draw i).ready → ¬ fail i →
      Directions draw air c v i x (eta i) (L v x (other i)))
    (finish : ValidTrace air → List (Option F) → PMF V₀)
    (uniform : ∀ v, rows ((uniformOfFintype F).map some) (finish v) (8 * 3072) [] =
      retry p (Honest.guard draw) (actual (publicData draw) (data draw air c v) encode error) 8 [])
    (v : ValidTrace air) (test : View → PMF Bool) :
    Honest.guard draw i = .inr (some i) ∧
    let real := (rows (twice decode U) (finish v) (8 * 3072) []).bind
      (fun z => experiment (full (s z)))
    let sim := (retry p (Honest.guard draw) (simulated (publicData draw) encode error) 8 []).bind
      (fun z => experiment (programmed (s z)))
    |yes (real.bind test) - yes (sim.bind test)| < (2 : ℝ) ^ (-130.9998 : ℝ)
```

Unfolding every structure in the signature exposes five bundled hypothesis families:

1. `Honest.Tape M F m` (`P4/Honest.lean:16-22`) holds `circle : Option (Fin 3 ↪ Outside m)`, `scan : Option Sample`, `full : Witness M →ₗ Base M`, `free : V M 8250 →ₗ Witness M`, `joint : Blocks F`, and `balance : V F 600 →ₗ V F 3`. `Tape.ready` requires `circle ≠ none`, `scan ≠ none`, `finrank M (range (full.comp free)) = finrank M (range full)`, and `joint.Pass`.
2. `Computation draw air` (`P4/Honest.lean:52-56`) provides the witness-dependent `batch`, `linear`, and `constant` maps, while `Honest.data` fixes `offset := (draw a).full v.val`.
3. `Directions draw air c v a x z L` (`P4/Honest.lean:69-74`) assumes `c.batch v a x ∈ range joint.whole`, `balance (c.batch v a x) = 0`, and existence of `D : V F 270 →ₗ balanced` satisfying `∀ u, openings (D u) = 0` and `(c.linear v a x).comp D = z • L + id`.
4. `Minors t G` (`P4/Minors.lean:13-41`) is a 28-field structure assuming `finrank F G = 2`, non-none `circle` and `scan`, 27 maps `A i : V M 221 →ₗ V M 119` of rank 119 lifting into `range t.pub.trace`, `H : V G 817 →ₗ V G 254` of rank 209 inside `allowed` of dimension at most 209, `D : V F 744 →ₗ V F 416` of rank 319 and `allD : V F 1024 →ₗ V F 416` of rank at most 320 separated by `T`, projection `W` onto `V F 91`, an injective `F`-linear map `embed : allowed × V F 91 →ₗ V F 600` lifting into `range t.joint.spare`, a functional `total` separating `spare` from `random`, and `finrank F (range t.joint.whole) ≤ 510`.
5. `Session U n a q P State View` (`P4/Hybrid.lean:18-28`) specifies `hide : Fin n → Bool`, fixed `prior : Fin a → Key U P`, fixed `base : Key U P → Fin U`, functions `suffix` and `value` taking only `Visible n U`, observer transitions `initial`, `ask`, `update`, `finish`, and a shared `conflict : PMF View`, with `[Fintype V₀]` required by `Composition.hybrids`.

**Joint satisfiability probe.** Because `P4/Example.lean` only instantiated `Honest.privacy` (with `left = right = 0`, rank-1 `Blocks`, a constant `finish` ignoring the `8 * 3072` sampled entries, and neither `Minors` nor `Hybrid.Session`), we built a joint non-degenerate probe in `docs/v2-128/lean/Referee/P4Probe.lean:1563-1970`. Theorem `zk_from_minors_joint_probe` (`P4Probe.lean:1947-1970`) instantiates `V2.ZK.Hybrid.from_minors` over `(M, F, G)` at `U = 2²⁵⁶`, `f = (2³¹ − 1)⁵`, and `Q = 2⁹⁶` with full V2 `Minors` dimensions (`119`, `209`, `319/320`, `91`, `509/510/510`, `270` opening-preserving directions), witness-separating `zkFull` (`zk_witnesses_separated`, `P4Probe.lean:1675-1683`), a non-constant `zkFinish` that rejects whenever any of the `8 * 3072` draws returns `none`, and an adaptive `Hybrid.Session` with `n = 2` (site 0 hidden, site 1 visible), `a = 1`, and `q = 2` adaptive post-publication queries. All hypotheses of `from_minors` and `joint` are jointly satisfiable without degeneracy.

---

## 2. Audit of F5: random-oracle model, event, and exact arithmetic

### 2.1 Oracle model versus a real hash-based Fiat–Shamir prover

In `P4/Oracle.lean:16-68`, the adversary is an arbitrary adaptive deterministic policy `Policy P X := ℕ → Log P X → Key P` (randomised policies reduce by averaging over private coins) interacting with a programmable-free lazy random oracle (`next` preserves the log on repeated queries and appends a fresh uniform `Answer X := Digest × X` on new queries). Total reads `Q` genuinely include verifier reads, because `Paths` (`P4/Paths.lean:68-75`) requires all 21 Merkle opening paths in all three trees and all three root absorptions to appear in `l = RO.run policy Q [] w`, and `Restored` (`P4/Restoration.lean:32-44`) requires every stage challenge (all 15 stages, including 10 semantic rounds and 6 final rounds) to appear as an `.ask` entry in `l`.

However, the Lean oracle differs materially from a single untyped 256-bit SHA-256 random oracle `H : Bytes → {0, 1}²⁵⁶`:

1. **Typed domain separation by construction.** `Key P` (`P4/Oracle.lean:16-20`) is a disjoint inductive type (`leaf | parent | ask | other`), so domain separation between leaf hashes, parent hashes, and transcript absorptions is built into the syntax rather than proved from the V2 byte grammar in `PROOF128.md:129`.
2. **Multi-output grouped oracle.** Every oracle answer has product type `Digest × Raw (v2 e)` (`P4/Oracle.lean:33`, `P4/Schedule.lean:36, 92-100`). A single `.ask` query consumes 1 unit of `Q` and returns a 256-bit state digest together with an independent fresh copy of all 15 stages' raw inputs at once, including 58 independent 256-bit digests for `affineBatch`, 48 independent 256-bit digests for `ood`, and 64 uniform `Line₁` indices for `queries`. In the real SHA-256 verifier, each squeeze and counter-advance is a separate 256-bit SHA-256 call chained through the transcript state digest. The transport from individual SHA-256 calls to grouped multi-output reads is not formalised in Lean.
3. **Unproved transcript-chain parsing and `Restoration`.** `P4/Merkle.lean` genuinely proves binary Merkle binding (`binding`, `unique`) and pre-absorption freezing (`frozen`, `authenticated`), and `P4/Paths.lean:78-110` proves leaf-replacement invariance of `Accept`. Neither file defines or verifies the Fiat–Shamir state hash chain linking consecutive prover messages (`total`, `semantic`, `answers`, `first`, `second`, `final`, `certificate`). The entire reconstruction of prior messages from a 256-bit predecessor digest `prev` and construction of a fixed pre-query `book` satisfying `Restored` are left inside the uninstantiated `Restoration` hypothesis.

### 2.2 Acceptance-without-extraction event and extractor order

The winning event `win D layout scan submit l` (`P4/Transform.lean:29-33`) is:

```lean
∃ u, submit l u ∧ Paths D m u.w layout u.roots u.leaves l ∧
  Accept D u.A m (fill layout u.messages u.leaves) u.w ∧
  ¬ ∃ a, extract D m (fill layout u.messages (complete layout u.roots)) u.w
    scan u.perm u.air = some a ∧ Valid u.air a
```

This is the right soundness event: the adversary wins if any submitted transcript has authenticated Merkle paths and passes `Accept` on the supplied leaves, while `extract` applied to the log-completed words fails to return a valid witness for `u.air`. The extractor (`extract` composed with `complete`) depends only on `(D, m, layout, scan)` and the submitted transcript and root absorption points; it is fixed before `policy` and does not depend on `book` or `restore`. As noted in `REFEREE-LEAN.md` F6 and `LEAN-P4.md:115`, `extract` remains `noncomputable` (`RO.read` uses `Classical.choose` and `Extraction.solve`/`decode` use `Function.invFun`), and no running-time bound is proved for it in Lean.

### 2.3 Independent exact rational arithmetic verification

Let `p = 2³¹ − 1`, `f = p⁵`, `U = 2²⁵⁶`, `a = ⌈U / f⌉ / U`, `c = a / (1 − p a)`, `L = 659 / (1000 · 2¹³³)`, `H = C(25487, 21) / C(2²¹, 21)`, and `b = max(1, (f a)⁵⁸, ((f − p) c)³)`. Using Python `fractions.Fraction`, we verified the following exact identities and inequalities independently of `P4/bounds.py`:

- **Hash-cost identity.** `J(Q) = (C(Q, 2) + Q(Q + 1)) / 2²⁵⁶ = (3Q² + Q) / 2²⁵⁷` holds identically for all `Q ∈ ℕ`.
- **Density inflation `b` and `b − 1 < 2⁻⁹⁵`.** We obtain `f a − 1 = (f − p) c − 1 ≈ 2⁻¹⁰¹.⁰⁰⁰⁰¹²`, `((f − p) c)³ − 1 ≈ 2⁻⁹⁹.⁴¹⁵⁰⁵⁰`, and `(f a)⁵⁸ − 1 ≈ 2⁻⁹⁵.¹⁴²⁰³¹`. Thus `b` is attained strictly by `(f a)⁵⁸`, and `δ = b − 1 < 2⁻⁹⁵` holds with `−log₂ δ = 95.142031047`.
- **Per-read and excess terms.** `b L < R < 2⁻¹³³` holds with `−log₂(b L) = 133.601649630` and `−log₂ R = 133.546340971`, while `δ R < 2⁻²²⁸` holds with `−log₂(δ R) = 228.688372018`. Note that `P4/Schedule.lean` proves `prob (win ...) ≤ Q * (factor * readLimit) + J Q` symbolically; the numerical inequalities `factor - 1 < 2⁻⁹⁵` and `factor * readLimit < R` are checked only in `P4/bounds.py`, not proved in Lean.
- **Exact evaluations of `E(Q) = Q b L + (3Q² + Q) / 2²⁵⁷` and `Q b R + J(Q)`:**

| `Q` | `E(Q)` (exact decimal) | `−log₂ E(Q)` | `−log₂(Q b R + J(Q))` | `J(Q)` |
|---:|---:|---:|---:|---:|
| `1` | `6.051959 × 10⁻⁴¹` | `133.601649630` | `133.546340971` | `1.727234 × 10⁻⁷⁷` |
| `2⁶⁴` | `1.116389 × 10⁻²¹` | `69.601649630` | `69.546340971` | `4.408104 × 10⁻³⁹` |
| `2⁹⁶` | `4.794856 × 10⁻¹²` | `37.601649605` | `37.546340948` | `8.131516 × 10⁻²⁰` |
| `2¹²⁰` | `1.033325 × 10⁻⁴` | `13.240418027` | `13.197178738` | `2.288818 × 10⁻⁵` |
| `2¹²⁷` | `3.852969 × 10⁻¹` | `1.375957610` | `1.374451600` | `3.750000 × 10⁻¹` |
| `2¹²⁸` | `1.520594 × 10⁰` | `−0.604634766` | `−0.605398166` | `1.500000 × 10⁰` |

Every number reported in `LEAN-P4.md:74, 106-113` matches exact rational arithmetic to all nine printed decimal places. `E(Q)` reaches `1/2` at `log₂ Q = 127.190366` and reaches `1` at `log₂ Q = 127.695390`; at `Q = 2¹²⁸`, `J(2¹²⁸) = 3/2 + 2⁻¹²⁹`, so the bound is vacuous at `Q = 2¹²⁸`.

### 2.4 What remains assumed in F5

To connect `RO.scheduled` to the concrete Aspis V2 protocol still requires: (i) reducing an untyped single-output 256-bit SHA-256 random oracle (with individual squeeze/advance calls and the byte grammar of `PROOF128.md:129-145`) to the grouped typed oracle; (ii) constructing `book` via predecessor-chain parsing and proving `Restoration` for V2's transcript grammar; (iii) instantiating `Codes D`, `RowLayout`, and `Tables` for V2's circle basis and payment/Poseidon2 AIR (F4); (iv) proving or retaining `BCH25_Theorem_4_6 G` (F3); (v) bounding the concrete running time of `extract` (F6); (vi) incorporating Poseidon2 note-commitment collision/preimage security; and (vii) verifying source refinement of the Rust verifier.

---

## 3. Audit of F8 and F9: guard liveness, module wiring, and the independent-label model

### 3.1 Always-rejecting guard and quantitative liveness (F9)

Pass 4 replaces the free `guard` parameter of `ZK/Model.transcript` with the fixed deterministic function `Honest.guard draw` (`P4/Honest.lean:34-39`), which rejects on missing OOD circle triples, aborts on missing query scans, retries if `finrank M (range (full.comp free)) ≠ finrank M (range full)`, and publishes iff `joint.Pass` holds. Because `Honest.privacy`, `Composition.joint`, and `Publication.from_minors` require a supported draw `a ∈ p.support` with `(draw a).ready` (derived from `Minors` in `from_minors`), `Honest.publishes` forces `guard draw a = .inr (some a)` with strictly positive probability mass `p a > 0`. Our probe `always_rejecting_excluded` (`P4Probe.lean:1977-1982`) confirms that an always-rejecting guard can no longer satisfy the theorem.

One limitation remains. Requiring `∃ a ∈ p.support, (draw a).ready` excludes publication probability `0`, yet permits arbitrarily small nonzero publication probability. Our diagnostic probe `tiny_liveness_satisfies_joint` (`P4Probe.lean:2018-2092`) instantiates `V2.ZK.Hybrid.joint` at `Q = 2⁹⁶` with a prover whose `joint` equals `0` (provably violating `Pass`) on all `(2³¹ − 1)⁵ − 1` nonzero values of `η` and publishes only at `η = 0`, giving publication probability `1 / (2³¹ − 1)⁵ ≈ 2⁻¹⁵⁵`. No quantitative liveness lower bound comparable to `1 − δ > 0.9387` (`ZK128.md:218`) is enforced in Lean.

### 3.2 Invocation of `publication_bound` and `Ranks` (F9)

Pass 4 wires `Exceptional.publication_bound` into the composition cleanly. In `Honest.privacy` (`P4/Honest.lean:120-129`), `publication_bound` is called with `D x e := pencil (L v x e)` from `P4/Pencil.lean:16-39`, which proves `natDegree ≤ 270`, `pencil ≠ 0` (from constant term `det(I) = 1`), and `eval z ≠ 0 → finrank (range (z • L + id)) = 270`. Both `Composition.joint` and `Publication.from_minors` invoke `Honest.privacy`. In addition, `Honest.privacy:111-119` derives `checks` (`offset ∈ range trace ∧ O.Pass`) from `Honest.guard` for every `v : ValidTrace air` by `Submodule.eq_of_le_of_finrank_eq`, even when the base rank drops below maximal.

For `ZK/Ranks.lean`, the wiring is split across two theorems. Neither `Honest.privacy` nor `Composition.joint` invokes `Ranks.traces`, `Ranks.helper`, `Ranks.spareD`, or `Blocks.pass_of_ranks`. Only `Minors.jointRanks` and `Minors.ready_of_minors` (`P4/Minors.lean:43-80`), invoked by `Publication.from_minors` (`P4/Publication.lean:41`), call those four lemmas. `Minors` remains an abstract 28-field interface whose projections, embeddings, and rank bounds are uninstantiated for V2's four concrete matrices (`119×221`, `254×817`, `416×744`, `600×3072`). `Retry.eight` and `Ranks.cancellations` remain uninvoked; `LEAN-P4.md:28` gives a valid mathematical reason for omitting `Retry.eight` (unequal exhaustion errors require equal laws on every publication, which semantic exceptions violate).

### 3.3 Assessment of the independent-label model (`P4/Hybrid.lean`, `P4/Erasure.lean`, `P4/Composition.lean`) (F8)

Inside the independent-label model (`Hybrid.Session`), Pass 4's proofs are mathematically sound. `Hybrid.agreement` (`P4/Hybrid.lean:76-104`) proves that when all `n(n + a + q)` hit events fail (label collisions among the `n` sites, matches against the `a` prior labels, and adaptive post-publication hits on hidden site labels evaluated in the erased experiment), `full s x = erased s x = programmed s x`. `Erasure.guess` and `Erasure.rare` (`P4/Erasure.lean:11-56`) bound each hit event by `1 / U` for an adaptive `q`-query observer (`walk` updates state after every response), because `query s (showLabels s x) j` is blind to `x i` whenever `s.hide i = true`. `Erasure.count` (`P4/Erasure.lean:70-85`) checks `n ≤ 151,520,064` and `a + q ≤ Q + 1` imply `2 n (n + a + q) ≤ cap² + 2 cap (Q + 1)` (independently verified: `2 · 151,520,064² = 45,916,659,589,128,192 ≤ 2⁵⁶ = 72,057,594,037,927,936`), and `Composition.joint` (`P4/Composition.lean:55-109`) composes `hybrids` with `Honest.privacy` for a syntactically witness-independent simulator `sim`.

As an abstraction of the real Aspis V2 prover's salted Merkle trees and shared SHA-256 oracle, however, `Hybrid.Session` removes the main technical difficulty of the reduction in five specific ways:

1. **No multi-label inputs, hidden hash chains, or salt-to-leaf derivations.** In `Session` (`P4/Hybrid.lean:18-28`), each site `i : Fin n` places a single independent uniform label `x i` in `Key.1`, while `s.suffix : Visible n U → Fin n → P` and `s.value : Visible n U → Fin n → Fin U` accept only `Visible n U` and cannot depend on hidden labels. By type signature, `Session` cannot express a Merkle parent hashing two hidden child digests, an expanded sibling digest derived from hidden children, a hash chain of hidden states across a discarded retry branch, or a salt derivation `salt = H(tree_seed || idx)` feeding into `leaf = H(data || salt)`.
2. **Omitted lazy-sampling reduction (`H₀ → H₁`) and artificial `conflict` abort.** Both `full` (`P4/Hybrid.lean:61-63`) and `programmed` (`P4/Hybrid.lean:65-66`) abort to the same `s.conflict : PMF View` whenever labels collide or match `prior`. In the real SHA-256 experiment, a hash collision does not jump to a shared abort distribution; the prover continues executing with the collided digest. Proving that the real byte-string SHA-256 prover is within `O(n(n + a)/U)` of the independent-label experiment is omitted entirely.
3. **Unused `tail U` slack.** In `Composition.hybrids` (`P4/Composition.lean:35-47`), the `tail U = 8 (3/U + 29595/2⁴⁹⁶)` term is added only via `le_add_of_nonneg_right` (`Composition.lean:45`). Neither the zero-input fixture checks nor the legacy or base-trace sampler truncations (`ZK128.md:161-165`) are modelled in Lean.
4. **Decoupled algebraic transcript and fixed `(prior, base, a, q)`.** In `Composition.joint` (`P4/Composition.lean:69-72`), the algebraic transcript `z : V₀` is sampled first, independently of `base` and `prior`, and the `n` labels `x` are sampled afterwards inside `experiment (full (s z))`. In the real V2 prover, the Fiat–Shamir challenges inside `p` and `draw` are outputs of the same shared SHA-256 oracle applied to Merkle roots built from the salted leaves, and the adversary chooses `(a, q)` and pre-publication queries adaptively against that oracle.
5. **Retained `uniform` assumption.** `Composition.joint` (`P4/Composition.lean:66-67`) and `Publication.from_minors` (`P4/Publication.lean:32-33`) still assume `uniform` verbatim: replacing `twice decode U` by uniform draws on `8 * 3072` rows is asserted by hypothesis to equal `retry p (guard draw) (actual ...) 8 []`.

---

## 4. Before-and-after comparison for each claimed discharge

| Finding | Before (Pass 2 / Pass 3) | After (Pass 4) | Assessment |
|---|---|---|---|
| **F11** (`P4/Exact.lean:27-37`) | `Guarantee.exact_fields` specialised to `(M, F, G)` but required `Identities`; `Registered.registered_bound` took `Tables` but stayed polymorphic over `(B, E, K)` with `hf, hg, hm`. | `Concrete.exact_registered` specialises to `(M, F, G)`, discharges `hf, hg, hm` internally, and derives `Identities` from `Tables` via `assemble`. Same event `Unexplained`, same bound `≤ R < 2⁻¹³³`. | **Genuine weakening.** F11 is closed. |
| **F9** (`P4/Pencil.lean`, `P4/Honest.lean`, `P4/Minors.lean`, `P4/Publication.lean`) | `ZK/Model.transcript` took free `guard`, free `priv.offset`, assumed `checks` and `exceptional ≤ 272 a`, allowed an always-rejecting guard with `O = 0`, and never invoked `publication_bound` or `Ranks`. | `Honest.privacy` fixes `Honest.guard draw`, sets `offset := full v.val`, derives `checks` from rank equality, derives `exceptional` via `Pencil.pencil_spec` + `publication_bound` from `basis`, `fresh`, `L`, `dirs`, and requires `live` (or `Minors` in `from_minors`, invoking `Ranks.traces`/`helper`/`spareD`/`pass_of_ranks`). | **Genuine weakening on `checks`, `exceptional`, and always-rejecting exclusion.** Leaves open: concrete V2 matrix constructions (`Minors`, `Directions`, `L`), `basis`/`fresh` for V2's sampler, and a quantitative publication-rate lower bound. |
| **F5** (`P4/Oracle.lean` .. `P4/Schedule.lean`) | Pass 3 had uniform interactive coins only; Pass 2's `FreshCampaign.fresh_campaign` assumed per-trial product splits `Ω ≃ Tape × B`, raw hash charges `prob (sha i) ≤ ...`, and algebraic `failure` (no verifier or extractor). | `RO.scheduled` models an adaptive programmable-free grouped typed RO (`Q` reads), proves `J(Q)`, proves binary Merkle binding/freezing (`Merkle.lean`, `Paths.lean`), proves grouped sampler density `factor` (`Blocks.lean`, `Scan.lean`, `Schedule.lean`), and bounds verifier-acceptance-without-extraction `win` by `Q (factor · readLimit) + J(Q)` under `Restoration`, `Codes`, `BCH25_Theorem_4_6`. | **Different (and much stronger) theorem than `FreshCampaign`, but only a partial closure of F5.** Replaces assumed factorisations and raw hash bounds with genuine adaptive-RO, Merkle, and sampler proofs, while introducing the grouped multi-output oracle abstraction and the uninstantiated `Restoration` bridge (predecessor-chain parsing and `book` construction). |
| **F8** (`P4/Hybrid.lean`, `P4/Erasure.lean`, `P4/Composition.lean`) | `ZK/Model.transcript` took arbitrary `real, sim : PMF View` and assumed `before`, `after`, `count`, and `uniform` verbatim, with no oracle or adaptive `q`-query observer and no witness-independence constraint on `sim`. | `Hybrid.joint` and `from_minors` construct concrete `real` and witness-independent `sim` from `Hybrid.Session` (`n` independent labels, `a` prior keys, `q` adaptive post-publication queries), proving `before`, `after`, and `count` from `n ≤ 151,520,064` and `a + q ≤ Q + 1` while retaining `uniform`. | **Different theorem in an abstract independent-label model; partial closure of F8.** Genuinely proves adaptive post-publication erasure and programming inside `Session`, while omitting the lazy-sampling reduction from SHA-256, multi-label Merkle parents, hidden hash chains, `tail U` truncation, shared-oracle challenge coupling, and `uniform`. |

---

## 5. Classified findings and verdict

### 5.1 Findings summary

| ID | Classification | Scope | Citation | Finding |
|---|---|---|---|---|
| P4-F11 | **NOT AN ISSUE** | F11 (Wiring) | `docs/v2-128/lean/P4/Exact.lean:27-37`, `Referee/P4Probe.lean:868-878` | F11 is genuinely closed: `exact_registered` wires `assemble` directly into `exact_fields` over `(M, F, G)` and discharges `hf, hg, hm`. Confirmed jointly satisfiable on `p4Relation`. |
| P4-F5a | **NOT AN ISSUE** | F5 (Inner RO, Merkle, samplers, numerics) | `P4/Oracle.lean:105-165`, `P4/Merkle.lean:24-105`, `P4/Paths.lean:78-110`, `P4/Blocks.lean:12-115`, `P4/Scan.lean:63-90`, `P4/Schedule.lean:113-160`, `P4/bounds.py:1-29` | The adaptive grouped-oracle induction (`Q ε + J(Q)`), binary Merkle binding/freezing, leaf-replacement invariance of `Accept`, 16-try OOD rejection bound, 64-word scan equivariance, fixed-before-adversary `win` event, and all exact rational figures (`b − 1 < 2⁻⁹⁵`, `b L < R < 2⁻¹³³`, `E(Q)`) are mathematically sound and non-circular. Confirmed jointly satisfiable and non-vacuous in `Referee/P4Probe.lean:1155-1560`. |
| P4-F5b | **CONFIRMED** | F5 (Residual SHA-256 & `Restoration` gap) | `P4/Oracle.lean:16-36`, `P4/Schedule.lean:36, 92-100`, `P4/Restoration.lean:32-44, 77-80`, `P4/Transform.lean:39-44` | F5 is not fully closed for the real Fiat–Shamir protocol. `Oracle.lean` uses a typed multi-output grouped oracle (`Digest × Raw (v2 e)`) rather than a single untyped 256-bit SHA-256 byte-string oracle; `Restoration` (transcript-chain parsing, pre-challenge `book` construction, `RowLayout`, and `Tables`) is uninstantiated for V2; and the numerical inequalities `factor - 1 < 2⁻⁹⁵` and `factor * readLimit < R` are checked only in Python (`bounds.py`), not in Lean. At `Q = 2¹²⁸`, `E(Q) = 1.5206 > 1` is vacuous. |
| P4-F9a | **NOT AN ISSUE** | F9 (Guard checks, `publication_bound`, `Minors` wiring) | `P4/Pencil.lean:16-39`, `P4/Honest.lean:34-45, 84-129`, `P4/Minors.lean:43-80`, `P4/Publication.lean:21-44`, `Referee/P4Probe.lean:1947-1982` | Always-rejecting guards are genuinely excluded (`always_rejecting_excluded`); `checks` is derived from rank equality for every valid witness; `Exceptional.publication_bound` is invoked via `Pencil.pencil_spec`; and `from_minors` invokes `Ranks.traces`, `helper`, `spareD`, and `pass_of_ranks`. Confirmed jointly satisfiable at full V2 dimensions in `zk_from_minors_joint_probe`. |
| P4-F9b | **CONFIRMED** | F9 (Residual concrete matrices & quantitative liveness) | `P4/Honest.lean:87`, `P4/Minors.lean:13-41`, `P4/Example.lean:194-226`, `Referee/P4Probe.lean:2018-2092` | F9 is not fully closed for V2. None of V2's four concrete linear operators or `Directions`/`L` is constructed in Lean; `Minors` is uninstantiated for the payment circuit; and `live : ∃ a ∈ p.support, (draw a).ready` still accepts a prover with publication probability `1 / (2³¹ − 1)⁵ ≈ 2⁻¹⁵⁵` whose `joint` equals `0` on every other attempt (`tiny_liveness_satisfies_joint`). |
| P4-F8a | **NOT AN ISSUE** | F8 (Inner independent-label erasure & witness-independent `sim`) | `P4/Hybrid.lean:76-104`, `P4/Erasure.lean:11-85`, `P4/Composition.lean:35-109` | Inside `Hybrid.Session`, adaptive `q`-query erasure, programming, `calls n a q` counting for `n ≤ 151,520,064` and `a + q ≤ Q + 1`, and syntactic witness-independence of `sim` are proved cleanly without circularity. |
| P4-F8b | **CONFIRMED** | F8 (Residual independent-label simplification & `uniform`) | `P4/Hybrid.lean:18-66`, `P4/Composition.lean:45, 66-73` | F8 is not closed for the V2 prover. `Hybrid.Session` forbids `suffix` and `value` from depending on hidden labels (cannot represent two-hidden-child Merkle parents, hidden retry hash chains, or `salt = H(tree_seed || idx)` into `leaf = H(data || salt)`), uses a shared `conflict` abort instead of proving the lazy-sampling `H₀ → H₁` hybrid, treats `tail U` as unused slack, decouples `z` from `base`/`prior`, and leaves `uniform` assumed verbatim. |

### 5.2 Verdict

- **What Pass 4 now proves (kernel-checked under `[propext, Classical.choice, Quot.sound]`):**
  1. `V2.Sound.Concrete.exact_registered` closes F11 cleanly over `(M, F, G)`.
  2. `V2.Sound.RO.scheduled` proves that in a typed multi-output grouped random oracle with `Q` adaptive reads (including verifier reads), conditional on `BCH25_Theorem_4_6 G`, `Codes D`, and `Restoration`, the probability of authenticated acceptance without valid extraction is at most `Q · factor · (659 / 1000) · 2⁻¹³³ + (3Q² + Q) / 2²⁵⁷`, incorporating binary Merkle freezing and exact density ratios for the 58-block affine batch, 16-try OOD rejection sampler, and 64-word query scan.
  3. `V2.ZK.Hybrid.from_minors` and `V2.ZK.Hybrid.joint` close the always-rejecting guard degeneracy, wire `Exceptional.publication_bound` (via `Pencil.pencil_spec`) and `Ranks.traces`/`helper`/`spareD`/`pass_of_ranks` (via `Minors`), make `sim` syntactically witness-independent, and prove adaptive `q`-query erasure/programming inside the independent-label `Session` model at `Q ≤ 2⁹⁶` with total variation distance `< 2⁻¹³⁰.⁹⁹⁹⁸`.
- **What remains open before claiming >128-bit classical security for Aspis V2:**
  1. Single-output untyped SHA-256 byte-string RO transport to the grouped soundness oracle and concrete construction of `book` and `Restoration` for V2's Fiat–Shamir message grammar (F5 residual).
  2. Concrete instantiation of `Codes D`, `RowLayout`, and `Tables` for V2's circle basis and payment/Poseidon2 AIR (F4), proof or acceptance of `BCH25_Theorem_4_6 G` (F3), computable extraction with a proved running-time bound (F6), and Poseidon2 note-commitment collision/preimage reduction.
  3. Lazy-sampling reduction from the real shared SHA-256 prover (including salted Merkle trees, two-child parents, seed derivations, discarded retry chains, `tail U` truncations, and `uniform`) to `Hybrid.Session` (F8 residual).
  4. Concrete V2 matrix/rank verification (`Minors`, `Directions`, `L`, `basis`, `fresh`) and a quantitative publication-rate lower bound (F9 residual).
  5. Source-to-model refinement connecting the Lean verifier and prover models to the compiled Rust / SBF v3 implementation.

---

## 6. Independent compilation receipts

All targets were compiled sequentially, one file at a time, from revision `738677259347d45607624eb72e6d999cec9577ca` on arm64 Darwin under Lean 4.32.0 with `lake env lean -j1 -M6144` against the prepared `AspisFormal` Mathlib cache, with `/usr/bin/time -l`. No package build was run. Source integrity checks passed: `python3 -B docs/v2-128/lean/Sound/quintic_certificate.py --check` exited `0`; `shasum -a 256 -c lean/P4.sha256` passed `19/19` (`P4.sha256` SHA-256: `896e1cac6fbd2a971fe9e850294aca9d9ee2986c597252548aacaf1b18212faa`); and `grep` confirmed zero occurrences of `sorry`, `axiom`, `native_decide`, `unsafe`, or `implemented_by` in `docs/v2-128/lean/P4/*.lean`.

- **Dependencies (40 files in `docs/v2-128/lean/ZK/` and `docs/v2-128/lean/Sound/`, plus `Sound/FreshCampaign.lean`, `Referee/SoundGeometry.lean`, `Referee/SoundProbe.lean`):** all `43/43` exited `0`, `0` swaps, peak RSS `≤ 3,459,891,200` bytes (`3.22 GiB`), all `#print axioms` within `[propext, Classical.choice, Quot.sound]`.
- **Pass 4 files (`docs/v2-128/lean/P4/*.lean`, 18 files; total wall `44.09 s`, peak RSS `3,038,789,632` bytes / `2.83 GiB`, `0` swaps, all `67/67` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`):**

| Target | Exit | Wall (s) | Peak RSS (bytes) | Swaps | `#print axioms` checks |
|---|---:|---:|---:|---:|---:|
| `docs/v2-128/lean/P4/Pencil.lean` | 0 | 2.05 | 2,035,924,992 | 0 | 1 |
| `docs/v2-128/lean/P4/Honest.lean` | 0 | 2.65 | 2,692,874,240 | 0 | 2 |
| `docs/v2-128/lean/P4/Example.lean` | 0 | 3.45 | 3,038,789,632 | 0 | 9 |
| `docs/v2-128/lean/P4/Exact.lean` | 0 | 2.17 | 2,753,904,640 | 0 | 2 |
| `docs/v2-128/lean/P4/Oracle.lean` | 0 | 2.05 | 1,821,310,976 | 0 | 6 |
| `docs/v2-128/lean/P4/Merkle.lean` | 0 | 1.79 | 1,799,356,416 | 0 | 7 |
| `docs/v2-128/lean/P4/Draw.lean` | 0 | 1.85 | 1,801,191,424 | 0 | 4 |
| `docs/v2-128/lean/P4/Paths.lean` | 0 | 1.85 | 1,817,018,368 | 0 | 2 |
| `docs/v2-128/lean/P4/Restoration.lean` | 0 | 2.33 | 2,772,205,568 | 0 | 3 |
| `docs/v2-128/lean/P4/Transform.lean` | 0 | 2.40 | 2,777,661,440 | 0 | 6 |
| `docs/v2-128/lean/P4/Blocks.lean` | 0 | 2.12 | 1,826,226,176 | 0 | 3 |
| `docs/v2-128/lean/P4/Scan.lean` | 0 | 1.87 | 1,805,156,352 | 0 | 4 |
| `docs/v2-128/lean/P4/Schedule.lean` | 0 | 4.98 | 2,790,785,024 | 0 | 6 |
| `docs/v2-128/lean/P4/Hybrid.lean` | 0 | 2.23 | 2,662,596,608 | 0 | 1 |
| `docs/v2-128/lean/P4/Erasure.lean` | 0 | 2.71 | 2,668,331,008 | 0 | 4 |
| `docs/v2-128/lean/P4/Composition.lean` | 0 | 2.30 | 2,673,967,104 | 0 | 4 |
| `docs/v2-128/lean/P4/Minors.lean` | 0 | 3.12 | 2,704,883,712 | 0 | 2 |
| `docs/v2-128/lean/P4/Publication.lean` | 0 | 2.17 | 2,659,696,640 | 0 | 1 |

- **New referee probe file:**

| Target | Exit | Wall (s) | Peak RSS (bytes) | Swaps | `#print axioms` (8 theorems) | SHA-256 |
|---|---:|---:|---:|---:|---|---|
| `docs/v2-128/lean/Referee/P4Probe.lean` | 0 | 16.76 | 3,906,617,344 | 0 | `[propext, Classical.choice, Quot.sound]` | `12529ca511d429b7298b2b04be34c6ef79f674f710f1b4d894b47c3386482b1e` |
