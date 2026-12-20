# Referee report on the Lean 4 soundness and zero-knowledge models

This report audits the Lean 4 models in `docs/v2-128/lean/Sound/` (35 files, summarised in `docs/v2-128/LEAN-SOUND.md`) and `docs/v2-128/lean/ZK/` (7 files, summarised in `docs/v2-128/LEAN-ZK.md`) against `AGENTS.md` section 3 and the paper proofs in `docs/v2-128/PROOF128.md` and `docs/v2-128/ZK128.md`. All 42 source files were compiled independently one file at a time under Lean 4 / Mathlib v4.32.0 from base commit `3284cf2507f27c55893798499b73c90812a47cc0`, alongside three referee probe files written under `docs/v2-128/lean/Referee/`. All numerical bounds were recomputed independently in exact rational arithmetic.

**Overall security status.** Target not yet established. Neither Lean package establishes more than 128 bits of classical security for the implemented Aspis V2 protocol without grinding. Each package establishes a conditional theorem for an abstract model of part of the protocol; the missing obligations between those models and the concrete protocol and Rust implementation are listed in Section 6.

Throughout this report, we separate *proved* statements (checked by the Lean kernel under standard axioms `[propext, Classical.choice, Quot.sound]`), *measured* quantities (independent compilation timings, peak RSS, swaps, SHA-256 digests, and exact rational evaluations), and *external or unformalised* obligations (published theorems taken as hypotheses, numerical rank computations outside Lean, and modelling bridges omitted from Lean).

---

## 1. Headline statements and event definitions

### 1.1 Soundness (`docs/v2-128/lean/Sound/`)

The soundness directory contains two distinct layers that must be kept separate: an older Pass 2 accounting layer (`Record.lean`, `Failure.lean`, `Campaign.lean`, `FreshCampaign.lean`) and a newer Pass 3 verifier-and-extraction layer (`Decision.lean` through `Registered.lean`).

#### Pass 2 headline theorems

1. **`V2.Sound.Record.bound`** (`docs/v2-128/lean/Sound/Record.lean:67-70`):
   ```lean
   theorem bound (bch25_theorem_4_6 : BCH25_Theorem_4_6 G) :
       prob (failure excluded (algebraMap F G) (nodes D) (strategy D P)) ≤ R ∧
       R < unit133
   ```
   Unfolding every definition:
   - `M := ZMod (2^31 - 1)`, `F := AdjoinRoot quintic` (order `p^5`), `G := AdjoinRoot (X^2 - C u)` (order `p^10`), `excluded` is the image of `M` in `F` (cardinality `p`), and `D : Record.Domain` supplies injective node maps `x : Circle → M`, `y : Line₁ → M`, `z : Line₂ → M` (with `|Circle| = 2^23`, `|Line₁| = 2^21`, `|Line₂| = 2^19`).
   - `Tape (protocol D)` is the finite product of all 15 challenge alphabets (`Test`): `copy` (`(F × F) × (F × F)`), `theta` (`F`), `equality` (`Fin 10 → F`), `mu` (`F`), `eta` (`F`), `masked` (`Fin 10 → F`), `ood` (`Triple (Outside excluded)`), `affineBatch` (`Fin 29 → G`), `kappa` (`F`), `fold₀` (`G`), `fold₁` (`G`), `queries` (21-subsets of `Line₁`), `residual` (`F`), `finalBatch` (`F`), and `finalRounds` (`Fin 6 → F`).
   - `prob E` is uniform counting probability `E.card / |Tape|` (`Sound/Rounds.lean:15`).
   - `R = ∑ i ∈ tests, cost i` (`Sound/Charges.lean:44`), and `unit133 = 1 / 2^133` (`Sound/Charges.lean:105`).
   - `failure` (`Sound/Failure.lean:70-74`) is the event that on tape `w`, either `lost i (play p i w) (w i)` holds for some `i ∈ {copy, theta, equality, mu, eta, masked, ood, kappa, residual, finalBatch, finalRounds}`, or a polynomial-discrepancy root holds at `affineBatch`/`fold₀`/`fold₁`, or the combined folding-miss event `miss` holds (`Failure.lean:39-51`: `S.card ≤ 25487 ∧ q ⊆ S`, or `w.queries` hits a set `S` of cardinality `> 25487` while the folded oracles fail proximity lifting at `fold₁`, `fold₀`, or `affineBatch`).

   **Assessment of Pass 2 `failure`.** Pass 2 contains no verifier acceptance predicate, no AIR, no witness relation, and no extractor. The event `failure` is defined directly as the disjunction of the 15 algebraic error/discrepancy predicates (`Failure.lean:15-74`). The only non-trivial combinatorial work in `Failure.accounted` (`Failure.lean:85-95`) is splitting `miss` via `split_miss` (`Failure.lean:54-68`) and `locate` (`Query.lean:92-140`) into the `queries`, `fold₁`, `fold₀`, and `affineBatch` row events, plus constructing `Candidates F` from `P.received` in `Record.strategy` (`Record.lean:55-65`). Pass 2 does not model false acceptance or extraction.

2. **`V2.Sound.FreshCampaign.fresh_campaign`** (`docs/v2-128/lean/Sound/FreshCampaign.lean:95-115`) wraps Pass 2's `failure` (not Pass 3) across `Q` adaptive trials `t : Fin Q → Trial (stage m z x) Ω B` plus `k` full submissions and a family of `sha` events, yielding `prob (campaignLoss (failure m z x) t k sha) ≤ Q * R + (k : ℚ) * R + J (Q + k)` under explicit product-factorisation and hash-bound hypotheses analysed in Section 2.

#### Pass 3 headline theorems

3. **`V2.Sound.IOP.false_bound`** (`docs/v2-128/lean/Sound/Core.lean:110-120`), **`V2.Sound.IOP.exact_fields`** (`docs/v2-128/lean/Sound/Guarantee.lean:74-84`), and **`V2.Sound.IOP.registered_bound`** (`docs/v2-128/lean/Sound/Registered.lean:63-71`):
   ```lean
   theorem registered_bound (rows : RowLayout D A perm air)
       (tables : ∀ w, Tables D A m (run D m P w) w p bits layout)
       (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
       (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
       (hm : m.card = 2^31-1) :
       prob (event fun w =>
         Unexplained D A m (run D m P w) w scan perm air) ≤ R ∧ R < unit133
   ```
   `exact_fields` specialises `(B, E, K)` to `(M, F, G)` and `m` to `Record.excluded`, replacing `Tables` by `∀ w, Identities D A Record.excluded (run D Record.excluded P w) w p bits layout`. Unfolding every definition:
   - `Accept D A m T w` (`Decision.lean:157-165`) is the six verifier checks on transcript messages `T` and coins `w`: (i) semantic sumcheck `Chain` over 10 rounds from `T.total` to `terminal D A m w T.answers`; (ii) distinctness of the three OOD points; (iii) first fold input `foldIn T.first.val = claim D m T w`; (iv) second fold input `foldIn T.second.val = firstOut D m T w`; (v) sampled first-fold residual check `(residual (left T w)).eval (rho w) = 0`; and (vi) final 6-round sumcheck `Chain` from `lastClaim` to `A.finalEval T.final lastPoint * A.finalEval lastWeight lastPoint`.
   - `extract D m T w scan perm air` (`Extraction.lean:118-121`) scans the ordered list `scan.order` of all `2^21` `Line₁` fibres to find the first 256 fibres `S` where both `left = 0` and `right = 0`, decodes 27 base-field columns by interpolating the fibre transforms on `S` and inverting `D.b`, unpermutes rows via `perm`, and returns `some a` if `Valid air a` holds (all 33 lanes and 133 copy links vanish on `a`) and `none` otherwise. `Extraction.checked` (`Extraction.lean:123-129`) proves that whenever `extract` returns `some a`, `Valid air a` holds.
   - `Unexplained D A m T w scan perm air` (`Guarantee.lean:20-23`) is defined as:
     ```lean
     Accept D A m T w ∧
       (extract D m T w scan perm air = none ∨
        ¬ ∃ v, Solution D A m T w v ∧
          extract D m T w scan perm air = some (unpermute perm (baseWitness D v)))
     ```
   - `Guarantee.no_witness` (`Guarantee.lean:33-38`) proves that whenever `Accept` holds and `¬ ∃ a, Valid air a` (the relation is unsatisfiable), `Unexplained` holds immediately.

   **Assessment of Pass 3 `Unexplained` / `FalseAcceptance`.** This event is mathematically meaningful and is not circular. Neither `Accept` nor `extract` nor `Valid` mentions the accounting strategy `p`, `rowEvent`, or `modelFailure`. On any unsatisfiable relation, `registered_bound` combined with `no_witness` bounds the raw acceptance probability `prob {w | Accept ... (run P w) w} ≤ R < 2^-133` for every adaptive prover `P`. Our probe `V2.Referee.Sound.sound_probe_unsat_bound` in `docs/v2-128/lean/Referee/SoundProbe.lean:865-875` instantiates this on a concrete unsatisfiable relation over `(M, F, G)`.

### 1.2 Zero-knowledge (`docs/v2-128/lean/ZK/`)

The headline theorem is **`V2.ZK.transcript`** (`docs/v2-128/lean/ZK/Model.lean:102-117`):
```lean
theorem transcript [Fintype A] {U f Q : ℕ} [NeZero U] [NeZero f]
    (hu : (U : ℝ) = 2^256) (hf : (f : ℝ) = ((2 : ℝ)^31 - 1)^5) (hq : Q ≤ 2^96)
    (decode : Fin f ≃ F)
    (p : PMF A) (guard : A → R ⊕ Option T)
    (checks : ∀ a t, guard a = .inr (some t) →
      (priv t).offset ∈ range (pub t).trace ∧ (pub t).O.Pass)
    (exceptional : avg p (publicationLoss pub priv guard) ≤ 272 * atom U f)
    (real sim : PMF View) (left right : ℕ)
    (count : (left : ℝ) + right ≤ cap ^ 2 + 2 * cap * (Q + 1))
    (n : ℕ) (reserved : (n : ℝ) = 8 * 3072) (finish : List (Option F) → PMF View)
    (before : Close real (rows (twice decode U) finish n []) (left / (U : ℝ) + tail U))
    (uniform : rows ((uniformOfFintype F).map some) finish n [] =
      retry p guard (actual pub priv encode error) 8 [])
    (after : Close (retry p guard (simulated pub encode error) 8 []) sim (right / (U : ℝ)))
    (k : View → PMF Bool) :
    |yes (real.bind k) - yes (sim.bind k)| < (2 : ℝ) ^ (-130.9998 : ℝ)
```
Unfolding every definition:
- `yes (q : PMF Bool) := (q true).toReal` (`ZK/Retry.lean:11`), and `Close p q ε` means `∀ k : V → PMF Bool, |yes (p.bind k) - yes (q.bind k)| ≤ ε` (`ZK/Retry.lean:14-15`), which is equivalent to total variation distance `≤ ε` (since `k` ranges over all randomised Boolean tests on `View`, including deterministic indicators).
- `twice decode U` (`ZK/Sampler.lean:74-77`) models two-try uniform rejection sampling from `Fin U` into `Option F` (`some` on acceptance, `none` on double rejection), and `rows q finish n []` (`ZK/Sampler.lean:110-113`) draws `n` independent samples from `q` and passes the resulting list to `finish`.
- `retry p guard f 8 []` (`ZK/Retry.lean:57-61`) runs up to 8 independent draws from `p : PMF A`, recording every `.inl r` (retry) in a list `rs`, stopping early on `.inr t` and calling `f rs (some t)`, or calling `f rs none` after 8 rejections.
- `realTape` (`ZK/Model.lean:31-35`) draws uniform base noise `x : Fin 8250 → M` and uniform randomiser `r : Fin 280 → F`, applies `pub.trace x + priv.offset` to get the 27×119 base view and `(pub.O.random r + priv.batch x, priv.linear x r + priv.constant x)` to get the `(600, 270)` extension view, and passes them to `encode`. `simTape` (`ZK/Model.lean:41-45`) draws uniform `x : Fin 8250 → M`, uniform `r : Fin 280 → F`, and uniform `u : Fin 270 → F`, sets the base view to `pub.trace x` (no `priv.offset`), sets the extension view to `(pub.O.random r, u)` (no `priv`), and passes them to `encode`.
- `publicationLoss pub priv guard a` (`ZK/Model.lean:95-98`) equals `0` unless `guard a = .inr (some t)`, in which case it is the fraction of `x ∈ M^8250` where `Good (pub t) (priv t) x` fails (`Good` requires `priv.batch x ∈ range (pub.O.random)` and `range ((priv.linear x).comp (pub.O.balanced (pub.B x))) = ⊤`, `Model.lean:47-50`).
- `cap = 2^28`, `oracle Q U = (cap^2 + 2 * cap * (Q + 1)) / U`, `tail U = 8 * (3 / U + 29595 / 2^496)`, `atom U f = ⌈U / f⌉₊ / U`, and `charge Q U f = oracle Q U + tail U + 8 * 3072 * rejected U f ^ 2 + 8 * (272 * atom U f)` (`ZK/Composition.lean:11-18`).

**Assessment of ZK `transcript`.** The conclusion is the genuine statistical-distance (total variation) bound `< 2^-130.9998` between `real` and `sim`. However, `real` and `sim` are unconstrained `PMF View` parameters, and the hypotheses `before`, `uniform`, `after`, `exceptional`, and `count` directly assume the entire random-oracle programming, leaf-salt hiding, Merkle simulation, and rank-exception bounds. We examine the severity of these assumptions in Section 2.2.

---

## 2. Complete hypothesis inventory and satisfiability probes

### 2.1 Soundness hypotheses

Every hypothesis of the Pass 3 headline theorems (`Guarantee.exact_fields` and `Registered.registered_bound`) falls into one of four classes:

| Hypothesis | Location | Classification | Audit assessment |
|---|---|---|---|
| `bch25_theorem_4_6 : BCH25_Theorem_4_6 K` | `Query.lean:70-73` | Cited published theorem (BCH+25, ECCC TR25-169, Thm 4.6, pp. 28–29) | Checked against `PROOF128.md:37-43` and `REFEREE-PROOF128.md:25-33`. Exact match on `k0 = 529212457110552515`, `k1 = 399246391137247107`, `k2 = 101599241861691146` with `m = 10`, `h = 21/2`, `ρ = d / n`, `γ = 1 - T / n`. Note that `CA.md` records an older 17-query parameter set (`n₀ = 2^26`, `m = 5`, `α = 1/3`) and a different `AspisWide` formula (`1/(|K|·η)` with `η = 1/10`), whereas `PROOF128.md` and `Query.lean` use the current 21-query `n₀ = 2^23` parameters and the TR25-169 formula `(m + 1/2)^7 / (3 ρ^(3/2)) · n^2 + (2m + 1) / (ρ^(1/2) · 2) · n`. The Lean statement preserves the same-set mutual correlated-agreement quantifier (`∃ A, T ≤ A.card ∧ ∀ j, fits x d A (u j)`). Sensitivity note: if a reader uses `ρ = (d+1)/n` instead of `d/n` in TR25-169, `m` rises from 10 to 11 on the circle domain (`k0 = 832792681149648353`), which still leaves the three CA rows below `2^-245` and leaves `R` unchanged to 10 decimal places. Still an unproved external hypothesis in Lean. |
| `C : Codes D` | `Reconstruction.lean:57-65` | Abstract algebraic modelling assumption | Axiomatises the three coding layers (circle, `Line₁`, `Line₂`), the 4-to-1 fibre transforms `inv₀`, `inv₁`, and `read` (extracting base-field rows from degree-≤-1024 polynomials). Not instantiated in `Sound/` for V2's actual Circle-STARK basis `A(x) + y B(x)` or the concrete twin-coset domain. Our probe `docs/v2-128/lean/Referee/SoundGeometry.lean` constructs a concrete `probeGeometry : Geometry M F G` and proves `probeCodes : Codes probeGeometry` over the actual V2 fields `(M, F, G)` using the norm-1 circle subgroup of order `2^31` and `φ(X) = 8X^4 - 8X^2 + 1`. |
| `rows : RowLayout D A perm air` | `Extraction.lean:111-116` | Modelling assumption (concrete AIR bridge) | Requires that for every base-field witness `a : Fin 27 → Row → B`, the 33 lifted AIR row constraints vanish iff `air.lanes a = 0`, and the 133 lifted copy links vanish iff `air.copies a = 0`. Does not smuggle in soundness (it is a deterministic algebraic property of the constraint system, independent of prover messages or verifier randomness). Entirely unproved in Lean for Aspis V2's Poseidon2, Merkle, and payment AIR. |
| `tables : ∀ w, Tables D A m (run P w) w p bits layout` (or `laws : ∀ w, Identities ...`) | `Registered.lean:17-30`, `Core.lean:25-31` | Modelling assumption + prover-to-strategy registration | Requires a strategy `p : Strategy (Game D m)` whose bounded-degree messages record the discrepancy polynomials for `FinalTests`, `parity`, `values`, `kappa`, `first`, `second`, `EndpointLaw`, `SemanticTests`, and `CopyTests`. Does not hide the conclusion: each field only asserts deterministic polynomial identities (degree bounds, `Chain` relations, OOD factor `(1 + t^2)^512`, cleared LogUp numerator/denominator identity) and membership in `p`'s fixed-before-challenge tables. However, `Sound/` does not construct `p` from `P` automatically (only `Oracles` and `OpeningTests.list` are built in `Prefixes.register`, `Prefixes.lean:74-95`), nor does it prove that V2's concrete semantic sumcheck (degree 27), final sumcheck (degree 2), OOD weights, or LogUp copy polynomials satisfy these identities. Also note a wiring loose end: `Guarantee.exact_fields` (`Guarantee.lean:74`) takes `Identities` directly rather than calling `Registered.assemble`, while `Registered.registered_bound` (`Registered.lean:63`) is kept polymorphic over `(B, E, K)` rather than specialised to `(M, F, G)`. |
| `hf`, `hg`, `hm` (in `registered_bound`) | `Fields.lean`, `FieldTower.lean`, `Record.lean:20` | Proved in Lean (using `quintic_certificate.py` witness checked by kernel) | `card_f : Nat.card F = p^5` and `field_tower : Irreducible (quadratic F) ∧ Nat.card G = p^10` are proved in Lean without `native_decide` or external oracles; `quintic_certificate.py --check` passed independently (exit 0). |
| `scan : Scan`, `perm : Row ≃ Row` | `Extraction.lean:10-13` | Trivial constructive parameter | Any complete enumeration of `Line₁` (`anyScan` in `SoundProbe.lean:858`). |

**Pass 2 campaign hypotheses (`FreshCampaign.lean:95-115`, `Campaign.lean:52-61`).** In `FreshCampaign.fresh_campaign`, the theorem assumes that: (a) for each of the `Q` trials there is a global bijection `e : Ω ≃ Tape (stage m z x) × B` such that the adversary's strategy and stage-choice depend only on the `B`-coordinate (`FreshCampaign.lean:44-48`), meaning each trial's coins are completely fresh and independent of the rest of the space; (b) the same factorisation holds for each of the `k` submissions; and (c) the hash-collision/preimage events satisfy `prob (sha i) ≤ (i + 2*(i+1)) / 2^256` directly as a hypothesis (`FreshCampaign.lean:102`). In `Campaign.campaign`, `accounted`, `reads`, `submissions`, and `binding` are all assumed as raw inequalities. Neither file models a shared random oracle, Merkle tree binding, or adaptive query logs.

**Joint satisfiability probe (Soundness).** We constructed `docs/v2-128/lean/Referee/SoundGeometry.lean` (807 lines) and `docs/v2-128/lean/Referee/SoundProbe.lean` (896 lines), both compiled cleanly with exit 0 and standard axioms only. `SoundGeometry.lean` instantiates `probeGeometry : Geometry M F G` and proves `probeCodes : Codes probeGeometry` over the exact V2 fields `(M, F, G)`. `SoundProbe.lean` defines an unsatisfiable `unsatRelation : Relation M F` (constant nonzero lane 0) and matching `unsatAir : Air F G` with concrete OOD weights, 6-round multilinear final sumcheck, and 10-round equality-polynomial semantic sumcheck; proves `unsatRelation_no_witness` and `unsatRowLayout`; constructs an explicit accounting strategy `probeStrategy P` and proves `probeTables P` for **every** adaptive prover `P : Prover probeGeometry Record.excluded`; and derives both:
- `sound_probe_unsat_bound`: `∀ P, prob {r | Accept probeGeometry unsatAir Record.excluded (run P r) r} ≤ R ∧ R < unit133` (via `Registered.registered_bound` + `Guarantee.no_witness`), and
- `sound_probe_exact_fields`: `∀ P, prob {r | Unexplained ...} ≤ R ∧ R < unit133` (via `Guarantee.exact_fields` + `Registered.assemble`).

This establishes that the Pass 3 soundness hypotheses are jointly satisfiable over the actual V2 field tower `(M, F, G)` and genuinely constrain every adaptive prover on an unsatisfiable relation.

### 2.2 Zero-knowledge hypotheses

Every hypothesis of `V2.ZK.transcript` (`docs/v2-128/lean/ZK/Model.lean:102-117`) and `V2.ZK.publication_bound` (`docs/v2-128/lean/ZK/Exceptional.lean:68-86`):

| Hypothesis | Location | Classification | Audit assessment |
|---|---|---|---|
| `hu`, `hf`, `hq`, `decode` | `Model.lean:103-104` | Parameter constraints (`U = 2^256`, `f = p^5`, `Q ≤ 2^96`, bijection `Fin f ≃ F`) | Clean; `Q` is an integer parameter that appears nowhere except in `hq` and `count`. No random oracle or `Q`-query adversary exists in Lean. |
| `checks` | `Model.lean:106-107` | Guard soundness assumption | Requires that whenever `guard a = .inr (some t)`, `(priv t).offset ∈ range (pub t).trace` and `(pub t).O.Pass`. The concrete V2 rank conditions (`119×221` base trace rank 119, `254×817` helper rank 254, `416×744` spare-D rank 416, `600×3072` `O` rank 509/600) are **not** defined or verified in Lean (`ZK128.md` relies on external Python linear algebra over `GF(p^5)`). |
| `exceptional` | `Model.lean:108` | Assumed bound (`avg p (publicationLoss ...) ≤ 272 * atom U f`) | `Model.transcript` takes this as a raw hypothesis rather than invoking `Exceptional.publication_bound` (`Exceptional.lean:68-86`). In turn, `publication_bound` assumes `basis ≤ 2a`, `fresh ≤ a`, a degree-≤-270 polynomial `D x` (`det(R + η V)`), and `cause` (every non-`Good` base noise `x` triggers `basisFail` or `D x ≠ 0 ∧ (D x).eval η = 0`), without constructing the matrix `R + η V` or its determinant. |
| `before`, `uniform`, `after`, `count` | `Model.lean:110-115` | **Major modelling assumptions concealing the entire RO / protocol reduction** | `real` and `sim` are arbitrary `PMF View` values. `before` assumes `Close real (rows (twice decode U) finish (8*3072) []) (left/U + tail U)`; `uniform` assumes replacing the 2-try rejection sampler with uniform draws turns `finish` into `retry p guard (actual ...) 8 []`; `after` assumes `Close (retry p guard (simulated ...) 8 []) sim (right/U)`; and `count` assumes `left + right ≤ 2^56 + 2^29 (Q + 1)`. Thus the random-oracle lazy-sampling / erasure / programming argument, domain separation, leaf-salt hiding, Merkle tree simulation, and the `tail U` sampler truncation bound (`8 * (3/2^256 + 29595/2^496)`) are all assumed verbatim as hypotheses. Moreover, `sim` is never required by the theorem signature to be witness-independent (only `simulated` omits `priv`, and `after` merely puts `sim` within `right/U` of `simulated`). |

**Disconnected modules inside `ZK/`.** Several proved theorems in `ZK/` are not invoked by `Model.transcript`: `Ranks.traces`, `Ranks.helper`, `Ranks.spareD`, `Ranks.pass_of_ranks`, `Ranks.cancellations`, `Retry.eight` (and `Retry.exhaustion`), `Composition.sites`, and `Exceptional.publication_bound`.

**Joint satisfiability and degeneracy probes (ZK).** In `docs/v2-128/lean/Referee/ZKProbe.lean` (277 lines, compiled cleanly with exit 0 and standard axioms only), we proved two complementary probes over the actual V2 fields `(M, F)` at `U = 2^256`, `f = p^5`, `Q = 2^96`:
1. `toy_satisfiable_with_publication_bound` (`ZKProbe.lean:153-210`) constructs explicit nonzero linear maps `toyBlocks : Blocks F` satisfying `toyBlocks_pass : toyBlocks.Pass` and `toyGood : ∀ x, Good toyPublic toyPrivate x`, derives `exceptional` through `Exceptional.publication_bound` (not as an axiom), and instantiates `V2.ZK.transcript` cleanly. The hypotheses are jointly satisfiable.
2. `degenerate_guard_satisfies_transcript` and `zeroBlocks_not_pass` (`ZKProbe.lean:227-270`) show that `V2.ZK.transcript` also succeeds at `Q = 2^96` with an always-rejecting `guard := fun _ => .inl ()`, `O = 0` (which provably violates `O.Pass`), `badPrivate` (whose `offset` is not in `range trace`), and `real = sim = PMF.pure ()` with zero oracle queries and no witness-hiding obligation at all. Because `guard` never publishes, both `checks` and `exceptional` hold vacuously, while `before`, `uniform`, and `after` collapse to trivialities.

**What the ZK Lean model genuinely proves.** Stripping away the unformalised wrapper hypotheses in `Model.transcript`, the core probability and linear-algebra lemmas that are genuinely proved without circularity are:
- `Uniform.shift` and `Uniform.affine_uniform` (`ZK/Uniform.lean:19, 32`): exact affine-invariance and surjective-image uniformity of finite-field random vectors.
- `Ranks.absorb`, `Ranks.simulate`, `Ranks.passing_view`, and `Model.tape_bound` (`ZK/Ranks.lean:97-155`, `ZK/Model.lean:54-71`): exact distribution matching of `(trace x + offset, O.random r + batch x, linear x r + constant x)` against `(trace x, O.random r, u)` when `Good P W x` holds, correctly keeping `x` hidden across base and extension views and handling arbitrary passing tapes whose rank may be strictly less than maximal (`Pass` only requires `finrank(range random) - finrank(range spare) ≥ 4` and `range active ≤ range random`).
- `Retry.retry_history`, `Retry.exhaustion`, and `Retry.retry_bound` (`ZK/Retry.lean:68-140`): exact coupling of the 8-attempt retry loop without conditioning on passing, charging `8 * avg p d` rather than conditioning on `Pass`.
- `Sampler.twice_law` and `Sampler.rows_bound` (`ZK/Sampler.lean:79, 115`): exact `(U % f / U)^2` statistical distance per 2-try rejection-sampled row, summed over `n = 8 * 3072` rows for an arbitrary continuation `finish`.
- `Exceptional.publication_bound` (`ZK/Exceptional.lean:68-86`): averaged Schwarz–Zippel bound `avg p (publicationLoss ...) ≤ 272 * atom U f` given `basis ≤ 2a`, `fresh ≤ a`, and a degree-≤-270 root polynomial `D x`.
- `Composition.charge_le`, `Composition.strict_exponent`, and `Composition.leading` (`ZK/Composition.lean:125-171`): `charge Q U f < 2^-130.9998` for all `Q ≤ 2^96`, and `oracle (2^96) (2^256) > 2^-131`.

---

## 3. Probability model audit

### 3.1 Soundness probability model

1. **Adaptive prover.** In `Decision.lean:168-196` and `Transcript.lean:74-100`, a `Prover` is genuinely arbitrary and adaptive: every message at stage `i` is an arbitrary function of the full strict prefix `History (Game D m) i` of all earlier challenges, and within multi-round groups (`semantic` over `Fin 10`, `certificate` over `Fin 6`) each round polynomial is an arbitrary function of `prefixAt i` (`earlier` coordinates `< i`, `Semantic.lean:11-23`). In `Transcript.integrate` (`Transcript.lean:87-99`), conditioning on all coordinates outside stage `i` via `Equiv.piSplitAt` and integrating via `sections` (`Rounds.lean:45-54`) is exact.
2. **Union bound space.** All 15 `rowEvent`s live on the common finite product space `Tape (Game D m)` (`Transcript.lean:74`), and `Core.model_bound` (`Core.lean:99-104`) sums their exact probabilities via `cover` (`Rounds.lean:20-28`). The union bound is applied on the right space.
3. **Uniform draws vs SHA-256 biased samplers.** `Transcript.local_bound` (`Transcript.lean:43-70`), `Record.bound`, `Guarantee.exact_fields`, and `Registered.registered_bound` all sample challenges **exactly uniformly** on `F`, `G`, `F \ M`, and `Sample` (21-subsets of `Line₁`), then relax `1/p^5 ≤ atom`, `1/p^10 ≤ atom^2`, and `1/(p^5 - p) ≤ accepted` (`Sampler.lean:48-84`). The actual V2 Fiat–Shamir samplers (SHA-256 modular reduction modulo `p^5`, the 16-try OOD rejection loop on `F \ M`, and the 64-word query scan over `Line₁`) are not instantiated in `stage`; only generic atom-based lemmas (`Rounds.adaptive`, `OOD.triple_atom`, `Query.sampling`) and standalone atom inequalities (`Sampler.lean`) exist for them.
4. **No random oracle or Fiat–Shamir reduction.** Because `Tape` is a fresh uniform product, the Pass 3 theorems model the **interactive** IOP (random-coin verifier), not the non-interactive Fiat–Shamir proof in the random oracle model. As noted in Section 2.1, `FreshCampaign.fresh_campaign` only bridges `Q` trials under an assumed global product factorisation `Ω ≃ Tape × B` per trial and wraps Pass 2's `failure` rather than Pass 3's `Unexplained`. It does not model adaptive rewinding, Merkle commitment binding, shared hash transcripts across trials, or adaptive choice of the statement.
5. **Noncomputable extractor.** `Extraction.extract` (`Extraction.lean:118`) is `noncomputable` (`open scoped Classical`, using `Function.invFun D.b` and `Classical.choose` inside `solve`). `Count.lean` verifies the arithmetic inequality `operations n ≤ 985,435,588` for `n ≤ 2^21` (`Count.lean:22-30`), but `Count.lean` is not connected to `extract` in Lean.

### 3.2 Zero-knowledge probability model

1. **Statistical distance metric.** `Close p q ε` (`ZK/Retry.lean:14-15`) quantifies over all randomised tests `k : View → PMF Bool`, which captures adaptive distinguishing advantage on the single-proof output view `View`.
2. **Non-adaptive single-proof view vs interactive RO adversary.** There is no random oracle `H` and no `Q`-query adversary `A^H` in `ZK/`. The adaptive adversary's interaction with the oracle is collapsed into the external `Close` assumptions `before`, `after`, and the integer budget `count`.
3. **Retry coupling without conditioning on passing.** `Retry.retry_bound` (`ZK/Retry.lean:108-140`) couples the real and simulated 8-attempt loops attempt-by-attempt on the unconditioned draw distribution `p`, avoiding the invalid conditioning-on-passing error identified in earlier reviews (`REFEREE-ZK128.md`).

---

## 4. Independent exact rational numerics

We recomputed every bound in `Sound/Charges.lean`, `Sound/Campaign.lean`, `Sound/Count.lean`, and `ZK/Composition.lean` using exact rational arithmetic (`Python` `fractions.Fraction`). All numbers below are *measured* exact evaluations of the Lean expressions, compared with the Lean theorems and the paper documents.

### 4.1 Soundness single-transcript bound `R`

With `p = 2^31 - 1`, `f = p^5`, `U = 2^256`, `atom = ⌈U / f⌉ / U`, `accepted = atom / (1 - p · atom)`, `k0 = 529,212,457,110,552,515`, `k1 = 399,246,391,137,247,107`, `k2 = 101,599,241,861,691,146`, and `H = C(25487, 21) / C(2^21, 21)`:

| Row (`Test`) | Lean formula (`Charges.lean:23-38`) | `-log₂` (SHA atom) | `-log₂` (uniform `1/f`) | Value × `2^133` |
|---|---|---|---|---|
| `copy` | `469 · (3724 a)²` | 277.401281 | 277.401281 | `3.395338e-44` |
| `theta` | `32 · 469 a` | 141.126556 | 141.126556 | `3.578186e-03` |
| `equality` | `10 · 469 a` | 142.804628 | 142.804628 | `1.118183e-03` |
| `mu` | `4 · 469 a` | 144.126556 | 144.126556 | `4.472733e-04` |
| `eta` | `469 a` | 146.126556 | 146.126556 | `1.118183e-04` |
| `masked` | `270 · 469 a` | 138.049740 | 138.049740 | `3.019094e-02` |
| `ood` | `109746 · (1024 c)³` | 418.256191 | 418.256191 | `1.346883e-86` |
| `affineBatch` | `(29 k0 + 938) a²` | 246.265394 | 246.265394 | `8.011592e-35` |
| `kappa` | `7 · 469 a` | 143.319201 | 143.319201 | `7.827282e-04` |
| `fold₀` | `(k1 + 2814) a²` | 251.529943 | 251.529943 | `2.084163e-36` |
| `fold₁` | `(k2 + 2814) a²` | 253.504333 | 253.504333 | `5.303728e-37` |
| `queries` | `H` | 133.624793 | 133.624793 | `6.485129e-01` |
| `residual` | `40 a` | 149.678072 | 149.678072 | `9.536743e-06` |
| `finalBatch` | `a` | 155.000000 | 155.000000 | `2.384186e-07` |
| `finalRounds` | `12 a` | 151.415037 | 151.415037 | `2.861023e-06` |

Totals:
- `H = 0.648512864 · 2^-133` (`-log₂ H = 133.624793` bits); Lean proves `H ≤ (659/1000) · 2^-133` (`Numbers.lean:45-53`).
- `∑_{i ∈ others} cost i = 0.036241770 · 2^-133` (`-log₂ = 137.786203` bits, dominated by `152009 a`); Lean proves `≤ (4/100) · 2^-133` (`Charges.lean:87-96`).
- `R = 0.684754634 · 2^-133` (`-log₂ R = 133.546341` bits); Lean proves `R ≤ (7/10) · 2^-133 < 2^-133` (`Charges.lean:98-110`). Using exact uniform atoms (`1/f`, `1/(f-p)`) gives the same `R` to six decimal places (`133.546341` bits).
- `J(1369) = 1,405,963 / 2^256` (`-log₂ = 234.576873` bits, `2.644323e-31 · 2^-133`), so `R + J(1369)` equals `2^-133.546341` to six decimal places.
- `Count.lean` components: `scan = 447`, `matrix 256 27 = 47,798,272`, `transfer = 210,372`, `operations (2^21) = 985,435,588`. Every value matches Lean exactly.

### 4.2 Zero-knowledge bound `charge Q U f`

With `U = 2^256`, `f = (2^31 - 1)^5`, `cap = 2^28`:
- `tail U = 8 · (3 / 2^256 + 29595 / 2^496)` → `-log₂ = 251.415037` bits.
- `8 · 3072 · rejected(U, f)^2` → `-log₂ = 221.156471` bits.
- `8 · 272 · atom(U, f)` → `-log₂ = 143.912537` bits.

| Query budget `Q` | `-log₂(oracle Q U)` | `-log₂(charge Q U f)` | `charge Q U f · 2^131` |
|---|---|---|---|
| `0` | 200.000000 | 143.912537 | `0.000129699707` |
| `2^64` | 163.000000 | 143.912535 | `0.000129699940` |
| `2^96` | 131.000000 | 130.999813 | `1.000129699707` |
| `2^112` | 115.000000 | 115.000000 | `65536.000129699707` |
| `2^120` | 107.000000 | 107.000000 | `16777216.000129699707` |
| `2^128` | 99.000000 | 99.000000 | `4294967296.000129699707` |

At `Q = 2^96`, `charge(2^96) · 2^131 = 1.000129699707 ≤ 1.00013 < 2^0.0002 = 1.000138639046`, matching `Composition.charge_le` and `Composition.strict_exponent` (`Composition.lean:125-151`) and `ZK128.md` (`130.999813` bits). At `Q = 2^96`, `oracle > 2^-131` (`Composition.leading`, `Composition.lean:162-171`), and the advantage exceeds `2^-128` once `Q > 2^99`. The arithmetic in both Lean packages is completely accurate.

---

## 5. Correspondence to `PROOF128.md` and `ZK128.md`

### 5.1 Soundness vs `PROOF128.md`

1. **Covered faithfully in Lean (Pass 3).** Field tower construction (`M, F, G`) and irreducibility of `X^5 - 2` and `X^2 - u`; Johnson list caps `(469, 460, 436)`; BCH+25 Thm 4.6 constants `(k0, k1, k2)`; backwards proximity lifting from 21 query samples through `Line₂` and `Line₁` to the circle (`Query.lean`, `Reconstruction.lean`); base-field descent on the 27 trace columns; affine-batch direction/discrepancy tests (`Opening.lean`, `Claims.lean`); OOD triple pinning (`OOD.lean`, `Claims.lean`); first and second fold degree-6 product sumchecks (`Product.lean`, `Claims.lean`); residual batching and 6-round final sumcheck (`QueryBinding.lean`); 10-round masked semantic sumcheck (`Semantic.lean`); cleared LogUp copy-link pole argument (`Copy.lean`); and the noncomputable extractor theorem (`Extraction.lean`, `Guarantee.lean`, `Registered.lean`).
2. **In `PROOF128.md` but NOT proved in Lean.**
   - Concrete Circle-STARK domain, twin-coset ordering, circle basis `A(x) + y B(x)`, and proof that V2's basis satisfies `Codes D` (our `SoundGeometry.lean` shows `Codes D` is satisfiable over `(M, F, G)` using `φ(X) = 8X^4 - 8X^2 + 1`, not V2's specific implementation encoding).
   - Concrete payment/Poseidon2 AIR, its degree bounds (`≤ 27` semantic, `≤ 24` copy, `≤ 7` kappa), `RowLayout`, and the automatic construction of `Tables` for V2's concrete AIR.
   - The Fiat–Shamir random-oracle reduction, Merkle commitment binding, SHA-256 biased modular-reduction samplers, the 16-try OOD rejection loop, and the 64-word query scan inside the transcript probability space (`FreshCampaign.lean` assumes per-trial independence and raw hash bounds and only wraps Pass 2).
   - The 256-bit historical-note Poseidon2 collision/preimage reduction (`165.17` bits / `2^-128` campaign budget in `PROOF128.md`) and adaptive choice of public statement.
   - Verification that the Rust verifier (`docs/v2-128/` overlays) implements `Accept`.

### 5.2 Zero-knowledge vs `ZK128.md`

1. **Covered faithfully in Lean.** Exact affine/surjective uniformity (`Uniform.lean`); exact linear-algebraic hiding of `priv` given `Pass` and `Good` (`Ranks.lean`, `Model.tape_bound`); unconditioned 8-attempt retry coupling (`Retry.lean`); exact 2-try rejection-sampler loss `(U % f / U)^2` over `8 * 3072` rows (`Sampler.lean`); averaged degree-270 `η`-root exception bound (`Exceptional.lean`); and total charge `< 2^-130.9998` for `Q ≤ 2^96` (`Composition.lean`).
2. **In `ZK128.md` but NOT proved in Lean.**
   - Random-oracle lazy-sampling, erasure, and programming proof (`before`, `after`, `count` are assumed verbatim in `Model.transcript`), including leaf-salt hiding, domain separation, and Merkle path simulation.
   - Concrete construction and rank verification of V2's four linear operators (`119×221` base trace, `254×817` helper, `416×744` spare-D, `600×3072` `O`), and construction of `det(R + η V)` as a degree-≤-270 polynomial in `η`.
   - The `tail U` sampler truncation derivation (`8 * (3/2^256 + 29595/2^496)`), the minor-vanishing rejection rate `δ < 0.061292` (giving `0.061292^8 < 2e-10`), the old modular-reduction `2655 d` comparison, the known-seed distinguishing gap `> 0.9387`, and the fresh-entropy/browser randomness assumption.
   - Any proof that the Rust prover and verifier match `real`, `sim`, `guard`, or `encode`.

---

## 6. Classified findings and verdict

### 6.1 Summary of findings

| ID | Classification | Scope | Citation | Finding |
|---|---|---|---|---|
| F1 | **CONFIRMED** | Soundness (Pass 2) | `Sound/Failure.lean:70-74`, `Sound/Record.lean:67-70` | Pass 2 has no verifier, no witness relation, and no extractor; `failure` is defined directly as the union of the 15 algebraic discrepancy events. It does not prove soundness of a verifier. |
| F2 | **NOT AN ISSUE** | Soundness (Pass 3) | `Sound/Decision.lean:157-165`, `Sound/Extraction.lean:118-129`, `Sound/Guarantee.lean:20-38` | Pass 3 defines meaningful, non-circular `Accept`, `extract`, `Valid`, and `Unexplained` events independent of `p` and `rowEvent`. Confirmed non-vacuous and jointly satisfiable over `(M, F, G)` by `Referee/SoundProbe.lean`. |
| F3 | **NOT AN ISSUE** | Soundness (BCH+25) | `Sound/Query.lean:33-35, 70-73` | `BCH25_Theorem_4_6` and constants `(k0, k1, k2)` accurately transcribe ECCC TR25-169 Thm 4.6 as recorded in `PROOF128.md:37-43` (with the same-set mutual CA quantifier). It remains an external unproved hypothesis in Lean. |
| F4 | **CONFIRMED** | Soundness (Concrete V2 gap) | `Sound/Reconstruction.lean:57-65`, `Sound/Extraction.lean:111-116`, `Sound/Registered.lean:17-30` | `Codes D`, `RowLayout`, and `Tables` are uninstantiated for Aspis V2's actual Circle-STARK domain, Poseidon2/payment AIR, semantic sumcheck, and LogUp copy constraints. `Prefixes.register` builds only the oracle/candidate slots of `p`; the polynomial tables are left to the caller. |
| F5 | **CONFIRMED** | Soundness (Sampler & RO gap) | `Sound/Transcript.lean:21-41`, `Sound/FreshCampaign.lean:44-115`, `Sound/Campaign.lean:52-61` | Pass 3 models the interactive uniform-coin IOP only (not SHA-256 biased draws, 16-try OOD rejection, 64-word query scan, Merkle binding, or Fiat–Shamir). `FreshCampaign` assumes per-trial product factorisation `Ω ≃ Tape × B` and raw hash bounds, and wraps Pass 2 rather than Pass 3. |
| F6 | **CONFIRMED** | Soundness (Extractor cost) | `Sound/Extraction.lean:118`, `Sound/Count.lean:15-30` | `Extraction.extract` is `noncomputable` (`Classical` + `invFun`), and `Count.lean` is a standalone arithmetic check not linked to `extract`. |
| F7 | **NOT AN ISSUE** | Soundness & ZK (Numerics) | `Sound/Charges.lean:23-110`, `ZK/Composition.lean:11-171` | Every numerical bound in both packages matches independent exact rational arithmetic (`R = 2^-133.546341 < 2^-133`; `charge(2^96) = 2^-130.999813 < 2^-130.9998`). |
| F8 | **CONFIRMED** | ZK (Assumed RO reduction) | `ZK/Model.lean:102-117` | `V2.ZK.transcript` takes `real` and `sim` as unconstrained distributions and assumes `before`, `uniform`, `after`, `count`, and `exceptional` directly. No random oracle, Merkle tree, leaf-salt hiding, or `Q`-query adversary is modelled in Lean; `sim` is not syntactically constrained to be witness-independent. |
| F9 | **CONFIRMED** | ZK (Degenerate guard & disconnected modules) | `ZK/Model.lean:95-115`, `ZK/Exceptional.lean:68-86`, `ZK/Ranks.lean:14-92` | `Model.transcript` does not invoke `Exceptional.publication_bound`, `Ranks.traces`/`helper`/`spareD`/`pass_of_ranks`, or `Retry.eight`, and none of V2's four concrete matrices is defined in Lean. As proved in `Referee/ZKProbe.lean:227-270`, an always-rejecting `guard` with `O = 0` (`¬ O.Pass`) and invalid `priv` satisfies `V2.ZK.transcript` vacuously. |
| F10 | **NOT AN ISSUE** | ZK (Core lemmas) | `ZK/Uniform.lean:19-45`, `ZK/Ranks.lean:97-155`, `ZK/Retry.lean:68-140`, `ZK/Sampler.lean:79-135`, `ZK/Model.lean:54-71` | The proved inner lemmas (affine uniformity, passing-tape hiding with hidden base noise `x`, unconditioned 8-attempt retry coupling, 2-try rejection-sampler loss, and averaged `η`-root exception bound) are mathematically sound and non-circular. |
| F11 | **PLAUSIBLE** | Soundness (Wiring polish) | `Sound/Guarantee.lean:74`, `Sound/Registered.lean:63` | `Guarantee.exact_fields` is not wired through `Registered.assemble`, and `Registered.registered_bound` is not specialised to `(M, F, G)` (demonstrated trivially composable in `Referee/SoundProbe.lean:865-889`). |

### 6.2 Verdict

- **What `docs/v2-128/lean/Sound/` establishes.** Conditionally on `BCH25_Theorem_4_6 G`, on an instantiation of `Codes D`, `RowLayout`, and `Tables` for a concrete AIR and coding geometry, and on uniform independent interactive verifier coins, Pass 3 (`Guarantee.exact_fields` and `Registered.registered_bound`) proves that for every adaptive IOP prover `P`, the probability of `Unexplained` (the verifier accepts while `extract` fails to return a valid base-field witness matching a `Solution`) is at most `R = 2^-133.546341 < 2^-133`. It does **not** establish non-interactive Fiat–Shamir soundness in the random oracle model, SHA-256 sampler security, Merkle binding, Poseidon2 collision/preimage security, or instantiation of `Codes`/`RowLayout`/`Tables` for Aspis V2's concrete circuit or Rust code.
- **What `docs/v2-128/lean/ZK/` establishes.** Conditionally on the unformalised oracle/Merkle/sampler hybrid hypotheses `before`, `uniform`, `after`, `count`, on `checks` (rank conditions), and on `exceptional` (`≤ 272 a`), `V2.ZK.transcript` proves `|yes (real.bind k) - yes (sim.bind k)| < 2^-130.9998` for `Q ≤ 2^96`. Its genuinely proved content consists of the inner statistical-hiding, 8-attempt retry-coupling, 2-try rejection-sampler, averaged root-loss, and real-arithmetic composition lemmas; it does **not** formalise the random-oracle erasure/programming reduction, the concrete V2 matrix ranks, `det(R + η V)`, or the Rust prover.

---

## 7. Independent verification receipts

All measurements below were taken sequentially, one file at a time, under Lean 4 / Mathlib v4.32.0 (`lake env lean -j1 -M6144`) from source revision `3284cf2507f27c55893798499b73c90812a47cc0`, with zero `sorry`, zero `native_decide`, zero swaps, and peak RSS well below 8 GiB.

- **Existing Lean corpus (`docs/v2-128/lean/Sound/*.lean`, 35 files; `docs/v2-128/lean/ZK/*.lean`, 7 files):** all 42 files exited `0`, peak RSS `≤ 2.78 GiB`, `0` swaps, axioms within `[propext, Classical.choice, Quot.sound]`. `python3 -B docs/v2-128/lean/Sound/quintic_certificate.py --check` exited `0`; `shasum -a 256 -c docs/v2-128/lean/ZK.sha256` passed `7/7`.
- **Referee probe files:**

| Target | Exit | Wall (s) | Peak RSS (GiB) | Swaps | `#print axioms` | SHA-256 |
|---|---|---|---|---|---|---|
| `docs/v2-128/lean/Referee/ZKProbe.lean` | 0 | 28.39 | 2.74 | 0 | `[propext, Classical.choice, Quot.sound]` | `07e8f2e86283471071b4c50b457a421c5f59a606ed3bece15edd028a0507dd2e` |
| `docs/v2-128/lean/Referee/SoundGeometry.lean` | 0 | 35.32 | 2.72 | 0 | `[propext, Classical.choice, Quot.sound]` | `e7266a19d1541eb794e55a68046a4394c4d14fac41d6a9e491cac05fde6aca67` |
| `docs/v2-128/lean/Referee/SoundProbe.lean` | 0 | 66.40 | 2.41 | 0 | `[propext, Classical.choice, Quot.sound]` | `798a5a3a3b648c9d8f0dcd6fa02a0245d604e2f0ecda0305c75c4eb79b391b5b` |
