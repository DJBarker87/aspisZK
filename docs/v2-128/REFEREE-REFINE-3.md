# Independent Referee Report: V2 Verifier Refinement (Passes 4 to 7)

## Verdict

**FAIL (blocking composition defects)** on the headline refinement claim of `V2.Refine.OnlineProof.emitted_accepts_v2` in `docs/v2-128/refine/TopForward.lean`. **PASS** on the isolated pure-function arithmetic refinements of `AspisV2/Funs.lean` (SHA-256 `d43f85478bf9f511`, rewritten SBF ELF `86bd5702`, `V2-PIN-1`) and on the 48-function stateless hash-order dispatch proofs in passes 5 to 7.

Two blocking defects prevent `emitted_accepts_v2` from composing with the refereed V2 soundness theorem `V2.Sound.Geom.v2_online_byteOracle`. First, the geometry hypotheses of `emitted_accepts_v2` contradict the soundness model's code hypothesis `Codes D` for every geometry `D`, and specifically fail at `v2Geometry` because `v2Geometry.inv₀` includes the stereographic factor `(1 + t^2)^512` whereas `GeometryLineMatch` requires the unscaled map `circleInvMap`. Second, `emitted_accepts_v2` explicitly assumes `QueryOrderAligned` as hypothesis 15 (`hQueryOrder`), which holds for only one of the `21! = 51,090,942,171,709,440,000` possible orderings of the 21 queried fibres and fails on real V2 proofs. Beyond those two defects, `emitted_accepts_v2` proves acceptance only for the verifier's own deterministic call trace under assumed trace hygiene (`TraceConditions` and `LeafInjective`) rather than transporting an adaptive `Q`-query adversary log from `Exchange.byteRun`, and it compiles against the five-definition `FunsExternal.lean` template where four Rust standard-library properties and `try_reserve_exact` remain external hypotheses or axioms. Target not yet established: end-to-end refinement from the translated verifier to `v2_online_byteOracle`, reverse-direction completeness, the host-to-SBF syscall boundary, and the on-chain adapter and pool checks remain open.

All arithmetic lemmas, all 48 hash-order dispatch modules, `TopForward.lean`, `Geom/Soundness.lean`, and the independent referee probe file `docs/v2-128/refine/Referee/Refine3Probe.lean` were compiled single-file from scratch on `BUILD_HOST` under capped zero-swap scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`) with zero `sorry`, zero `native_decide`, and zero unexpected axioms. Measured build metrics, proved theorems, and estimated impact are reported separately below.

---

## Check 1: Full Statement and Hypothesis Inventory of `emitted_accepts_v2`

Running `#check @V2.Refine.OnlineProof.emitted_accepts_v2` inside `docs/v2-128/refine/Referee/Refine3Probe.lean` produces the following exact Lean 4.36 type signature:

```lean
@emitted_accepts_v2 :
  ∀ {D : Geometry M F G} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24}
    {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest},
    SHA H →
    GeometryLineMatch D →
    QueryBasisMatch D →
    CircleBasisMatch D →
    ∀ (layout : Layout M F G Bytes),
      LayoutOpeningMatch layout →
      ∀ (pay : Payment.Public) (env : Envelope),
        PublicMatch pub o (publicBytes pay env) →
        StatementMatch pub pay.toStatement →
        (∀ (n : Usize), ↑n ∈ [120, 64, 60] → Reservation n) →
        SliceContents →
        ArrayMapWiden →
        ArrayMapFactor →
        SliceAsChunks →
        TraceConditions (history H (Requests pub o b s H))
          (Requests pub o b s H).reverse.length →
        LeafInjective (history H (Requests pub o b s H)) →
        (∀ (ks : List Bytes) (r : Values),
          ks = Requests pub o b s H →
          Source H pub o b s ks r →
          ∀ (l : List (Fin ks.reverse.length))
            (log : Run.Recorded (history H ks) basisF l)
            (stops : Stops) (z : Digest),
            OnlineProof.Reader H ks (bytes ↑b) (publicBytes pay env) r l log stops z →
            ∀ (success : ∀ (i : Test),
                (Online.readCoins basisF D (OnlineProof.v2Packing D)
                  (history H ks) log i).isSome = true)
              (leaves : Leaves Bytes),
              LeavesAt (bytes ↑b) r.lines leaves →
              QueryOrderAligned D
                (packet D (history H ks)
                  (Online.attempt basisF D (OnlineProof.v2Packing D)
                    (history H ks) log success leaves))
                r) →
        verify_unobserved_with_slices sha pub o b s = Result.ok (core.result.Result.Ok ()) →
        ∃ ps r,
          have ks := List.map keyBytes ps;
          let t := history H ks;
          Executes
            (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices pub o b s)
            ps (Result.ok (core.result.Result.Ok ())) ∧
          ks = Requests pub o b s H ∧
          Source H pub o b s ks r ∧
          ∃ l, ∃ (log : Run.Recorded (history H ks) basisF l),
            ∃ stops z,
              OnlineProof.Reader H ks (bytes ↑b) (publicBytes pay env) r l log stops z ∧
              ∃ (success : ∀ (i : Test),
                  (Online.readCoins basisF D (OnlineProof.v2Packing D) t log i).isSome = true),
                ∃ leaves,
                  have a := Online.attempt basisF D (OnlineProof.v2Packing D) t log success leaves;
                  Read basisF D (inRounds basisF D (OnlineProof.v2Packing D)) t
                    (Sequential.claim D layout t a) ∧
                  ordered t (script log) ∧
                  Online.accepted basisF D (OnlineProof.v2Packing D) layout
                    t log success leaves pay env (bytes ↑b) r.claims stops
```

The worker claim that only the caller-input boundary `hStmt : StatementMatch pub pay.toStatement` remains is false. Expanding every structure and predicate yields 16 propositional hypotheses, listed in the table below.

| # | Hypothesis | Internal fields and meaning | Audit status |
|---|---|---|---|
| 1 | `h : SHA H` | `∀ parts, sha.digest parts = ok (H (flatten parts))` and `digest_into` matches `H` | Legitimate oracle boundary, fixed deterministic `H` (not random-oracle `byteRun`) |
| 2 | `hGeoD : GeometryLineMatch D` | `D.b = algebraMap M F`, `D.e = algebraMap F G`, `D.inv₀ = circleInvMap`, `D.inv₁ = lineInvMap` | **Blocking defect**: false at `v2Geometry` and provably incompatible with `Codes D` for every `D` |
| 3 | `hBasis : QueryBasisMatch D` | `∀ j t, (D.line.poly (Pi.single j 1)).eval (D.e t) = D.e (queryLagrange j t)` | Holds at `v2Geometry` (proved in `Refine3Probe.lean`) |
| 4 | `hCircle : CircleBasisMatch D` | `∀ t i, Payment.oodWeight D t i = D.e (circleOodWeight t (number i))` | Holds at `v2Geometry` (proved in `Refine3Probe.lean`), but contradicts `hGeoD` under `Codes D` |
| 5 | `hLay : LayoutOpeningMatch layout` | `layout.c1`, `layout.c2` decode raw `c1`/`c2` leaf bytes directly via `quad`/`extWord`, and `layout.p` decodes `f0`..`f3` | Holds at `v2Layout` (proved in `Refine3Probe.lean`), reflecting the same unscaled wire convention that breaks `Codes v2Geometry` |
| 6 | `inputs : PublicMatch pub o (publicBytes pay env)` | Canonical public-input byte slice matches `publicBytes pay env` (either `o = some c` or `canonical_public_slices pub = ok c`) | Caller-input boundary; leaves `Payment.validate pay = some pay.toStatement` outside `verify_unobserved_with_slices` |
| 7 | `hStmt : StatementMatch pub pay.toStatement` | Exact equality of all 16 statement fields (`noteRoot`, `inNull0`, `inNull1`, `outCm0`, `outCm1`, `withdrawLo`, `withdrawHi`, `feeLo`, `feeHi`, `assetId`, `domainSep`, `bindingLo`, `bindingHi`, `changeActive`, `changeMask`, `publicMask`) | Legitimate caller-input boundary; jointly satisfiable on realistic non-trivial V2 data (`probe_statementMatch_realistic_nonvacuity`) |
| 8 | `alloc : ∀ n, n.val ∈ [120, 64, 60] → Reservation n` | `Vec.try_reserve_exact` on an empty `Vec Quintic` succeeds and preserves empty contents | Aeneas allocator axiom boundary; note `n = 120` is never used inside `TopForward.lean` (only `60` and `64` are used) |
| 9 | `hSlice : SliceContents` | `Vec.as_slice` returns a slice with the same element list | Discharged under the 9-def `library4.py` template (`StdSemantics.slice_contents`), left explicit here because `TopForward` compiles against the 5-def `library.py` template |
| 10 | `hMap : ArrayMapWiden` | `Array.map` on `Array Quintic 3` applies `f` elementwise | Discharged under `library4.py` (`StdSemantics.three_maps`), left explicit in `TopForward` |
| 11 | `hMapF : ArrayMapFactor` | `Array.map` on `Array F 4` applies `f` elementwise | Discharged under `library4.py` (`StdSemantics.factors_map`), left explicit in `TopForward` |
| 12 | `hChunks : SliceAsChunks` | `Slice.as_chunks 30` splits a 90-element `Slice Quintic` into three 30-element chunks | Discharged under `library4.py` (`StdSemantics.chunk_rows`), left explicit in `TopForward` |
| 13 | `trace : TraceConditions (history H ks) ks.reverse.length` | Three fields: `separate` (no leaf key equals any transcript key), `earlier` (each transcript round occurs before its successor), `unique` (every queried digest key appears once in the prefix) | Unproved deterministic trace assumption; corresponds to collision-avoidance events whose probability must be bounded inside `byteRun` rather than assumed per instance |
| 14 | `hLeaf : LeafInjective (history H ks)` | Any two leaf keys in the history with equal `H` digest are equal | Unproved collision-resistance assumption on `H`; trivially falsified by any collision (`probe_leafInjective_falsified_by_collision`) and must be bounded in `byteRun` |
| 15 | `hQueryOrder` | For every reader trace, `QueryOrderAligned D (packet D ...) r`, i.e., `∀ i : Fin 21, IOP.index D m a.w i = r.lines i` | **Blocking defect**: unproved restatement of index-order alignment; fails on `21! - 1` of `21!` scan orders and on real V2 proofs |
| 16 | `ok` | `verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())` | Verifier acceptance hypothesis |

Two further boundary observations belong here. First, `TopForward.lean` does not prove `Payment.validate pay = some pay.toStatement`; in `Online.accepted` that check appears only through `Payment.completeAir pay.toStatement D` and the caller must still check `Payment.validate` (and the release adapter/pool checks) separately. Second, `emitted_accepts_v2` never asserts `Codes D`, `RO.Paths layout`, or `Exchange.byteRun`, which is why the contradiction between `hGeoD`, `hCircle`, and `Codes D` went undetected when `TopForward.lean` compiled.

---

## Check 2: The 48 Hash-Order Programs

An independent static scan of the pinned `AspisV2/Funs.lean` (SHA-256 `d43f85478bf9f511`, 1,180 top-level definitions) confirms that 499 definitions are reachable from `verify_unobserved_with_slices`. Exactly zero reachable functions call `solana_sha256_hasher.hashv` directly outside `SolanaDigest.digest` and `SolanaDigest.digest_into` (the only other `hashv` caller in the crate, `r1_pool_adapter_w24.sol_hash`, is unreachable from `verify_unobserved_with_slices`), and exactly 48 reachable definitions take or mention a `Digest32` dictionary. All 48 are `f5w24_*` functions, and all 48 appear one-to-one across the three pass-5 families:

1. `Explicit*.lean` writes each translated body as an explicit `Program` tree (`Explicit.<fn>`) and proves `exact_<fn> : Explicit.<fn> = Code.<fn> := rfl` against the `Reify.lean` output.
2. `Dispatch*.lean` proves `dispatch_<fn> (handler : Handler) : (Code.<fn>).run handler = <emitted> (dispatch handler)` inside the Lean kernel for every stateless handler `handler : Parts → Result Block`.
3. `Host*.lean` and `Observed*.lean` instantiate `handler` at the host oracle `H` and extract the ordered request list (`Calls.lean`, `Requests.lean`, `OracleVerifier.lean`, `FaultOrder.lean`).

Because `dispatch_<fn>` is proved inside Lean for a universally quantified `handler : Parts → Result Block` rather than for a single fixed function `H`, no trusted metaprogram is involved. Any misordered call, dropped call, or altered input slice across distinct keys can be separated by an adversarial handler that fails on the first unexpected key, as demonstrated by `FaultOrder.trailing_fault_order` and independently checked in `Refine3Probe.lean` (`probe_explicit_dispatch_arbitrary_handler` and `probe_trailing_fault_order`).

Two scoped residuals remain in the pass-5 dispatch layer:

1. **Duplicate-key blindness of stateless `Handler`.** Because `Program.run` evaluates a stateless function `handler : Parts → Result Block` on each `digest parts` node, two programs that query the exact same `parts` once versus twice have identical `.run handler` behaviour for every `handler`, yet produce different `Executes` logs (`[parts]` versus `[parts, parts]`). `Refine3Probe.lean` formalises this separation in `probe_stateless_handler_misses_duplicate_key` (with zero `sorry`). As `REFINE.md` acknowledges, eliminating this residual would require proving equality against a stateful or logging interpreter, though `Explicit*.lean` lets a reader verify by direct inspection of the 48 `Program` terms (and `check_histories.py` confirms 44 digest expressions across the 48 bodies) that no spurious duplicate digest nodes were inserted.
2. **Import-cone separation of `ExplicitVerifier.lean`.** `TopForward.lean` concludes `Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ()))` without importing `ExplicitVerifier.lean`. The bridge `exact_verify_unobserved_with_slices : Explicit.verify_unobserved_with_slices = Code.verify_unobserved_with_slices := rfl` lives in `ExplicitVerifier.lean`, which we compiled in the same clean-room run (`2.40 s`, `4,160,588 KiB`, exit 0).

---

## Check 3: `QueryOrderAligned` (`enumSet` versus Transcript Scan Order)

### Presence in the headline theorem

`QueryOrderAligned` is explicitly assumed as hypothesis 15 (`hQueryOrder`) of `emitted_accepts_v2` (`TopForward.lean:160-166`). Its definition in `QueryOrder.lean` requires that for every `i : Fin 21`, the model's `i`-th query fibre `IOP.index D m a.w i` equals the verifier's `i`-th transcript-scan fibre `r.lines i`.

### Classification: model bug

Tracing the mismatch through the codebase establishes that the defect sits in the soundness model specification, whereas the Rust prover and verifier are mutually consistent:

- The Rust prover and the Rust verifier (`AspisV2/Funs.lean`) both iterate the 21 queried fibres in the exact order in which the Fiat-Shamir transcript sampler draws distinct indices from `0 .. 2^21 - 1`, and they fold the 21 query rows against powers `rho^0, rho^1, ..., rho^20` of the residual batching challenge in that same scan order.
- In the soundness model, `Sound/Sampler.lean` defines the query sample space as unordered 21-element subsets (`Sample = Finset.powersetCard 21 Finset.univ`), and `P10/Prefix.lean` (`Partial.scan`) discards the transcript draw order by collecting the 21 drawn fibres into a `Finset`.
- Later, `Sound/Decision.lean:125-133` needs an ordered 21-tuple to form the residual polynomial `∑_{i : Fin 21} rho^i * v_i`. Because `Sample` has forgotten the draw order, `Decision.lean` reconstructs an arbitrary order noncomputably via `enumSet : (s : Sample) → Fin 21 ↪ Line₁` built from `Fintype.equivFinOfCardEq`.

### Impact on soundness versus impact on refinement

This defect has **no effect on the classical soundness theorem**. In the actual protocol, the Fiat-Shamir query draw produces an ordered 21-tuple of distinct fibres `(Fin 21 ↪ Line₁)` strictly before the residual challenge `.residual` (`rho`) is sampled. The forgetful map from ordered 21-tuples of distinct fibres to unordered 21-element subsets is exactly `21!`-to-1 and uniform. Therefore:

1. The probability that all 21 distinct fibres land inside any bad subset `S ⊆ Line₁` is identical for ordered distinct 21-tuples and unordered 21-sets: `|S|! / (|S| - 21)!` divided by `N! / (N - 21)!` equals `C(|S|, 21) / C(N, 21)`.
2. Conditioned on the fixed ordered 21-tuple `(u_0, ..., u_20)` committed before `rho` is drawn, the residual batching polynomial `∑_{i=0}^{20} rho^i (v_i - v'_i)` is still a nonzero polynomial of degree at most 20 in `rho` whenever any coordinate `i` differs, so the degree-20 Schwartz-Zippel bound is unchanged.
3. The numeric bound `R` and the byte-oracle bound `Q * (RO.factor * readLimit) + J Q` remain verbatim identical if `Sample` is changed from unordered `powersetCard 21` to ordered distinct 21-tuples `Fin 21 ↪ Line₁` (with `P10/Prefix.lean` retaining the ordered draw list and `Sound/Decision.lean` using that ordered tuple directly in place of `enumSet`).

For the **refinement claim as currently stated**, however, `hQueryOrder` is fatal. In `Refine3Probe.lean` we prove three results (standard Lean axioms only):

- `probe_queryOrderAligned_fails_on_swap`: swapping coordinates `0` and `1` of any aligned 21-tuple preserves injectivity and the underlying 21-set while falsifying `QueryOrderAligned`.
- `probe_queryOrderAligned_unique_among_21_factorial`: among all `21!` permutations of an aligned scan order, only the identity permutation satisfies `QueryOrderAligned` (`probe_21_factorial_value` certifies `21! = 51,090,942,171,709,440,000`).
- `probe_real_spl_withdrawal_21_queries`: inspecting the real pinned `V2-PIN-1` proof `SPL-withdrawal-fee37` (SHA-256 `9de68aead78387d9`, `65,372` bytes) yields 21 distinct scan-order query indices `[108758, 1910237, 357376, 593939, 170299, 1091331, 1378071, 501321, 1134684, 295698, 1704393, 1512755, 1206481, 1865755, 771177, 768814, 1337545, 759485, 2065597, 1336305, 999014]`, which are unsorted (`108758 < 1910237 > 357376`) and have `1 / 21!` probability of matching any canonical ordering such as `enumSet`.

---

## Check 4: Target Model Alignment (`Run.Online.accepted` at `v2Geometry` and `v2Layout`)

### What aligns cleanly

`TopForward.lean` imports `V2.Sound.RO.Exchange.Strict.Run.Online.accepted` directly from `docs/v2-128/lean436/P10/Sequential.lean`. Independent execution of `docs/v2-128/lean436/check_statements.py` confirms that all 175 ported modules in `lean436/` preserve all 965 definitions, 1,071 theorems, and 21 instances byte-identically from the Lean 4.32.0 soundness tree `docs/v2-128/lean/` (152 files byte-identical, 23 proof-only edits). No legacy `Model.lean`, `ScanModel.lean`, or duplicated `V2.Sound` definitions enter `TopForward.lean`'s 539-module import cone.

Moreover, `Refine3Probe.lean` proves four positive alignment facts at the concrete V2 soundness parameters `(v2Geometry, v2Layout)` from `Geom/Soundness.lean` (all using only `[propext, Classical.choice, Quot.sound]`):

1. `probe_byteOracle_accepts_basisF_and_v2Packing`: `Online.byteOracle` directly accepts `TopForward`'s computable `basisF` and `OnlineProof.v2Packing v2Geometry`, establishing the exact same bound `Q * (RO.factor * readLimit) + J Q` with `RO.factor - 1 < 2^-95` and `RO.factor * readLimit < R`.
2. `probe_queryBasisMatch_v2Geometry`: `QueryBasisMatch v2Geometry` holds.
3. `probe_circleBasisMatch_v2Geometry`: `CircleBasisMatch v2Geometry` holds.
4. `probe_layoutOpeningMatch_v2Layout`: `LayoutOpeningMatch v2Layout` holds.

### Critical refutation: `emitted_accepts_v2` is provably incompatible with `Codes D`

Despite those four positive matches, `emitted_accepts_v2` **cannot be instantiated at `v2Geometry`**, and in fact **cannot be instantiated at any geometry `D` satisfying `Codes D`** (which `Online.byteOracle` requires). We proved both statements inside `Refine3Probe.lean` using only standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

1. **Concrete refutation at `v2Geometry` (`probe_not_geometryLineMatch_v2Geometry`).** `v2Geometry.inv₀ u` multiplies each wire leaf `B s` by the stereographic denominator `ds(u, s) = (1 + tNode(u, s)^2)^512` before applying the circle inverse butterfly, whereas `GeometryLineMatch` requires `D.inv₀ = circleInvMap` (which omits `ds(u, s)`). At fibre `u = (0, 0)` and lane `s = 0`, we compute `(1 + tNode((0, 0), 0)^2)^512 = 1,056,646,027 ≠ 1` in `M31`, which separates `v2Geometry.inv₀ (0, 0)` from `circleInvMap (0, 0)` on the unit basis vector `Pi.single 0 1`. Likewise, all 21 queried fibres of the real pinned `SPL-withdrawal-fee37` proof have `(1 + t^2)^512 ≠ 1` in `M31` (`probe_real_spl_withdrawal_21_queries`, with the first five values `1682683248, 2003102502, 1331794385, 1538472633, 622161696`). This independently confirms and extends Finding 1 of `docs/v2-128/REFEREE-GEOM.md`.
2. **Universal impossibility (`probe_no_codes_satisfies_emitted_accepts_v2`).** We proved:
   ```lean
   theorem probe_no_codes_satisfies_emitted_accepts_v2 :
       ∀ D : Geometry M F G, Codes D → GeometryLineMatch D → CircleBasisMatch D → False
   ```
   The proof is purely algebraic. Because `CircleBasisMatch D` fixes `Payment.oodWeight D t i = D.e (circleOodWeight t (number i))` on all `p^5 > 1024` points `t : F`, and `Codes.first.upper` bounds the degree of each basis polynomial `D.circle.poly (Pi.single i 1)` by `1024`, polynomial uniqueness forces `D.circle.poly (Pi.single i 1) = (circleBasis G).poly (Pi.single i 1)` for every row `i`. Evaluating the basis vectors `c₀ = Pi.single ((0, 0), 0) 1` and `c₂ = Pi.single ((0, 0), 2) 1` at the fibre nodes `D.nodes.x (u, s) = toG (D.t (u, s))` gives `d_s = (1 + t_s^2)^512` and `d_s * x_s` where `x_s = (1 - t_s^2) / (1 + t_s^2)`. Applying `Codes.first.localEval` with `D.inv₀ = circleInvMap` on `c₀` at `j = 1, 2, 3` forces `d_0 = d_1 = d_2 = d_3`; applying it on `c₂` at `j = 0, 3` forces `x_2 = -x_0`. From `x_2 = -x_0` we obtain `t_0^2 * t_2^2 = 1`, hence `1 + t_2^2 = (1 + t_0^2) / t_0^2`, and substituting into `d_2 = d_0` yields `t_0^1024 = 1` for every fibre `u : Line₁`. Because `Codes D` forces all `2^21` nodes `D.t (u, 0)` to be distinct (`distinctNodes`), the polynomial `X^1024 - 1` over the field `M = M31` would have `2^21` distinct roots, contradicting `2^21 > 1024`.
3. **Why `TopForward.lean` compiled anyway (`probe_geometry_hyps_only_sat_without_Codes`).** We construct `unscaledV2Geometry = { v2Geometry with inv₀ := circleInvEquiv }` and prove it satisfies `GeometryLineMatch`, `QueryBasisMatch`, and `CircleBasisMatch`, together with `¬ Codes unscaledV2Geometry`. Omitting `Codes D` from `emitted_accepts_v2` left the theorem satisfiable only on non-`Codes` geometries to which `Online.byteOracle` does not apply.

### Root cause and remediation

The root cause sits in the wire-layout interface of `P4/Paths.lean` and `Geom/Soundness.lean`. In `P4/Paths.lean`, the decoding maps `RO.Layout.c1` and `RO.Layout.c2` take only a `Lane` and raw leaf `Bytes`, without the fibre index `u : Line₁`. Consequently `v2Layout` cannot multiply raw leaf evaluations by the fibre-dependent stereographic factor `ds(u, s) = (1 + tNode(u, s)^2)^512` when building the `Messages` object passed to `D.inv₀`. Moving `ds(u, s)` from `v2Geometry.inv₀` into a fibre-indexed `RO.Layout.c1 u s` and `RO.Layout.c2 u s` restores the exact wire format verified by Rust ELF `86bd5702`, keeps `Codes v2Geometry` valid (with `v2Geometry.inv₀` absorbing `ds(u, s)^-1` cancelled by `v2Layout`'s `ds(u, s)` multiplication, or equivalently passing raw wire bytes into `v2Layout` that outputs scaled `Messages` into `v2Geometry.inv₀`), and requires zero changes to the Rust verifier.

### Campaign transport gap (`byteRun` versus deterministic verifier trace)

Even after `Codes D` and `QueryOrderAligned` are repaired, `emitted_accepts_v2` does not yet link to `v2_online_byteOracle` (`Geom/Soundness.lean`). `v2_online_byteOracle` bounds `Online.wireFailure` over an adaptive `Q`-query adversary log `Exchange.byteRun u Q [] y`, whereas `emitted_accepts_v2` constructs a verifier-only history `Refine.history H (Requests pub o b s H)` for a single fixed function `H` under deterministic hypotheses `TraceConditions` and `LeafInjective`. Closing the end-to-end chain requires embedding the verifier's calls as a suffix/subtrace of the adversary's `byteRun` log (or proving that verifier acceptance under `y` implies `Online.wireFailure` on `byteRun u Q [] y` whenever the collision/ordering bad events in `J Q` do not occur).

---

## Check 5: Clean-Room Recompilation, Probes, `#print axioms`, and Reproducibility

### Pre-flight and environment

- `bash docs/v2-128/pin_check.sh .` on branch `v2-128-refref3` (`2053c51eeef`): **28 passed, 0 failed**.
- Build-host toolchain (`BUILD_HOST`): Lean `4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`), `Aeneas.olean` SHA-256 `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608`.
- Strict13 extraction files matched `docs/v2-128/refine/extract/lean.sha256` (`AspisV2/Funs.lean` `d43f85478bf9f511`, `AspisV2/Types.lean` `fd567f06e073`, `AspisV2/TypesExternal.lean` `0319aaf1b8ec`, raw `AspisV2/FunsExternal.lean`), and `library.py` produced `AspisV2/FunsExternal.lean` SHA-256 `ba86a34a4948ed7fda35c96a69ba1240c9ac4a52692f5894ad236b4a70b7e29e`.
- `quintic_certificate.py --check` passed; `check_histories.py` passed (48 bodies, 44 digest expressions).
- Static keyword scan across `docs/v2-128/refine/` and `docs/v2-128/lean436/` (excluding `Referee/`): zero occurrences of `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `unsafe`, `@[implemented_by`, or `@[extern` outside comments.

### Clean-room 539-module single-file recompilation (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`)

Every module in the exact topological import cone of `TopForward`, `Geom.Soundness`, `ExplicitVerifier`, `DispatchVerifier`, `OracleVerifier`, and `FaultOrder` was compiled single-file from scratch on `BUILD_HOST` with `lean -j1 -M7000 -DElab.async=false` in individual `systemd-run --user --scope` cgroups with `MemorySwapMax=0`. All **539 / 539** modules exited with status `0` and `0` swaps, with cumulative wall time **1,853.71 s** and overall peak RSS **5,512,480 KiB** (`HostVerifier.lean`). Selected key targets (source revision `2053c51eeef`):

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (12 hex) |
|---|---:|---:|---:|---:|---|
| `AspisV2/TypesExternal.lean` | 0 | 1.51 | 1,451,884 | 0 | `0319aaf1b8ec` |
| `AspisV2/Types.lean` | 0 | 5.09 | 1,706,128 | 0 | `fd567f06e073` |
| `AspisV2/FunsExternal.lean` (5-def `library.py`) | 0 | 1.55 | 1,476,636 | 0 | `ba86a34a4948` |
| `AspisV2/Funs.lean` | 0 | 76.24 | 4,177,416 | 0 | `d43f85478bf9` |
| `P10/Sequential.lean` | 0 | 4.66 | 3,627,736 | 0 | `80dc3aa32832` |
| `Geom/Codes.lean` | 0 | 4.31 | 3,630,100 | 0 | `dbb235b20b03` |
| `Geom/Soundness.lean` | 0 | 3.30 | 3,634,380 | 0 | `5fc691756633` |
| `ExplicitState.lean` (slowest module) | 0 | 82.74 | 4,240,968 | 0 | `f0f288e48c00` |
| `ExplicitVerifier.lean` | 0 | 2.40 | 4,160,588 | 0 | `a604250185e9` |
| `DispatchVerifier.lean` | 0 | 1.92 | 4,144,452 | 0 | `e800f26233a1` |
| `HostVerifier.lean` (highest RSS) | 0 | 17.19 | 5,512,480 | 0 | `9038ff41993e` |
| `OracleVerifier.lean` | 0 | 2.87 | 4,119,660 | 0 | `4fc8255ba4a8` |
| `FaultOrder.lean` | 0 | 2.38 | 4,126,296 | 0 | `28a51d129486` |
| `LineSumsRefine.lean` | 0 | 15.02 | 4,452,264 | 0 | `694c7fd024d3` |
| `SelectorsRefine.lean` | 0 | 20.50 | 4,493,300 | 0 | `7a2653b20bbe` |
| `PoseidonQuadRefine.lean` | 0 | 17.20 | 4,395,676 | 0 | `1d5c4d9b9c24` |
| `SemanticPackedRefine.lean` | 0 | 68.50 | 5,193,244 | 0 | `7d9aeaaae37a` |
| `CopyPairRefine.lean` | 0 | 50.61 | 5,311,784 | 0 | `7ca0a05229e8` |
| `TerminalRefine.lean` | 0 | 5.04 | 4,291,772 | 0 | `78bbd5bac271` |
| `TopForward.lean` | 0 | 4.75 | 4,266,764 | 0 | `de51a6a79a46` |
| `Referee/Refine3Probe.lean` (new referee file) | 0 | 9.25 | 4,353,276 | 0 | `9e8144494374` |

### Independent 9-def `library4.py` / `StdSemantics.lean` check

In a separate clean directory on `BUILD_HOST`, applying `docs/v2-128/refine/library4.py` produced `AspisV2/FunsExternal.lean` SHA-256 `85c5228cd0f162fb8d6776dfd987ba3da97436faf6a0a536e7dfa7dce01f2633`. Single-file compilation in `6G/8G` zero-swap scopes succeeded for `AspisV2/TypesExternal.lean` (`1.13 s`, `1,461,408 KiB`), `AspisV2/Types.lean` (`4.51 s`, `1,760,140 KiB`), `AspisV2/FunsExternal.lean` (`1.31 s`, `1,498,448 KiB`), `AspisV2/Funs.lean` (`82.85 s`, `4,221,888 KiB`), and `StdSemantics.lean` (`1.32 s`, `2,703,156 KiB`), all exit `0`, `0` swaps. All five theorems in `StdSemantics.lean` (`slice_contents`, `three_maps`, `factors_map`, `chunk_rows`, `scratch_drop`) depend solely on `[propext, Classical.choice, Quot.sound]`. Thus four of the stdlib hypotheses of `emitted_accepts_v2` plus `core.mem.drop` genuinely discharge under `library4.py`, though `TopForward.lean` itself was built against `library.py` and `try_reserve_exact` remains axiomatic under both templates.

### `#print axioms` audit

`#print axioms V2.Refine.OnlineProof.emitted_accepts_v2` outputs exactly twelve identifiers, matching `docs/v2-128/refine/pass7-r4-axioms.tsv`:

```text
[propext, Classical.choice, Quot.sound,
 solana_hash.Hash, solana_sha256_hasher.hashv, solana_hash.Hash.to_bytes,
 alloc.collections.TryReserveError, core.mem.drop,
 alloc.vec.Vec.as_slice, alloc.vec.Vec.try_reserve_exact,
 core.array.Array.map, core.slice.Slice.as_chunks]
```

In `Referee/Refine3Probe.lean`, every mathematical refutation and model-alignment probe (`probe_queryBasisMatch_v2Geometry`, `probe_circleBasisMatch_v2Geometry`, `probe_layoutOpeningMatch_v2Layout`, `probe_not_geometryLineMatch_v2Geometry`, `probe_no_codes_satisfies_emitted_accepts_v2`, `probe_geometry_hyps_only_sat_without_Codes`, `probe_byteOracle_accepts_basisF_and_v2Packing`, `probe_queryOrderAligned_fails_on_swap`, `probe_queryOrderAligned_unique_among_21_factorial`, `probe_21_factorial_value`, `probe_real_spl_withdrawal_21_queries`, `probe_statementMatch_realistic_nonvacuity`, and `probe_leafInjective_falsified_by_collision`) uses only `[propext, Classical.choice, Quot.sound]` (or `[propext, Quot.sound]`), with zero `sorryAx`. The dispatch and fault-order probes (`probe_explicit_dispatch_arbitrary_handler`, `probe_stateless_handler_misses_duplicate_key`, `probe_trailing_fault_order`) use only the expected Aeneas external declarations.

### Minor reproducibility defect and probe memory-cap log

Running `docs/v2-128/refine/port.py` on a clean checkout writes `Cells.lean` and then aborts with `ValueError: ClockExcerpt.lean` because seven leftover pass-5/6 excerpt files (`ClockExcerpt.lean`, `ExternalModel.lean`, `InternalConstants.lean`, `InternalRound.lean`, `ParseRows.lean`, `ProbeRead.lean`, `ResidualModel.lean`) remain in `docs/v2-128/refine/` and still contain `namespace V2.Sound`. None of those seven files enters `TopForward.lean`'s import cone, so this does not affect compiled proofs, but `port.py` is broken on clean replay until those legacy files are removed or excluded.

Per `AGENTS.md` Rule 5, four early drafts of `Referee/Refine3Probe.lean` hit the `7,000 MiB` Lean memory limit (`exit 134` at `7.17 GiB` RSS, `0` swaps, `19 to 27 s`). Isolating the offending declarations showed that `decide` on `21!` and `ZMod p` and `linear_combination` unfolding `let d := (1 + t^2)^512` expanded 513-term polynomials in the kernel. Replacing `decide` with symbolic `norm_num` and introducing opaque bindings `obtain ⟨d, hd_def⟩` reduced `Refine3Probe.lean` to `9.25 s`, `4,353,276 KiB` RSS, `0` swaps, and `0` warnings without raising any cap.

---

## Provenance and Missing Obligations

- **Repository state audited**: branch `v2-128-refref3`, commit `2053c51eeef5da2c95d37d0c45ffb9b76f3e4adf` (`V2-PIN-1`, `AspisV2/Funs.lean` `d43f85478bf9f511`, ELF `86bd5702`).
- **New referee files**: `docs/v2-128/refine/Referee/Refine3Probe.lean` (`9e8144494374`) and this report `docs/v2-128/REFEREE-REFINE-3.md`.
- **Missing obligations before forward refinement composes with `v2_online_byteOracle`**:
  1. Index `RO.Layout.c1` and `RO.Layout.c2` in `P4/Paths.lean` and `Geom/Soundness.lean` by `Line₁` so `v2Layout` multiplies raw wire leaf bytes by `(1 + tNode(u, s)^2)^512`, and prove `emitted_accepts_v2` directly at `(v2Geometry, v2Layout)` with `Codes v2Geometry` and `RO.Paths v2Layout` instantiated (eliminating `GeometryLineMatch` as an unconstrained hypothesis).
  2. Replace unordered `Sample = powersetCard 21` and noncomputable `enumSet` in `Sound/Sampler.lean`, `Sound/Decision.lean`, `P5/Packing.lean`, and `P10/Prefix.lean` with ordered distinct 21-tuples `Fin 21 ↪ Line₁` matching transcript scan order, and delete `hQueryOrder` (`QueryOrderAligned`) from `emitted_accepts_v2`.
  3. Connect verifier acceptance under random oracle `y` to an adaptive `Q`-query adversary log `Exchange.byteRun u Q [] y`, replacing the deterministic hypotheses `TraceConditions` and `LeafInjective` with the `J Q` collision/ordering failure event bounded by `v2_online_byteOracle`.
  4. Compile `TopForward.lean` against the 9-def `library4.py` template (discharging `hSlice`, `hMap`, `hMapF`, `hChunks`, and `core.mem.drop`), remove unused `120` from `alloc`, and either import `ExplicitVerifier.lean` or state the conclusion directly on `Explicit.verify_unobserved_with_slices`.
  5. Close the external boundaries outside `verify_unobserved_with_slices`: `Payment.validate`, `r1_pool_adapter_w24` and settlement checks, host `hashv` versus SBF `sol_sha256`, and reverse-direction completeness.
