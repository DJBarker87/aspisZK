# Deterministic witness extraction, non-degenerate fixtures and parameterised setup bounds

I closed the four model-level follow-ups recorded in [REFEREE-FRONT.md](REFEREE-FRONT.md) against candidate [V2-PIN-4](V2-PIN-4.md) without changing any upstream headline theorem statement, Rust source, overlay or artifact pin. Validated spend witnesses now come directly from the trace projection `readRows` rather than classical choice, so `Compatible` and `Agree.chosen` hold unconditionally. The five collision hypotheses of the concrete front are jointly satisfied on a non-degenerate fixture containing one honest withdrawal replay, one external hash query, one fresh adversarial transfer submission, one external transfer from a distinct key and one deposit. Prefix work is bounded symbolically in terms of target count, menu size, depth and spend-backed edges, and the campaign theorem is parameterised over menu size and prefix work across the envelope `10L + P ≤ 2⁴⁵` with identical `Q = 2⁹⁶` ceilings. Finally, I instantiated a two-spend B3 chain (`deposit → transfer with change → withdrawal`) whose adaptive client branches on and retains the prover's replies, proved its unconditional soundness and privacy bounds, and certified its settled post-payment ledger with Poseidon2-24 block certificates.

Target not yet established. Achieving more than 128 bits of classical attack-work security without grinding within 1,300,000 CU for verification and pool settlement in one Solana transaction still requires the open cryptographic, prover-execution and source-refinement obligations listed at the end of this note.

Quantities below are labelled as **proved** (established by the Lean 4.36.0-rc2 kernel), **measured** (observed from shell or Lean runs on `BUILD_HOST` or locally) or **calculated** (exact rational arithmetic via Python `fractions.Fraction`).

## Deterministic witness reading

Previously, `extractEntry` in [model/Bridge/Entry.lean](model/Bridge/Entry.lean) selected a spend witness with `Classical.choose` on `spendOfAir`, which forced [front/Batch.lean](front/Batch.lean) to assume `Compatible` inside `Agree`. Because a withdrawal leaves `recipientOwner` unconstrained in `SpendRelation24`, `Compatible` could not be proved from `spendOfAir` alone whenever a valid withdrawal could appear.

I added the explicit projection `readRows` and the proof `readRows_valid` in [model/Bridge/Spend.lean](model/Bridge/Spend.lean) and changed `extractEntry` in [model/Bridge/Entry.lean](model/Bridge/Entry.lean) to return `readRows a.pay.toStatement y` directly on validated rows. The existing `spendOfAir` theorem keeps its exact statement and now supplies `readRows s a` as the witness. In [front/Batch.lean](front/Batch.lean), `compatible` proves `Compatible g W` unconditionally for every game and wallet, and in [front/Assemble.lean](front/Assemble.lean), `chosen` is removed as a field of `Agree` and kept as the proved theorem `Agree.chosen`. I applied the same `readRows` replacement to `walletOfAir` in [b3model/Bridge.lean](b3model/Bridge.lean) and to the B3 trace generator [b3model/stage.py](b3model/stage.py). In [b3witness/Witness.lean](b3witness/Witness.lean), `withdrawal_readRows` and `transfer_readRows` prove that `extractEntry` equals `readRows` on both the frozen withdrawal and frozen transfer traces (**proved**).

## Non-degenerate collision fixture

The earlier `Fixture.satisfiable` held only on the degenerate `n = r = k = 0`, `I = Empty` game. In [front/Fixture.lean](front/Fixture.lean), I replaced it with `nondegGame` (`h = 1`, `n = 1`, `r = 1`, `k = 2`, `I = Unit`). The fixture includes one honest withdrawal replay matching `W.request` (audited via `readRows`), one external SHA-256 query, one fresh adversarial transfer submission carrying `T.request` public bytes, one external transfer from a distinct key (`extSpend`), one deposit (`Chain.deposit`) and a claim pairing two distinct created notes (`distinctClaim`, combining the lane-3 deposit and the external transfer's recipient note).

Because the ledger compares computed digests across these notes, [b3witness/fixture_cert.py](b3witness/fixture_cert.py) generates bounded Poseidon2-24 block certificates (`FixtureCert.lean`) proving `inSaltEq`, `nfRecExtEq`, `wInCMEq`, `pkZeroEq` and `unusedCMEq`. From those certificates, [front/Fixture.lean](front/Fixture.lean) proves `nondeg_front_eq`, `nondeg_sizes` (`Sizes NG NW NB 1 1 3 1 3`, matching the three distinct root paths `spendNote`, `delivered` and `Chain.original`), `nondeg_roles` (the replay is not fresh, the adversarial submission is fresh, the external spender key differs from `keys 0` and the recipient owner equals `owner (keys 0)`), `rejectErased` (rejecting the erased `Front.ready` receipt), `distinctClaim_origins` and `satisfiable` (all five `CR` hypotheses satisfied simultaneously under any key law, **proved**).

During compilation, checking `wChangeSalt_word0` by unfolding `D1Inst.trace false` with `rfl` exceeded the 7,000 MiB Lean memory limit; factoring the field projection into the generic lemma `readRows_changeSalt0` parameterized by a free trace variable removed that unfolding and reduced the full `front.Fixture` compile to 7.44 s and 4,806,432 KiB peak RSS (**measured**). Both `honestOffer` and `advOffer` carry empty proof bytes so `runBatch` deterministically returns `none` on each slot (`nondeg_answers_none`). The fixture therefore demonstrates simultaneous non-degenerate satisfiability of the five collision interfaces, leaving a running prover and nonzero collision mass outside its scope.

## Parameterised menu and prefix-work bounds

In `front/Audit.lean`, `campaign96` kept the hard-coded hypotheses `Fintype.card I ≤ 2²⁰` and `prefixWork ≤ 14 · 2²⁰`. Neither follows from `n = 2²⁰`, `T = 3 · 2²⁰` or `spends.length ≤ k + T`. In [b3witness/Setup.lean](b3witness/Setup.lean), I proved the structural bounds `prefixWork_le_of_depth` (`prefixWork ≤ (T + L)(1 + 3d)` for depth at most `d`) and `prefixWork_of_spends` (`prefixWork ≤ D + 6S` for at most `D` deposit roots and `2S` spend-backed edges), alongside `chainDepth_refutes_14N`, which confirms that a single target of chain depth `5 · 2²⁰` costs `1 + 15 · 2²⁰ > 14 · 2²⁰` (**proved**).

I defined `setupAllowance h D L P = h + 10L + 3D + P` and `auxParam L P = ceiling N N Offers (8N) (3N) L P` with `N = 2²⁰` and `Offers = 2⁴⁰`. Using monotonicity of `keyCost`, `crBound`, `saltCRBound` and `design` below the envelope `auxCap` (`10L + P ≤ 2⁴⁵`), `param_bounds96` and `campaign96Param` preserve the headline `Q = 2⁹⁶` ceilings (`< 0.659000014 × 2⁻³⁷` for `B = S`, `< 0.659000050 × 2⁻³⁷` for `B = design`, and `(risk / 2⁹⁶)⁵ < 2⁻⁶⁶⁸`) across all six admissible regimes proved in `regimes_admissible` (**proved**). Upstream files [front/Audit.lean](front/Audit.lean) and [front/Joint.lean](front/Joint.lean) remain unchanged.

The 48-row exact-rational grid in [b3witness/setup_grid.csv](b3witness/setup_grid.csv) (generated and checked by [b3witness/setup_grid.py](b3witness/setup_grid.py), CSV SHA-256 `733712abe56a5d110a4e322477ba490f016c7df4be99d9dd4e590cc0949ffa71`) gives identical rounded joint security figures at `k = 2⁴⁰` across all six regimes (**calculated**).

| Regime | `L` | `P` | `setup` (perms) | `u` at `k = 2⁴⁰` (perms) | Setup share (`k = 2⁴⁰`) | `−log₂(F/Q)` at `Q = 2⁹⁶` (`B = S` / `B128²`) | `−log₂(F/Q)` at `Q = 2¹²⁷` (`B = S` / `B128²`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `baseline_14n` | `2²⁰` | `14·2²⁰` | `51,380,224` | `68,172,904,398,848` | `0.000075%` | `133.601649602` / `133.601649570` | `128.375957610` / `127.175766766` |
| `depth_5n` | `2²⁰` | `1 + 15·2²⁰` | `52,428,801` | `68,172,905,447,425` | `0.000077%` | `133.601649602` / `133.601649570` | `128.375957610` / `127.175766766` |
| `edges_32n` | `2²⁰` | `32·2²⁰` | `70,254,592` | `68,172,923,273,216` | `0.000103%` | `133.601649602` / `133.601649570` | `128.375957610` / `127.175766766` |
| `spends_all` | `2²⁰` | `8N + 6(k+T)` | `6,597,133,729,792` | `74,769,986,748,416` | `8.823238%` | `133.601649602` / `133.601649570` | `128.375957610` / `127.175766766` |
| `menu_2p30_32n` | `2³⁰` | `32·2²⁰` | `10,797,187,072` | `68,183,650,205,696` | `0.015835%` | `133.601649602` / `133.601649570` | `128.375957610` / `127.175766766` |
| `menu_2p40_spends` | `2⁴⁰` | `8N + 6(k+T)` | `17,592,239,521,792` | `85,765,092,540,416` | `20.512121%` | `133.601649602` / `133.601649570` | `128.375957610` / `127.175766766` |

## Non-degenerate B3 chain using prover replies

The earlier B3 instance in [b3model/Instance.lean](b3model/Instance.lean) executed a single withdrawal and discarded the prover's reply. In [b3witness/ChainExample.lean](b3witness/ChainExample.lean), I built a two-spend B3 chain for every key `x : Keys 1`: a lane-0, pair-0 deposit of `1000` (asset `77`) is spent by transfer `pay0` (`600` recipient, `363` change, `37` fee, `o = true`), and slot `1` of that transfer's output pair leaf is then spent by withdrawal `pay1` (`250` payout, `76` change, `37` fee, `o = false`). I proved `spend0`, `spend1`, `linked` (direct commitment, salt, value and pair-leaf linkage), `chainBound`, `midLedger_valid` and `chainRegistry` unconditionally (**proved**).

In [b3witness/ChainInstance.lean](b3witness/ChainInstance.lean), `chainStrategy` branches on the first prover reply `r0` and keeps both replies alongside the branch flag in `Out = Bool × Result × Result`. Receiving `.proof _ _` advances to withdrawal `1` (view `[1, 0]`, flag `true`), whereas any non-proof reply retries transfer `0` (view `[0, 0]`, flag `false`). I proved `reply_controls_branch` (contrasting `.proof` against `.exhausted`), `reply_retained` (distinct proof bytes induce distinct output distributions), `positiveUnconditional` (for every `ProofSupported prover`), `positiveAdaptive` (all nine conclusions of `B3.secureD1Adaptive` given `Risk`) and `positiveConcrete` (instantiated with `concreteProver` returning serialized public payment bytes). Using Poseidon2-24 block certificates generated by [b3witness/chain_cert.py](b3witness/chain_cert.py) (`ChainCert.lean`), `concrete_settled_valid` proves post-payment B3 ledger validity, distinct nullifiers, distinct salts, absence of double-spending and absence of pointwise game or binding hits at `keys` (**proved**).

As in `front/Fixture.lean`, unfolding concrete `keys` and Poseidon2 terms during `concrete_settled_valid` hit the 7,000 MiB Lean limit; factoring `collision_pair`, `findPairB3_none`, `inputs_eq`, `salts_eq`, `spentOpenings_eq`, `targetOpenings_eq`, `nogames_of` and `nobind_of` over abstract arguments kept the final `b3witness.ChainInstance` compile to 5.91 s and 4,772,296 KiB peak RSS (**measured**). Because `positiveConcrete` uses `r = 0` external oracle reads and a public-byte reply rather than a running STARK prover, it establishes non-vacuity and reply dependence in the B3 campaign model rather than proof generation or verification.

## Verification summary

All 39 staged Lean modules in `model.Bridge` (2), `front` (12), `b3model` (19) and `b3witness` (6, including generated `FixtureCert` and `ChainCert`) compiled individually in isolated `6G/8G` zero-swap scopes on `BUILD_HOST` under Lean `4.36.0-rc2` (`b35cb10c`) with exit status 0, zero swaps, zero warnings, 166.31 s summed wall time, 5,110,732 KiB peak RSS (`b3witness.FixtureCert`), and 39/39 source SHA-256 hashes matching the local generated `.stage` tree (**measured**). All 157 `#print axioms` reports use only subsets of `propext`, `Classical.choice` and `Quot.sound` (**proved**). A comment-stripped lexical scan of all added and modified Lean files returned zero occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern` or `partial` outside `#print axioms` lines (**measured**). Both exact-rational grids passed `--check` (`setup_grid.py`: 48 rows; `b3model/grid.py`: 81 rows, **measured**). Candidate check `bash docs/v2-128/pin_check4.sh .` passed 35/35 (**measured**).

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 prefix | Axioms |
|---|---:|---:|---:|---:|---|---|
| `model.Bridge.Spend` | 0 | 3.31 | 4,574,568 | 0 | `fae42b46af26` | standard (`3/3`) |
| `model.Bridge.Entry` | 0 | 1.86 | 4,537,856 | 0 | `1bf7da34cbb1` | standard (`1/1`) |
| `front.Batch` | 0 | 2.24 | 4,767,820 | 0 | `c53b454e6f44` | standard |
| `front.Assemble` | 0 | 2.41 | 4,768,940 | 0 | `de4f78bbb382` | standard |
| `front.Fixture` | 0 | 7.44 | 4,806,432 | 0 | `e50def729a3f` | standard (`6/6`) |
| `b3model.Bridge` | 0 | 2.35 | 4,751,552 | 0 | `d222652360c3` | standard |
| `b3witness.Witness` | 0 | 1.93 | 4,761,836 | 0 | `e5263a8d8464` | standard (`2/2`) |
| `b3witness.Setup` | 0 | 6.08 | 4,798,056 | 0 | `2589eaf348e9` | standard (`9/9`) |
| `b3witness.FixtureCert` | 0 | 22.30 | 5,110,732 | 0 | `0fa1ec53b2ec` | standard |
| `b3witness.ChainCert` | 0 | 37.38 | 5,091,744 | 0 | `4af8047b4e9f` | standard |
| `b3witness.ChainExample` | 0 | 2.87 | 4,764,432 | 0 | `6d972fa998cb` | standard |
| `b3witness.ChainInstance` | 0 | 5.91 | 4,772,296 | 0 | `ac3fa3333fff` | standard (`7/7`) |
| All 39 compiled modules | 0 | 166.31 | 5,110,732 | 0 | 39/39 `.stage` parity | `157/157` standard |

## Remaining obligations

Closing the four `REFEREE-FRONT.md` model-level follow-ups leaves the following obligations open before any release claim of more than 128 bits of classical security without grinding within 1,300,000 CU in one transaction against [V2-PIN-4](V2-PIN-4.md):

1. Fixed-permutation collision and binding justifications (`SaltFamilyCR_24 d1`, `NullifierHashCR_24`, `Opening.collide`), the projected routing law `Model`, and the SHA-256 `2¹²⁸` birthday limit.
2. Concrete uniform wallet instantiation with primitive work accounting for pure callbacks (`g`, `s`, `p`, `report`) and proof-carrying offers rather than empty-proof offers or public-byte replies.
3. Prover sampling, masking, rank and shared-oracle coupling proofs for the running B3 prover.
4. Accepted-run verifier refinement (`AspisV2/Funs.lean` `ece31aa1`), prover refinement (`AspisV2Prover/Funs.lean` `24c8e54d`), Pool settlement correspondence (`AspisV2Pool/Funs.lean` `d9243c1d`), and SBF compiler and Solana runtime correspondence.

## Where this comes from

This work lives on branch `v2-128-b3witness`, built on top of the merged `v2-128-b3model` and `v2-128-frontref` lines (commit `74910706c4f`) and commit `5b47cfdfd71` (`Read spend witnesses from validated rows in the ledger and batch checker`), targeting candidate [V2-PIN-4](V2-PIN-4.md) (base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`). To regenerate and check the staged sources and grids from the repository root, run `python3 -B docs/v2-128/b3witness/stage.py docs/v2-128/b3witness/.stage`, `python3 -B docs/v2-128/b3witness/stage.py docs/v2-128/b3witness/.stage --check`, `python3 -B docs/v2-128/b3witness/setup_grid.py --check` and `bash docs/v2-128/pin_check4.sh .`.
