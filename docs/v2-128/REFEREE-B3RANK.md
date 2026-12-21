# Independent referee report on the B3 masking ranks, LogUp reduction and privacy bound

Verdict: ACCEPT-WITH-SCOPE.

I independently audited [B3RANK.md](B3RANK.md) and all 152 Lean modules staged by [b3rank/certs.py](b3rank/certs.py), [b3rank/stage.py](b3rank/stage.py), and [b3rank/logup.py](b3rank/logup.py) at commit `8751c86d685` (Lean sources unchanged from `ea47a834bbb`). Both baseline pin gates passed locally (`bash docs/v2-128/pin_check4.sh .` passed 35/35 and `bash docs/v2-128/pin_check5.sh .` passed 38/38, measured). Every one of the 152 modules compiled cleanly from an empty `Rank5` object directory on `BUILD_HOST` under Lean 4.36.0-rc2 in individual `6 GiB / 8 GiB` zero-swap scopes (`152/152` exit `0`, `764 s` elapsed at two workers, `1,030.10 s` summed wall time, `5,771,940 KiB` peak RSS, `0` swaps, measured). The staged source manifest digest matched [b3rank/results.txt](b3rank/results.txt) (`83b888bd37019f2c769e104ac6b0f63291a590b62b4629284fd9176ed8c92310`), all `527/527` `#print axioms` entries matched [b3rank/axioms.tsv](b3rank/axioms.tsv) (`c2df1367ff78f421712bd89821527c4576493b3e6d2f03b4dc5a49c6b4a6ff85`) using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, or none), and a comment-stripped lexical scan across all 152 files found zero occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, or `implemented_by` (proved).

Target not yet established. Reaching more than 128 bits of classical attack-work security without grinding, together with proof verification and pool settlement in one Solana transaction within 1,300,000 CU after proof staging, still requires proving that the running B3 prover generates a valid trace for every key and couples to the simulator via `Changes` and `Trials`, composing privacy with batch recovery and settlement in `adaptiveOfAir` and `Settlement.combined`, discharging the concrete permutation and SHA-256 campaign bounds, and establishing correspondence with the compiled verifier, prover and pool executables.

Acceptance is scoped by four concrete findings documented in the sections below: on this branch [pin5/rank_cert_pin5.py](pin5/rank_cert_pin5.py) still carries the unfixed `21,345` draw count (`m = 151,520,000`, fraction SHA-256 `9c08a45f...`) flagged in [REFEREE-PIN5.md](REFEREE-PIN5.md), though `b3rank/certs.py` does not call that campaign function and `b3rank/stage.py`, `b3model/Bounds.lean`, `b3model/grid.py`, and `b3rank/Privacy.lean::counts` all use the corrected `21,353` draw count (`m = 151,520,128`, fraction SHA-256 `2565c0d7...`); the LogUp reduction consumes `Checked` hypotheses (`listed`, `InCode`, `ValidRows`, and `¬ lost ... .copy`) rather than deriving them from a verifier transcript; `b3rank/Privacy.lean::privacy` genuinely discharges the per-attempt rank-guard miss probability and offset-translation invariance while retaining `Trials` and `Changes` coupling premises and the tautological `GoodKey := True` sentinel lemma; and `b3rank/Privacy.lean` calls `unconditioned` rather than `adaptiveOfAir` or `Settlement.combined` without supplying a non-vacuous instance of `Inputs` or `Matching`.

Throughout this report, **measured** denotes quantities observed directly from capped Lean compilation or script runs, **proved** denotes facts established by the Lean kernel, direct source comparison, or exact rational arithmetic, and **calculated** denotes decimal roundings of exact fractions.

## 1. Matrix correspondence with the B3 AIR and `pin5/rank_cert_pin5.py` (**proved** and **measured**)

I compared the Lean matrix definitions in `Rank5.P5.Matrices`, `Rank5.P6.Free`, `Rank5.P6.Layout`, `Rank5.P6.Minors`, `Rank5.Priv.P12.WeightsTable`, and `Rank5.Pin3.Layout` against the PIN-5 candidate overlay in [pin5/sentinel_v2_pin5.py](pin5/sentinel_v2_pin5.py) and against [pin5/rank_cert_pin5.py](pin5/rank_cert_pin5.py). Programmatic comparison confirmed zero differences across all 138 copy links (`tag = 0x44000000 + i`, `wk`, `wl`, producer/consumer rows, slots, and patterns) between `build_copy_schedule_24_pin5()` and `rank_cert_pin5.py::build_pin5_raw_links()`.

Every index set and active mask in Lean matches the B3 AIR schedule exactly:

- The 64-entry `active` mask list in `Rank5.P5.Matrices` equals `build_copy_schedule_24_pin5()["active_masks"]` identically (`213` active rows, `811` inactive rows). Rows `64`, `913`, and `1017` are active; rows `1018`, `1019`, and `1023` are inactive.
- The coefficient-order map `row(j)` (`TAU = [3, 4, 2, 0, 1]`) matches `s2_row(j)` and `zk128.row(j)` on all `1,024` indices. `Rank5.P5.Matrices.common` equals `z.B` (`220` common free base columns excluding `1023`), `!selected` equals `z.S` (`744` spare `D` columns disjoint from the `280` reserved round-polynomial columns), and `inactive` equals `z.H` (`811` inactive helper columns).
- As documented in [pin5/sentinel_v2_pin5.py](pin5/sentinel_v2_pin5.py), Option B3 keeps `B63_FREE` unchanged (`B63[11] = 4`, so `Rank5.P6.Free.width` retains `23` free columns on row `1019` and `8,246` free base draws before row `1023`). The overlay's prover group sizes (`744, 280, 1,622, 426`) match the substitutions in [b3rank/stage.py](b3rank/stage.py) (`813 → 811`, `2370 → 2366`, `1626 → 1622`, `422 → 426`). Note that `sentinel_v2_pin5.py` reports `7` unique inactive masks in row order, whereas `rank_cert_pin5.py` reports `12` unique inactive masks in coefficient (`S2`) order; both refer to the same `213`-active-row bitmask.
- All `276` link endpoints avoid every free cell. `Rank5.P6.Layout` sums to `811` inactive and `213` active rows across the `64` blocks, `Rank5.Priv.P12.WeightsTable` matches all `1,024` evaluations of `∑ 43^k · v[j] mod (2^31 − 1)`, and `Rank5.P6.Minors` moves the diagonal block witnesses in blocks `44` and `45` to offset `14` and proves all `64` witnesses inactive by kernel decision.

Running [b3rank/certs.py](b3rank/certs.py) and `b3rank/certs.py --check` on `BUILD_HOST` with Rust `1.94.1` (`-O -C overflow-checks=yes`) reconstructed all four matrices directly from `build_copy_schedule_24_pin5()` and `p11_minor.matrices()`, verified all `167,884` entries of `A_sub * R = I mod (2^31 − 1)`, and matched every matrix and certificate digest in [v2-pin5-evidence/v2_pin5_rank_right_inverse_certificate.json](v2-pin5-evidence/v2_pin5_rank_right_inverse_certificate.json):

| Matrix | Shape | Minor order | Matrix SHA-256 prefix | Cert SHA-256 prefix | Lean cert file SHA-256 prefix |
|---|---:|---:|---|---|---|
| `Mask` | `92 × 744` | `91` (`8,281` entries) | `83fc9f5e64f2b01b` | `dd1a6c3a9126b205` | `db90e325f56e` |
| `D` | `416 × 744` | `319` (`101,761` entries) | `22b6a06c82eaef93` | `3b567e7fe3414a00` | `f211bc5dfaac` |
| `Helper` | `254 × 811` | `209` (`43,681` entries) | `06f707e6c242d8ee` | `6a07dd52e2928aa8` | `2191d32591ad` |
| `Trace` | `119 × 220` | `119` (`14,161` entries) | `d3773494d736f659` | `207e5b539560996a` | `912144bf828c` |

Each packed identity check in `Rank5.Priv.P11.{Mask,Trace,Helper,D}` runs in bands of at most `8` rows via `decide +kernel` without `norm_num` or `simp` (enforced by `b3rank/stage.py`). `Rank5.Products` transfers those four identities to the symbolic matrices `maskW`, `maskMatrix`, `helperMatrix`, and `traceMatrix` (undoing the row transformation `T` for `Trace` via `(TA)R = I → A(RT) = I`). A regex audit of `b3rank/stage.py` across all staged rank modules confirmed that all `90` dimension substitutions touched only intended dimension and draw-count tokens, with `211 → 213` restricted to `P6/Joint`, `P6/Layout`, `Priv/P8/Batch`, and `Priv/P8/Offset`.

One discrepancy exists on this branch relative to `REFEREE-PIN5.md`'s fourth revision item: lines `195–198` of [pin5/rank_cert_pin5.py](pin5/rank_cert_pin5.py) still hardcode `V2-PIN-4`'s `21,345` draw count (`m = 151,520,000`, fraction SHA-256 `9c08a45f5ad48fec5534ad40c6c75afbe2b0fd07e68cf3d9a5aefcf7a0ebd201`), matching the committed JSON in `v2-pin5-evidence/`. That stale constant does not affect the Lean proofs because `b3rank/certs.py` imports only `gen`, `z`, and `verify_right_inverse` from `rank_cert_pin5.py` and never calls `compute_campaign`. In contrast, `b3rank/stage.py` substitutes `21345 → 21353`, `29591 → 29599`, `151520000 → 151520128`, and `525080 → 525208`, matching `b3model/Bounds.lean` and `b3model/grid.py`. Recomputing the exact rational bound with `legacy = 21,353` (`m = 151,520,128`) reproduced both SHA-256 digests listed in [B3RANK.md](B3RANK.md) (`fd4219a0445b9e97af2afac1d799c432234d7882fdc0c7a5297cd2a49e774d6c` at zero extra allowances, `D ≈ 6.2090038396499813 × 10^-40`, `130.242761971634558` bits; `2565c0d7beb70a5c69733cefd507388011a7a61fe8c5abe076eece83c4486c55` at `2²⁰` extra allowances, `D ≈ 6.2090038396500033 × 10^-40`, `130.242761971634552` bits, **calculated**), and `python3 -B docs/v2-128/b3model/grid.py --check` passed (`81` rows, SHA-256 `1fdbd6f22467faf158c27f0852853b41752715d5cc6bb2e82b7821f709dafbe0`, measured).

## 2. Single test point versus runtime evaluation points (**proved**)

The four checked minors are evaluated at small fixed synthetic test points (`test` for `Mask` and `Helper`, `dTest` for `D`, and `vector` for `Trace`), with line nodes `101..121`, circle parameters `7, 8, 9`, trace coordinates `17 + j²`, combination weight `43`, and fold challenges `23, 31` (or `(23, 11)` and `(31, 13)` for `D`). Those are not the random evaluation points drawn during proving.

A single test point nevertheless suffices for the privacy bound because each matrix's cleared-denominator minor determinant is a multivariate polynomial, so a nonzero value at one point proves that the determinant polynomial is identically nonzero. Lean then applies Schwartz–Zippel (`Lines.rootCost`) in two stages:

| Stage / matrix | Module | Variables | Proved total-degree bound | Role in `Trial.Four.failure` |
|---|---|---|---:|---|
| `Trace` (`119 × 119`) | `Rank5.Priv.P10.Trace` | `65` base coordinates (`Sampling.coords e i`) | `15,870` | `Rate.trace` (`15,870 / p` × density) |
| `Mask` (`91 × 91`) | `Rank5.Priv.P10.Mask` | `18` extension challenges (`Sampling.draw e i`) | `8,192` | `8,192 × accepted` |
| `Helper` (`209 × 209`) | `Rank5.Priv.P10.Helper` | `18` extension challenges (`Sampling.draw e i`) | `54,176` | `54,176 × accepted` |
| `D` (`319 × 319`) | `Rank5.Priv.P12.Degree` | `18` extension challenges (`Sampling.draw e i`) | `99,566` | `99,566 × accepted` |
| Line-node scan | `Rank5.Priv.P12.Fibre`, `Nodes` | `21` distinct line nodes from `2²¹` leaves | `188,190` | `188,190 / (2²¹ − 20)` |

First, `Rank5.Priv.P12.Publication.failure` combines the four nonzero challenge-space polynomials with `Helpers.singular` (the helper multiplier basis check) and the circle/scan sampling losses to bound the event `StrictRank.check e Domain.node i ≠ .inr (some i)` on a uniform draw `i : Pool` by `Trial.Four.cost < 897,443 / 10⁷`. Second, conditioned on any challenge tuple where all four minors remain nonzero at `fixedNodes`, `testNodes` yields a nonzero polynomial of degree at most `188,190` in the `21` line nodes, bounding the scan-node miss probability by `188,190 / (2²¹ − 20)`. `Rank5.Pin3.Upper.upperFromFront` and `mask_strict` separately prove `(allMask (artificial dTest)).rank = 320` from the `91`-minor on `maskW` and `319`-minor on `maskMatrix`.

For the actual evaluation points drawn at runtime, `Rank5.Priv.P11.Publication.publication` proves that whenever `StrictRank.check e Domain.node i = .inr (some i)`, the joint masking rank condition `four (Concrete.blocks (points e i))` holds at that exact runtime point `points e i`. [b3rank/Masking.lean](b3rank/Masking.lean) invokes `publishes` at `points e i` directly, and `Packed.Eval.uniform` proves single-draw pass probability `> 9,102,557 / 10⁷` (`0.9102557`) and eight-attempt non-publication `< 4,208 / 10¹²` for a fresh uniform draw from `Pool`.

## 3. Two-lane LogUp reduction and where it is used (**proved**)

[b3rank/logup.py](b3rank/logup.py) adapts `docs/v2-128/model/Bridge/` to `Link5 := Fin 138` under namespace `V2.Sound.IOP.Payment.B3Copy`. Relative to `PIN-3`, the script removes Option D1's obsolete recipient salt `offset i e k`, shifts the `20` append pairs from link index `21 + 2j` to `20 + 2j`, and updates every degree and multiplicity bound to match `138` links and at most `118` enabled links:

- `Rank5.Copy.Schedule` proves in Lean that all `276` endpoints lie on active rows `< 1024` (`used`), that every `(row, slot)` pair is unique across producers and consumers (`srcSlots`, `dstSlots`, `unique`, closing the Python-only check gap noted in [REFEREE-PIN3-RANK.md](REFEREE-PIN3-RANK.md)), that every endpoint has width `≤ 24` (`widths`), and that at least one link in each of the `20` append pairs is disabled (`enabledCount ≤ 118`).
- `Rank5.Copy.Air` proves the `138` tags are distinct (`distinctB3`), integers `1..138` are nonzero in `F` (`characteristic`), and each endpoint polynomial has degree `≤ e.width` (`link_degree`).
- `Rank5.Copy.Schedule` proves `compareBound ≤ 2,832` (`118 × 24`), `residuesBound ≤ 117`, and `numeratorBound ≤ 512` (guard degree `277` plus cleared numerator degree `235`). `Rank5.Copy.Degree` proves individual degree `≤ 27` for the terminal summand, and `Rank5.Copy.Total` proves the Boolean sum identity including the four helper terms.
- `Rank5.Copy.LogUp.copy_links5` takes `CopyTests5`, the negation of the single copy loss event `¬ lost m D.e D.nodes .copy (msg D m w p .copy) (w .copy)`, `listed D T v`, `InCode D v`, and `ValidRows D A m w v` (vanishing rows on lanes `0..32`, including LogUp lanes `31` and `32`, and matching helper sums), and concludes `∀ i, A.link (trace D v) i = 0`.

In [b3rank/Rows.lean](b3rank/Rows.lean), the reduction appears in two theorems with distinct roles:

1. **`toAir`** (converse direction) unpacks `B3Copy.Checked s D a`, applies `copy_links5` to derive the `138` indexed copy equalities from lanes `31` and `32` and helper sums outside the copy loss event, combines them with `valid.1`, and returns `V2Model.B3.Air D s (unpermute perm a)`. [b3rank/Privacy.lean](b3rank/Privacy.lean) calls `toAir` inside `menu` to build a `Menu g geo` from `Inputs g geo`, and passes `menu g m` into `unconditioned`. That affects only the third conjunct of `privacy` (agreement of opened spend histories via `walletOfAir g (menu g m)`), not the privacy distance `Close real sim (D n r)`.
2. **`balanced`** (honest direction) proves that an honest `V2Model.B3.Air` trace with nonzero guard and vanishing active-row copy residuals has equal total and inactive helper sums lane by lane. It is a standalone lemma not called by `toAir`, `menu`, or `privacy`.

Because `B3Copy.Checked` takes `codes`, `messages`, `coins`, `strategy`, `tuple`, `same`, `read`, `outside` (`¬ lost ... .copy`), `member` (`listed`), `code` (`InCode`), and `rows` (`ValidRows`) as structure fields, `toAir` does not derive those premises from an accepted proof transcript. As [B3RANK.md](B3RANK.md) states, bounding the probability of the copy loss event belongs to recovery and soundness.

## 4. Before-and-after comparison of the privacy theorem (**proved**)

Comparing `V2Model.B3.unconditioned` ([b3model/Coupling.lean](b3model/Coupling.lean)) against `V2Model.B3.Rank.privacy` ([b3rank/Privacy.lean](b3rank/Privacy.lean)) clarifies exactly which rank hypotheses are discharged and which interface premises remain:

| Component | Before (`b3model/Coupling.lean::unconditioned`) | After (`b3rank/Privacy.lean::privacy`) | Status |
|---|---|---|---|
| Conclusion | `sentinelAbortMass law GoodKey = 0 ∧ Close real sim (D n r) ∧ Close (real.map history) (sim.map history) (D n r) ∧ D n r ≤ D (2^20) (2^96) ∧ D (2^20) (2^96) < 1/2^130` | Identical five conjuncts; [b3rank/Bits.lean](b3rank/Bits.lean) adds `130.235 < −log₂ D(2²⁰, 2⁹⁶) < 130.245` | Identical statement; rounded exponent newly proved |
| Copy constraints | `Menu.valid`: assumes `Valid (baseB3 ...) (rows x i)` (ideal conjunction of 138 equalities) | `Inputs.checked`: assumes `B3Copy.Checked`, derives the 138 copy equalities via `copy_links5` outside `lost ... .copy` | Copy equalities derived from LogUp lanes; `Checked` inputs retained |
| Rank-guard miss bound | `Tapes.publish`: assumes `chance μ (publishHit x) ≤ publication n r` | `Matching.trials : Trials T n r e (publishHit x)`, discharged via `Reach.publish` and `Pin3.failure` | Per-attempt miss probability `≤ Trial.Four.cost` genuinely discharged; `Trials.fixedCost`, `fresh`, `next`, `localCost` retained |
| Masking invariance | `Tapes.agree`: assumes `fresh x i = sim (swap x i) ...` on good tapes | `Matching.shifts : Changes e (fresh x i) (sim (swap x i) ...)`, discharged via `Masking.equal` and `translate` | Offset-translation invariance at passing draws (`600` openings, `1,622` inactive helpers, `270` positive-degree coefficients) genuinely discharged; `Changes` chain retained |
| Sampling & other bad sets | `samplerCost`, `resample`, `inject`, `same`, `seeds`, `paths`, `injectSwap`, `shape` | Identical fields in `Matching` | Retained unchanged |
| Draw counts | `b3model/Bounds.lean`: `draws = 8,254`, `internalOfFree draws = 151,520,128` | `Rank5.Privacy.counts` equates `Fintype.card Free = 8,246`, `Forest.All = internalOfFree draws`, and `samplingCost = samplingLossOfFree draws` | Genuinely bridged to `Rank5` |
| Sentinel refusal `delta = 0` | `GoodKey := True` (definitional tautology) | Same `GoodKey := True` | Unchanged (see [REFEREE-B3MODEL.md](REFEREE-B3MODEL.md)) |

Three observations refine the reading of this table. First, `b3rank/Masking.lean::translate` genuinely proves that on any passing draw (`four O`), translating the `270` positive-degree round-polynomial coefficients by `b − c` preserves the joint distribution with all `600` openings and both vectors of `811` inactive helper entries (`1,622` entries total), by adding the compensating balanced vector `d = D(b − c)` from `sectionD`. Second, `b3rank/Bits.lean::interval` proves `26047/200 < −log₂ x < 26049/200` correctly from `620900 / 10^45 < x < 620901 / 10^45` by checking `(10^45)^200 < (620900 · 2^130)^200 · 2^49` and `(620901 · 2^130)^200 · 2^47 < (10^45)^200` in the kernel (the local names `lower`/`left` and `upper`/`right` are inverted relative to the negated logarithm, with valid inequalities). Third, `b3rank/Privacy.lean` invokes `unconditioned` rather than `b3model/Model.lean::adaptiveOfAir` or `Settlement.lean::combined`, and supplies no non-vacuous instance of `Inputs` or `Matching`.

## 5. Clean empty-cache recompile receipts and `#print axioms` (**measured** and **proved**)

In a fresh sibling workspace on `BUILD_HOST`, I staged the tools from the repository at `8751c86d685`, linked only the pinned upstream `b3model` and Lean 4.36.0-rc2 (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`) caches, verified an empty `lib/` directory, ran `certs.py`, `stage.py`, and `logup.py` (with `--check`), and compiled all `152` modules in `all.sha256` with `lake env lean -j1 -M7000 -DElab.async=false` inside individual `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` scopes at two workers (`16 GiB` combined `MemoryMax`).

- **Aggregate rebuild (`152/152`, measured):** `152` exit `0`, `0` failed, `0` pending, `0` swaps, `764 s` elapsed wall time, `1,030.10 s` summed single-file wall time, peak RSS `5,771,940 KiB` (`Rank5.Priv.P12.Direct`), `280` warnings across `57` modules (matching [b3rank/checks.tsv](b3rank/checks.tsv)).
- **Manifest and axiom audit (`527/527`, measured and proved):** `all.sha256` matched `83b888bd37019f2c769e104ac6b0f63291a590b62b4629284fd9176ed8c92310` and `axioms.tsv` matched `c2df1367ff78f421712bd89821527c4576493b3e6d2f03b4dc5a49c6b4a6ff85` byte for byte (`504` declarations use `propext, Classical.choice, Quot.sound`; `12` use `propext, Quot.sound`; `10` use `propext`; `1` uses no axioms). The regenerated `checks.tsv` digest was `2d60a125118352efe77aa02ce9cd1e3bc1dd5bde3e82608e2a1c45f87ded8a27` (differing only in per-file wall times and peak RSS).

Selected single-file receipts (**measured** at revision `8751c86d685`):

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swaps | SHA-256 prefix | Audits | Warnings | `#print axioms` (union) |
|---|---:|---:|---:|---:|---|---:|---:|---|
| `Rank5.Product` | `0` | `2.50` | `3,585,760` | `0` | `c47de3bbb41e` | `1` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Priv.P11.Mask` | `0` | `6.08` | `3,635,796` | `0` | `db90e325f56e` | `2` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Priv.P11.Trace` | `0` | `9.62` | `3,672,492` | `0` | `912144bf828c` | `2` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Priv.P11.Helper` | `0` | `42.64` | `3,878,920` | `0` | `2191d32591ad` | `2` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Priv.P11.D` | `0` | `120.42` | `4,216,052` | `0` | `f211bc5dfaac` | `2` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Priv.P12.WeightsTable` | `0` | `13.19` | `3,741,680` | `0` | `0f6658366946` | `1` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Priv.P12.Basis` | `0` | `74.47` | `4,664,784` | `0` | `6221e979a8e3` | `1` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Priv.P12.Mask` | `0` | `9.87` | `4,392,348` | `0` | `29221e053dbb` | `3` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Priv.P12.Probe` | `0` | `33.44` | `5,473,892` | `0` | `133fb034bf26` | `3` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Priv.P12.LastD` | `0` | `98.06` | `5,444,052` | `0` | `3345552de9e9` | `1` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Priv.P12.Direct` | `0` | `103.37` | `5,771,940` | `0` | `dde0dfb45309` | `1` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Priv.P12.Low` | `0` | `93.00` | `4,788,980` | `0` | `2ce2ef66a671` | `1` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Priv.P12.High` | `0` | `1.85` | `3,674,172` | `0` | `3101c98f25fd` | `2` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Priv.P12.Certificates` | `0` | `2.44` | `3,678,640` | `0` | `76f2ae500ab1` | `5` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Pin3.Layout` | `0` | `3.05` | `4,546,852` | `0` | `c68df2627f16` | `1` | `0` | `propext, Quot.sound` |
| `Rank5.Pin3.Ranks` | `0` | `2.35` | `3,677,152` | `0` | `66b1a5a7568b` | `8` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Copy.LogUp` | `0` | `1.25` | `2,464,900` | `0` | `704d7e9c6cc9` | `2` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Copy.Air` | `0` | `3.27` | `4,533,744` | `0` | `d0d001b1cf20` | `3` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Copy.Schedule` | `0` | `4.51` | `4,583,376` | `0` | `abffa5e15d4e` | `7` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Copy.Copy` | `0` | `2.99` | `4,555,612` | `0` | `a9da8898edf4` | `2` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Copy.Terminal` | `0` | `1.93` | `4,531,664` | `0` | `9d6992587d5c` | `1` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Copy.Degree` | `0` | `2.20` | `4,539,236` | `0` | `a2f8d8b408d2` | `2` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Copy.Total` | `0` | `3.83` | `4,539,816` | `0` | `ebc6bb61eebe` | `2` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Rows` | `0` | `2.46` | `4,749,028` | `0` | `99a96e8ea53f` | `2` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Reach` | `0` | `2.65` | `4,756,056` | `0` | `aeb929c21b92` | `2` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Masking` | `0` | `3.07` | `4,755,676` | `0` | `704051bebef7` | `2` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Products` | `0` | `2.70` | `3,689,668` | `0` | `1a88bd8c67d0` | `4` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Privacy` | `0` | `3.30` | `4,790,500` | `0` | `19ad30016e87` | `6` | `0` | `propext, Classical.choice, Quot.sound` |
| `Rank5.Bits` | `0` | `3.39` | `4,784,144` | `0` | `fa5023778b20` | `1` | `0` | `propext, Classical.choice, Quot.sound` |

## 6. Recommended follow-up

1. Apply `REFEREE-PIN5.md`'s `21,345 → 21,353` (`151,520,000 → 151,520,128`, SHA-256 `2565c0d7...`) fix to `pin5/rank_cert_pin5.py` and refresh `v2-pin5-evidence/v2_pin5_rank_right_inverse_certificate.json` so the Python audit script matches `b3rank/stage.py`, `b3model/grid.py`, and `Rank5.Privacy.counts`.
2. Connect the running B3 prover's trace generation, sampler, retry schedule, and shared-oracle history to `Inputs`, `Trials`, and `Changes`, and compose `b3rank/Privacy.lean` with `adaptiveOfAir` and `Settlement.combined` on a non-vacuous instance.
3. Optionally rename `lower`/`left` and `upper`/`right` inside `b3rank/Bits.lean::interval` so the local names match the inequality direction after negation.

## Where this comes from

Audited on branch `v2-128-b3rankref` at commit `8751c86d685f5508407bc858a696188e7cba7ce1` (Lean sources unchanged from `ea47a834bbb7be6766e45591d90fddf9482891ba`) against pinned Rust base `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. Baseline gates `bash docs/v2-128/pin_check4.sh .` and `bash docs/v2-128/pin_check5.sh .` passed 35/35 and 38/38 respectively. All matrix regenerations, exact fraction checks, and clean capped Lean 4.36.0-rc2 (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`) compilations of the 152 modules ran on `BUILD_HOST` inside individual `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` systemd scopes, with zero edits outside `docs/v2-128/`.
