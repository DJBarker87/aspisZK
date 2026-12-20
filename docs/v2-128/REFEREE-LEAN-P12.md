# Independent Referee Audit of Lean Pass 12

## Executive summary

I audited all 60 new Lean 4.32.0 modules in Pass 12 (`docs/v2-128/lean/P12/*.lean`), verified that merge commit `593a1347712` only added 67 new files with zero edits to Passes 1 through 11 or to any Rust source file, checked all 66 digests in [P12.sha256](lean/P12.sha256), and independently recomputed every campaign and publication fraction in exact Python rational arithmetic without relying on the classifications in [LEAN-P12.md](LEAN-P12.md). I then recompiled all 339 targets in the Pass 12 and geometry closure (`278` imported dependencies, all `60` Pass 12 modules, and `Referee/SoundGeometry.lean`), plus six new probes in [Referee/P12Probe.lean](lean/Referee/P12Probe.lean), sequentially one file at a time (`lake env lean -j1 -M6144`) into a clean object cache. Every target exited with status `0`, zero swaps, zero `sorry`, and `#print axioms` output restricted to subsets of `[propext, Classical.choice, Quot.sound]`, while independent execution of `P12/Audit.lean` matched [P12-statements.txt](lean/P12-statements.txt) byte for byte across all `558` audited declarations.

Pass 12 closes two concrete obligations carried over from Pass 11 inside the Lean model: all `167,884` symbolic minor entries are proved directly in the Lean kernel with no external script premises, and the strengthened four-group guard achieves a uniform independent-pool publication probability above `91.02557%` per attempt and an eight-attempt failure probability below `4.208e-9` including private sampling failure. Pass 12 also defines a genuinely witness-independent lazy simulator (`Wire.interact`) over an adaptive `Client` interface whose simulated proofs satisfy `Sequential.format` (`65,372` bytes), proves unconditional simulation within `n * Strict.loss` (`201.16` bits at `n = 2^20`) for the idealised masked projection (`Wire.projectedView`), and reduces full online campaign privacy at the owner target (`n = k = p = 2^20`, `q = 2^96`, advantage at most `2^-128`) to an explicit but unbounded error sum (`Wire.exposureCost ≤ Wire.residual`).

Target not yet established. Both the owner's 128-bit privacy target across the stated campaign (`n = k = p = 2^20`, `q = 2^96`) and overall classical security above 128 bits without grinding for Aspis V2 verification and pool settlement in one Solana transaction within 1,300,000 CU remain open across the missing obligations listed in Section 7.2: bounding `Wire.exposureCost` below `2.795242914308856e-39` for real payment arithmetic (discharging online disclosure and oracle-consistency error, full payment arithmetic correspondence to `Online.Arithmetic`, and quantitative witness independence and liveness for commitment-derived hashed challenges), closing F5 executable verifier correspondence and soundness (standalone deterministic verifier, inverse public-bytes parser, concrete `Geometry`/`Codes D`, Lean 4.32/4.36 BCH+25 unification, Poseidon2 spend semantics, SHA-256 collision margin), closing F6 extraction cost metering, and proving source-to-model refinement to the compiled Rust prover and SBF v3 verifier and pool ELFs.

---

## 1. Audit of Zero Knowledge, Simulator Scope, and Witness-Leak Probes

### 1.1 Genuine adaptive interface versus proved simulation scope

`Wire.interact` (`P12/Interface.lean:47-53`) is syntactically a witness-independent simulator for the adaptive public campaign interface `Wire.Client I V n r` (`P12/Bound.lean:15-18`). Its arguments are strictly public (`e : Fin orderF ≃ F`, `family : I → PublicPayment`, `t : Client I V n r`, and an initially empty `Store`), excluding `Online.Witness`, private traces, `Online.Arithmetic`, and any witness-dependent oracle domain. On an external query `.ask b k`, `Wire.interact` returns the stored answer `(h b)` or samples a uniform digest and records it; on a payment `.pay i k`, it runs `Online.simulate e (Wire.renderPayment e (Wire.statement (family i)))`, passes the serialised `Wire.Result` (`failedSeed`, `failedScan`, `exhausted`, or `proof attempt bytes`) to `k`, and inserts disclosed key-value pairs into the store via `Online.publish h o` (`P12/Report.lean:79-81`). `Wire.consistent` (`P12/Interface.lean:65-89`) proves equality between this lazy simulator and its finite-table counterpart `Online.simulator` on any domain containing `Wire.footprint t`, and `Wire.enlarge` (`P12/Owner.lean:47-51`) proves invariance of `Online.campaign` under extending `Wire.domain`.

Three limits separate `Wire.interact` from a proved full-campaign simulator of the real prover:

1. **Unconditional simulation holds only for the masked projection (`Wire.projectedView`, `P12/Owner.lean:71-75`).** `Wire.projectedView` proves `Close (projectedCampaign ...) (interact ...) (n * Strict.loss)` (`2.791696911106839e-61`, or `201.16` bits at `n = 2^20`). In `projectedCampaign` (`P12/Public.lean:17-23`), each payment samples an independent tape `x ~ AllWords`, runs `Online.report` (`Checked.observe` with independent challenges, completely ignoring `w.2.2.2 : Online.Arithmetic`), applies the same `Wire.renderPayment` decoder used by `Wire.interact`, and updates the oracle store only through `Online.publish h o` without writing any of the `100,665,232` online tree or transcript calls.
2. **Full online campaign simulation is conditional on an unbounded error term (`Wire.adaptiveView` and `Wire.ownerView`, `P12/Owner.lean:57-69`).** `Wire.adaptiveView` proves `Close (Wire.real ...) (Wire.interact ...) (min 1 (n * (C + L) + Wire.exposureCost ...))`, and `Wire.ownerView` deduces advantage at most `2^-128` at `n = 2^20, r ≤ 2^96 + 1369 * 2^20 + 2^28 * 2^20` only under the unproved assumption `safe : Wire.exposureCost e family w t ≤ Wire.residual`. Because Pass 12 proves no upper bound on `Wire.exposureCost`, the unconditional numerical bound from `Wire.adaptiveView` collapses to the trivial value `1`.
3. **Format compliance (`Wire.simulatorFormat`) does not establish verifier acceptance or collision-free oracle consistency.** `Wire.statementBytes` (`P12/Decoder.lean:25-30`) proves exact agreement of the `2,037` statement bytes with `Strict.Run.publicBytes`, and `Wire.simulatorFormat` (`P12/Result.lean:26-50`, via `P12/Layout.lean:56-85` and `P12/ProofSize.lean:51-66`) proves that every outcome in the support of `Online.simulate` satisfies `Wire.Format (Wire.serialise z)`, meaning `Sequential.format` (`P9/Wire.lean:37-40`) on `.proof` (length `65,372`, 16-byte header `"ASPIS5BG" ++ [2] ++ 0^7`, and canonical `< p` M31 words in the `672`-byte and `160`-byte field regions of all 21 openings) and `True` on the three failure codes. That predicate does not assert verifier acceptance, constraint satisfaction, or absence of oracle collisions: `Online.simulate` ignores the prior store `h`, and `Online.publish h o` (`P12/Report.lean:79-81`) retains prior values whenever `(h k).isSome` and picks an arbitrary digest via `hit.choose` if two disclosed events collide on a new key `k` (verified concretely in `p12_wire_simulator_format_and_publish_conflict_probe`). `Wire.interact` is also a mathematical `PMF` with no running-time bound, and `Wire.Client` excludes prover timing and intermediate rejection reasons.

### 1.2 Rerunning the predecessor's witness-leak probe against Pass 12

In Pass 11, `p11_online_non_zk_witness_leak_probe` instantiated `Online.many` and `Online.owner` at `n = 2^20, q = 2^96, k = p = 2^20` with a concrete leaking `Online.Arithmetic` (`body` returning `1` if `secret = true` else `0`) because `Online.owner` quantified over an arbitrary `sim : PMF View` and allowed `sim := Online.fresh ...`. Rerunning the same leaking `Arithmetic` (`p12LeakArith secret`) against Pass 12 in [Referee/P12Probe.lean](lean/Referee/P12Probe.lean) yields a sharp three-way split:

- **`Wire.projectedView` is still satisfied unconditionally (`p12_witness_leak_projected_and_adaptive_probe`, `L168-L206`).** Attaching `p12LeakArith secret` to `Online.Witness` at `n = 2^20` still satisfies `Wire.projectedView` with distance `< 2^-201`, because `projectedCampaign` never invokes `w.2.2.2 : Online.Arithmetic`.
- **`Wire.adaptiveView` is still satisfied unconditionally (`p12_witness_leak_projected_and_adaptive_probe`, `L168-L206`).** `Wire.adaptiveView` imposes no constraint on `Online.Arithmetic` or `Wire.exposureCost`; the witness leak inflates `Wire.exposureCost` and drives `min 1 (subtotal + exposureCost)` to `1`.
- **`Wire.ownerView` rejects any distinguishable leak (`p12_ownerView_blocks_distinguishable_leak_probe`, `L213-L244`).** Because `Wire.interact` is genuinely witness-independent (identical for `w0` and `w1`), any adaptive `Client` `t` and test `T` separating `Wire.real ... w0 t` from `Wire.real ... w1 t` by more than `2 * 2^-128` mathematically refutes `exposureCost w0 ≤ residual ∧ exposureCost w1 ≤ residual`. Moreover, `Online.body` on row 16 already produces distinct byte vectors for `p12LeakArith true` versus `p12LeakArith false` (`L196-L202`), so a proof-inspecting client separates them directly. This closes Pass 11's vacuous-`sim` flaw in the theorem statement while leaving the actual discharge of `exposureCost ≤ residual` open.

### 1.3 Precisely what remains conditional inside `Wire.exposureCost`

In `P12/Exposure.lean:30-38`, `exposure` compares the online execution `z := runPayment R e (request w) h x` against the projected report `o := report e (renderPayment e a) w x` on the same tape `x` and future completion `b = (table, tapes)`, charging `1` whenever either of two events holds:

1. **Online-versus-projected outcome mismatch (`z.1 ≠ o`), combining payment arithmetic correspondence and hashed-challenge consistency.** Achieving `z.1 = o` requires:
   - *Payment arithmetic correspondence:* instantiating the four abstract functions of `Online.Arithmetic` (`first`, `second`, `folded`, `body`) with the real payment prover and proving they match the reconstruction in `Wire.decode` (`P12/Decoder.lean:35-51`). Pass 12 proves local algebraic pieces (`Leaves.firstWord`/`secondWord`, `Combined.batched` under `∀ c, weighted p t c 0 = 0`, `FoldOpen.opensFold`, `Partial.recoverRounds`, `Result.paymentTotal`), but leaves unproved: agreement of the stopped/skipped active challenge coordinates with the raw `challenged` pool before skips (`P12/Assembly.lean:26-30`), the full identities for claims (row 49) and the six final certificate rounds (rows 50–55), the balance condition `weighted p t c 0 = 0` and displacement identity for an actual `ValidTrace` witness, and agreement of `w.2.2.2` with `(w.1, w.2.1, w.2.2.1)`.
   - *Quantitative witness independence for commitment-derived challenges:* in `runPayment`, challenges are hashed from commitments and transcript frames through the shared oracle. `Online.hashedGuard` (`P12/Hashed.lean:43-47`, via `P12/Guard.lean:31-84`) couples only the eight `(live, verdict)` guard flags of two requests under one sampled oracle up to `collisions` (the probability that either replay issues a transcript key outside `R` or already present in the store). Pass 12 proves no numerical upper bound on `collisions`, does not integrate `hashedGuard` into `exposureCost`, and leaves tree-node collisions (which alter Merkle roots and cause `z.1 ≠ o`) unaddressed.
2. **Online disclosure and oracle-consistency error (disjunct 2 of `exposure`, `P12/Exposure.lean:34-35`).** Even when `z.1 = o`, `runPayment` records every active tree and transcript key across all executed attempts (up to `3 * (2 * 2^21 - 1)` tree vertices per attempt, including hidden leaves, hidden internal nodes, and rejected or aborted attempts) in `z.2`, whereas `Online.publish h o` records only the winning attempt's disclosed opening paths and transcript (with prior-store precedence and `hit.choose` tie-breaking). Disjunct 2 fires whenever any later client query or any later payment reads a key whose answer differs between `Deferred.oracle R z.2 b.1` and `Deferred.oracle R (publish h o) b.1`. No upper bound is proved on this event.

---

## 2. Audit of the Publication-Probability Bound

Pass 12 discharges Pass 11's open publication-liveness gap **in the independent-pool model** (`uniformOfFintype Observer.Bundle`), uniformly across all valid witnesses `w`, all complementary coordinates `u : Schedule.Rest`, and all field enumerations `e : Fin orderF ≃ F`:

- **Degree of the fourth (`319 × 319`) `D`-minor (`P12/Degree.lean:32-112`, proved).** `multiplier u r` clears the denominators of `maskMatrix` with nonzero factors (`scale u r` for `r < 92`, `1` for `92 ≤ r < 388`, `denom u` for `388 ≤ r < 416`), giving row degree bound `cost r = (if r < 8 then 1024 else 0) + 6 + (if 388 ≤ r then 3195 else 0)`. Any injective selection of `319` rows hits at most `8` rows below `8` and at most `28` rows from `388` to `415`, so `Concrete.Fibre.Four.degree` proves total degree at most `8 * 1024 + 319 * 6 + 28 * 3195 = 99,566`, and `Concrete.Fibre.Four.polynomial` builds a nonzero `18`-variable polynomial of degree at most `99,566` whose nonvanishing implies the `319`-minor on valid circle draws.
- **Combined node-polynomial degree (`P12/Nodes.lean:11-55`, proved).** `Concrete.Fibre.Four.testNodes` multiplies Pass 10's three-minor node polynomial (degree `≤ 106,845`) by the `319`-minor node polynomial (each row entry has node degree `≤ 255`, giving `319 * 255 = 81,345`), yielding total degree at most `106,845 + 81,345 = 188,190`.
- **Per-attempt and eight-attempt bounds (`P12/Fibre.lean:70-88`, `P12/Publication.lean:19-100`, `P12/Certificates.lean:41-46`, `P12/Liveness.lean:20-80`, proved).** Writing `b = 2^31 - 1`, `f = b^5`, `U = 2^256`, `a = ⌈U / f⌉ / U`, `u = a / (1 - b a)`, and `D = (a f)^10 (u f)^3`, my independent exact rational recomputation confirms every term of `Honest.Trial.Four.cost`:

| Component of one-attempt failure bound | Formula | Exact rational (rounded) |
|---|---|---:|
| Node sampling without replacement (`4` minors) | `188,190 / (2^21 - 20)` | `8.973684059944724e-02` |
| Trace minor (`119 × 119`) | `(15,870 / b) * D` | `7.390044633015080e-06` |
| Three `F`-minors (`91`, `209`, `319`) | `(8,192 + 54,176 + 99,566) * u` | `3.545591657036082e-42` |
| Helper basis determinant (`StrictRank.basis`) | `2 a` | `4.379057711210842e-47` |
| Circle draw rejection (`Rate.circle`) | `3 (b a)^16 + 3 u` | `6.568586566816262e-47` |
| Query scan failure (`Rate.scan`) | `2^-679` | `3.986877980439027e-205` |
| **Total one-attempt failure (`Four.cost`)** | Sum of above (`< 897,443 / 10^7`) | **`8.974423064408026e-02`** |
| **Per-attempt publication (`1 - Four.cost`)** | **`> 9,102,557 / 10^7` (`> 91.02557%`)** | **`9.102557693559198e-01`** |
| Eight-attempt failure (exact + private sampling `L`) | `cost^8 + 8 * 2^-679 + L` | `4.207773076815588e-09` |
| Eight-attempt proved bound (`Online.liveness`) | `(897,443 / 10^7)^8 + 8 / 2^70 + 2^-200` | `4.207799091621005e-09` (`< 4.208e-9`) |

- **Uniformity and independent versus commitment-derived challenges.** `Online.liveness` (`P12/Liveness.lean:56-80`) applies `StrictRank.stopped` to add private sampling failure (`Strict.loss < 2^-200`) to `retryCeiling`, proving `yes (Online.aborted e w u) < 4208 / 10^12` uniformly for **every** valid witness `w` and **every** fixed `u : Schedule.Rest` under independent pool draws (`uniformOfFintype Observer.Bundle`). It does **not** prove a publication probability bound for **commitment-derived (hashed) challenges** in the real online prover (`runPayment`), where challenges depend on hashed commitments and prior oracle state.

---

## 3. Audit of Minor Entry Correspondence (`167,884` Entries in Lean)

All `167,884` entry equalities that were unproved hypotheses in `P11/Minors.lean` are now proved directly inside Lean's kernel against the model's symbolic matrices, with no external script premises, no `native_decide`, and no nonstandard axioms:

- **Direct `D`-minor (`319 × 319 = 101,761` entries):** `P12/Pair.lean`, `P12/Folds.lean`, `P12/Entries.lean`, `P12/WeightsTable.lean` (`1,024` cached dual weights checked in 16 blocks of 64 via `decide +kernel`), `P12/Fast.lean`, `P12/Probe.lean`, `P12/LastD.lean` (rows `255..268` in seven pairs), and `P12/Direct.lean` prove `Packed.Eval.directEntries` (`P12/Certificates.lean:17-20`) matching `Concrete.maskMatrix (artificial dTest)` entry for entry.
- **Trace minor (`119 × 119 = 14,161` entries):** `P12/Quintic.lean`, `P12/Parameters.lean`, `P12/Circle.lean` (with exact quintic denominator inverses verified by `decide +kernel` in `inverse_ok`), `P12/Trace.lean`, `P12/TraceSample.lean`, and `P12/Basis.lean` prove `Packed.Eval.traceEntries` (`P12/Certificates.lean:33-35`) matching `Base.matrix (Base.sample vector)`.
- **Helper minor (`209 × 209 = 43,681` entries):** `P12/Low.lean` and `P12/High.lean` check both the real coordinate against `Helper.lhs` and the imaginary coordinate against `0` via `decide +kernel`, proving `Packed.Eval.helperEntries` (`P12/Certificates.lean:22-31`) matching `Concrete.helperMatrix (artificial test)`.
- **Mask minor (`91 × 91 = 8,281` entries):** `P12/Weights.lean`, `P12/Cells.lean`, and `P12/Mask.lean` (`checkedMask` via `decide +kernel`) prove `Packed.Eval.maskEntries` (`P12/Mask.lean:20-24`) matching `Concrete.maskW (artificial test)`.

Combining these four theorems with Pass 11's kernel-checked packed inverse certificates discharges `Packed.Eval.tests : Honest.Trial.Four.Tests` (`P12/Certificates.lean:37-39`) with zero entry hypotheses. Compilation remained kernel-light on a local development machine: peak RSS across all 60 Pass 12 files was `5,481,807,872` bytes (`5.11 GiB` on `P12/Direct.lean`, `57.80 s`, `0` swaps), followed by `P12/LastD.lean` (`4.90 GiB`, `33.61 s`), `P12/Probe.lean` (`4.69 GiB`, `16.88 s`), `P12/Low.lean` (`4.65 GiB`, `47.09 s`), `P12/High.lean` (`4.58 GiB`, `37.73 s`), and `P12/Basis.lean` (`4.19 GiB`, `40.86 s`), all under `6 GiB` with zero swaps. Correspondence between Lean's symbolic matrices and the Rust prover (`f5w24_rank.rs`) remains separate and open.

---

## 4. Independent Campaign Arithmetic Recomputation and Excluded Terms

Using `p = 2^31 - 1`, `f = p^5`, `U = 2^256`, `r_mod = U mod f`, `B = 151,520,064`, `n = k = p_0 = 2^20 = 1,048,576`, and `q = 2^96`, I independently recomputed every fraction in exact Python `fractions.Fraction` arithmetic and verified exact agreement with [P12-numbers.txt](lean/P12-numbers.txt), `P11/Numerics.lean`, and `P12/Bound.lean`:

| Quantity | Formula / meaning | Rounded decimal | `-log₂` (bits) | Share of `2^-128` | Status |
|---|---|---:|---:|---:|---|
| External query ceiling | `q + 1369 k + 2^28 p_0` | `79,228,162,514,264,619,069,956,161,536` | n/a | n/a | Exact (`Proved`) |
| Total query ceiling `R` | `q + 1369 k + 2^28 (p_0 + n)` | `79,228,162,514,264,900,544,932,872,192` | n/a | n/a | Exact (`Proved`) |
| Private derivation `n C` | `n (B^2 + 200(1 + R)) / U` | `1.434929627468625e-40` | `132.356143810225` | `4.882813%` | Exact (`Proved`) |
| Sampling floor `n L` | `n (8(3/U + 29595/2^496) + 24576(r_mod/U)^2)` | `2.791696911106839e-61` | `201.156471468565` | `0.000000%` | Exact (`Proved`) |
| **Explicit subtotal `n(C + L)`** | `Strict.total (2^20) (2^96) (2^20) (2^20)` | **`1.434929627468625e-40`** | **`132.356143810225`** | **`4.882813%`** | Exact (`Proved`) |
| **Remaining allowance `residual`** | `2^-128 - n(C + L)` (`2^-129 < residual < 2^-128`) | **`2.795242914308856e-39`** | **`128.072222037918`** | **`95.117187%`** | Exact (`Proved`) |
| Average per-payment allowance | `residual / 2^20` | `2.665751375492912e-45` | `148.072222037918` | n/a | Exact (`Proved`) |

**Terms excluded from the `1.434929627468625e-40` (`132.356144`-bit) subtotal:**

1. **Online disclosure and oracle-consistency error (`Wire.exposureCost`, disjunct 2):** probability that any adaptive client query or later payment queries a hidden tree vertex, hidden leaf, or rejected/aborted-attempt key recorded in `z.2 \ publish h o`, or triggers a disagreement from prior-store precedence or `hit.choose` tie-breaking in `publish`.
2. **Online-versus-projected outcome mismatch (`Wire.exposureCost`, disjunct 1, `z.1 ≠ o`):** probability of any discrepancy between the hashed online execution (`runPayment`) and the independent-pool projection (`report`), including payment arithmetic correspondence errors (`Online.Arithmetic` versus `Wire.renderPayment`, stopped/skipped coordinates versus raw `challenged`, claims and certificate rounds, balance and displacement), transcript-key collisions (`Online.collisions` in `Hashed.lean`), tree-key collisions altering Merkle roots, and any witness-dependent bias in commitment-derived challenges or retry/abort decisions.
3. **Out-of-model channels and implementation refinement:** prover timing, intermediate rejection counts or reasons, simulator runtime bounds, and source-to-model correspondence between the Lean `Online` model and the compiled Rust prover (`f5w24_prover.rs` and `f5w24_rank.rs`).

---

## 5. Before-and-After Comparison and Joint Satisfiability Probes

### 5.1 Before-and-after comparison of Pass 12 claimed discharges

| Area | Before (Pass 11) | After (Pass 12) | Independent referee assessment |
|---|---|---|---|
| **Adaptive simulator & campaign ZK** (`P12/Oracle`..`Result`) | `Online.many` kept witness-dependent `Arithmetic` on both sides; `Online.owner` accepted any `sim : PMF View` (vacuously satisfied by `sim := Online.fresh` on a leaking witness). | Witness-independent lazy simulator `Wire.interact` over adaptive `Client I V n r`; `Wire.simulatorFormat` (`65,372` bytes, `Sequential.format`); `Wire.projectedView` (`≤ n L`, `201.16` bits); `Wire.adaptiveView` (`≤ min 1 (n(C + L) + E)`); `Wire.ownerView` (`≤ 2^-128` conditional on `E ≤ residual`). | **Genuine witness-independent simulator for the masked projection and genuine reduction of online privacy to `exposureCost ≤ residual` (blocking Pass 11's vacuous-`sim` witness leak in `ownerView`).** Full online campaign zero-knowledge remains open because `exposureCost` is completely unbounded, `projectedView` and `adaptiveView` still accept leaking `Arithmetic`, and `simulatorFormat` does not prove verifier acceptance or collision-free oracle consistency. |
| **Hashed guard coupling** (`P12/Guard`, `P12/Hashed`) | `StrictRank` guard analysed only under independent pool draws; no coupling for hashed commitment-derived challenges. | `Online.hashedGuard` couples the eight `(live, verdict)` guard decisions of two requests under one sampled oracle up to `collisions` (non-fresh or out-of-`R` active transcript reads); `deferredIssue` defers skipped reads cleanly. | **Genuine distribution-level coupling lemma for the guard flags.** Proves no numerical bound on `collisions`, omits tree collisions, covers only `(live, verdict)` flags (not full proofs or disclosure), and is not wired into `exposureCost` or `ownerView`. |
| **Uniform 4-group publication bound** (`P12/Degree`..`Liveness`) | Pointwise sufficiency (`DOnly.publication`) only; no degree bound or Schwartz-Zippel bound for the 4th (`319`) minor; empirical `64/64` fixture rate only. | Proved degree `≤ 99,566` for the `319`-minor, combined node degree `≤ 188,190`, one-attempt publication `> 91.02557%` (`Packed.Eval.uniform`), and eight-attempt failure `< 4.208e-9` including private sampling (`Online.liveness`), uniformly over all valid witnesses in the independent-pool model. | **Genuine discharge of uniform independent-pool publication liveness for the 4-group guard.** Does not extend to commitment-derived hashed challenges in the online prover. |
| **Symbolic minor entry correspondence** (`P12/Cells`..`Certificates`) | All `167,884` entry equalities (`319^2 + 119^2 + 209^2 + 91^2`) were unproved hypotheses in `P11/Minors.lean`, checked externally by `p11_entries.py`. | All `167,884` symbolic entry equalities proved directly in Lean (`directEntries`, `traceEntries`, `helperEntries`, `maskEntries`) via `decide +kernel`, discharging `Packed.Eval.tests` with zero external script premises (`5.11 GiB` peak RSS, `0` swaps). | **Complete kernel-light discharge inside the Lean model.** Source-to-model correspondence to `f5w24_rank.rs` remains separate and open. |
| **F5, F6, ArkLib BCH+25, Rust/SBF refinement** | Executable verifier, inverse public parser, concrete `Geometry`/`Codes D`, Lean 4.36 BCH+25 unification, spend semantics, SHA-256 collision margin, F6 metering, Rust/SBF refinement open. | Unchanged in Pass 12. | **Unchanged; all F5, F6, BCH+25, and source-refinement obligations remain open.** |

### 5.2 Joint satisfiability and boundary probes (`Referee/P12Probe.lean`)

I wrote and compiled six probes in [docs/v2-128/lean/Referee/P12Probe.lean](lean/Referee/P12Probe.lean):

- `p12_witness_leak_projected_and_adaptive_probe` (`L168-L206`): constructs a concrete validated `PublicPayment`, attaches the predecessor's leaking `p12LeakArith secret` to `Online.Witness` at `n = 2^20, q = 2^96, k = p = 2^20`, proves `Online.body` differs on row 16 for `true` versus `false`, and proves both `Wire.projectedView` (`< 2^-201`) and `Wire.adaptiveView` still hold unconditionally.
- `p12_ownerView_blocks_distinguishable_leak_probe` (`L213-L244`): proves that because `Wire.interact` is identical across witnesses `w0` and `w1`, any adaptive `Client` and test separating `Wire.real ... w0 t` from `Wire.real ... w1 t` by more than `2 * 2^-128` refutes `exposureCost w0 ≤ residual ∧ exposureCost w1 ≤ residual`.
- `p12_wire_simulator_format_and_publish_conflict_probe` (`L257-L298`): jointly verifies `Wire.statementBytes` (`2,037` bytes), `Wire.simulatorSize` (`65,372` bytes), `Wire.simulatorFormat` (`Sequential.format`), `Wire.enlarge`, `Wire.consistent`, and demonstrates concretely that `Online.publish hPrior oDisclose` retains a prior store value `v0` over a conflicting disclosed digest `v1`.
- `p12_hashed_guard_coupling_and_residual_probe` (`L309-L340`): jointly instantiates `Online.hashedGuard`, `Online.compare`, `Wire.available` (`dy 129 < residual < dy 128`), and tight rational enclosures on `Wire.residual` (`2.79524291430885e-39 < residual < 2.79524291430886e-39`) and `Wire.residual / 2^20`.
- `p12_publication_degrees_and_uniform_liveness_probe` (`L353-L380`): jointly instantiates `Concrete.Fibre.Four.degree` (`≤ 99,566`), `Concrete.Fibre.Four.polynomial`, `Concrete.Fibre.Four.testNodes` (`≤ 188,190`), `Honest.Trial.Four.upper`, `Packed.Eval.uniform`, and `Online.liveness` (`< 4.208e-9` uniformly over arbitrary `w` and `u`).
- `p12_all_167884_entries_and_minor_tests_probe` (`L390-L414`): directly invokes `directEntries`, `traceEntries`, `helperEntries`, `maskEntries`, and `Packed.Eval.tests` with zero hypotheses and verifies `319^2 + 119^2 + 209^2 + 91^2 = 167,884`.

All six probes compiled with exit `0`, zero warnings, zero swaps, and strictly `[propext, Classical.choice, Quot.sound]`.

---

## 6. Independent Compile Receipts

I compiled all `339` targets in the Pass 12 and geometry dependency closure sequentially in topological order into a clean `.olean` cache, followed by `Referee/P12Probe.lean`, one file at a time under Lean 4.32.0 from `AspisFormal` using `/usr/bin/time -l lake env lean -j1 -M6144 --root=<lean-dir> -o <cache>/<mod>.olean <abs-file>` at merge commit `593a1347712` (`v2-128-lean-ref10`). Every target exited `0` with `0` swaps and standard axioms only. Diffing my independent stdout of `P12/Audit.lean` against [P12-statements.txt](lean/P12-statements.txt) (SHA-256 `77597303a3cff0bc9e17b38c7fb8352883a60240f5b7ba996ff624d1d6eab49d`) returned zero differences across all `558` declarations (`507` with `[Classical.choice, Quot.sound, propext]`, `27` with `[propext]`, `14` with `[Quot.sound, propext]`, `10` with no axioms, and `0` nonstandard axioms).

- **Imported dependencies (`278` files, measured):** `278/278` exit `0`, `0` swaps, sum of wall times `889.71 s`, highest peak RSS `4,796,874,752` bytes (`4.47 GiB` on `P11/D.lean`).
- **All `60` Pass 12 targets (`P12/*.lean`, measured):** `60/60` exit `0`, `0` swaps, sum of wall times `395.93 s`, highest peak RSS `5,481,807,872` bytes (`5.11 GiB` on `P12/Direct.lean`).
- **Referee targets (`Referee/SoundGeometry.lean` and `Referee/P12Probe.lean`, measured):** `2/2` exit `0`, `0` swaps; `SoundGeometry.lean` took `5.34 s` at `2,861,088,768` bytes (`2.66 GiB`), and `P12Probe.lean` took `2.72 s` at `3,112,927,232` bytes (`2.90 GiB`) with `[propext, Classical.choice, Quot.sound]` on all `6/6` probes.

| Target | Exit | Wall (s) | Peak RSS (bytes) | Swaps | `#print axioms` (union) |
|---|---:|---:|---:|---:|---|
| `docs/v2-128/lean/P12/Allocation.lean` | `0` | `2.64` | `3,056,205,824` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Assembly.lean` | `0` | `2.46` | `3,066,003,456` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Audit.lean` | `0` | `2.91` | `3,041,165,312` | `0` | `Classical.choice, Quot.sound, propext` (`558/558`) |
| `docs/v2-128/lean/P12/BaseOpen.lean` | `0` | `3.22` | `3,168,075,776` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Basis.lean` | `0` | `40.86` | `4,494,671,872` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Batch.lean` | `0` | `3.29` | `3,177,005,056` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Bound.lean` | `0` | `2.49` | `3,071,557,632` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Campaign.lean` | `0` | `2.89` | `3,083,583,488` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Capacity.lean` | `0` | `2.64` | `3,080,011,776` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Cells.lean` | `0` | `2.35` | `3,036,692,480` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Certificates.lean` | `0` | `2.49` | `3,040,985,088` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Circle.lean` | `0` | `2.59` | `3,058,008,064` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Combined.lean` | `0` | `2.66` | `3,067,527,168` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Decoder.lean` | `0` | `2.63` | `3,078,111,232` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Degree.lean` | `0` | `2.94` | `3,054,551,040` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Direct.lean` | `0` | `57.80` | `5,481,807,872` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Entries.lean` | `0` | `4.17` | `3,056,336,896` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Exposure.lean` | `0` | `2.40` | `3,055,058,944` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Fast.lean` | `0` | `2.38` | `3,042,476,032` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Fibre.lean` | `0` | `2.89` | `3,090,022,400` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/FinalRounds.lean` | `0` | `2.60` | `3,078,897,664` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/FoldOpen.lean` | `0` | `2.69` | `3,076,554,752` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/FoldValue.lean` | `0` | `2.74` | `3,080,683,520` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Folds.lean` | `0` | `3.11` | `3,071,492,096` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/FrameSize.lean` | `0` | `2.67` | `3,079,487,488` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Guard.lean` | `0` | `2.83` | `3,064,840,192` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Hashed.lean` | `0` | `2.39` | `3,051,782,144` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/High.lean` | `0` | `37.73` | `4,917,903,360` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Interface.lean` | `0` | `2.63` | `3,083,583,488` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Join.lean` | `0` | `2.47` | `3,058,335,744` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/JointOpen.lean` | `0` | `3.26` | `3,187,589,120` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/LastD.lean` | `0` | `33.61` | `5,263,441,920` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Layout.lean` | `0` | `2.67` | `3,075,997,696` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Leaves.lean` | `0` | `3.03` | `3,137,454,080` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Liveness.lean` | `0` | `2.98` | `3,092,889,600` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Low.lean` | `0` | `47.09` | `4,988,616,704` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Mask.lean` | `0` | `5.54` | `3,856,285,696` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Nodes.lean` | `0` | `2.73` | `3,047,784,448` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Octets.lean` | `0` | `2.75` | `3,093,528,576` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Oracle.lean` | `0` | `2.45` | `3,012,673,536` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Owner.lean` | `0` | `2.53` | `3,075,768,320` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Pair.lean` | `0` | `3.12` | `3,056,664,576` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Parameters.lean` | `0` | `3.81` | `3,083,812,864` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Partial.lean` | `0` | `2.53` | `3,077,652,480` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Probe.lean` | `0` | `16.88` | `5,035,606,016` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/ProofSize.lean` | `0` | `2.60` | `3,073,261,568` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Public.lean` | `0` | `2.54` | `3,071,639,552` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Publication.lean` | `0` | `3.08` | `3,071,868,928` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Quintic.lean` | `0` | `3.46` | `3,068,690,432` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Replay.lean` | `0` | `2.65` | `3,060,891,648` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Report.lean` | `0` | `2.64` | `3,068,051,456` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Result.lean` | `0` | `2.44` | `3,074,064,384` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Semantic.lean` | `0` | `2.55` | `3,078,668,288` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Siblings.lean` | `0` | `2.46` | `3,077,570,560` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Support.lean` | `0` | `2.50` | `3,079,798,784` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Trace.lean` | `0` | `2.46` | `3,044,802,560` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/TraceSample.lean` | `0` | `5.39` | `3,550,461,952` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Weights.lean` | `0` | `3.38` | `3,054,600,192` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/WeightsTable.lean` | `0` | `9.75` | `4,004,872,192` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P12/Wire.lean` | `0` | `2.49` | `3,068,542,976` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/Referee/SoundGeometry.lean` | `0` | `5.34` | `2,861,088,768` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/Referee/P12Probe.lean` | `0` | `2.72` | `3,112,927,232` | `0` | `Classical.choice, Quot.sound, propext` (`6/6`) |

---

## 7. Classified Findings and Verdict

### 7.1 Findings summary

| ID | Classification | Scope | Citation | Finding |
|---|---|---|---|---|
| P12-ZKa | **NOT AN ISSUE** | Witness-independent simulator for the masked projection and `65,372`-byte format predicate | `P12/Interface.lean:47-89`, `P12/Owner.lean:47-51, 71-75`, `P12/Decoder.lean:25-30`, `P12/Layout.lean:56-85`, `P12/Result.lean:26-50`, `Referee/P12Probe.lean:213-298` | `Wire.interact` is genuinely witness-independent over the adaptive `Client I V n r` interface, agrees with its table form (`Wire.consistent`), simulates `projectedCampaign` within `n * Strict.loss` (`201.16` bits at `n = 2^20`), outputs `2,037`-byte statements and `65,372`-byte `Sequential.format` proofs (`Wire.simulatorFormat`), and closes Pass 11's vacuous-`sim` flaw in `Wire.ownerView`. |
| P12-ZKb | **CONFIRMED** | Online campaign zero-knowledge remains conditional on unbounded `Wire.exposureCost` | `P12/Owner.lean:57-69`, `P12/Exposure.lean:30-38`, `P12/Report.lean:36-43, 79-81`, `P12/Assembly.lean:26-30`, `P12/Hashed.lean:16-47`, `Referee/P12Probe.lean:168-206, 257-298` | Unconditional simulation (`Wire.projectedView`) covers only the masked projection (which ignores `Online.Arithmetic` and still accepts the predecessor's leaking `p12LeakArith` probe); `Wire.adaptiveView` also holds unconditionally for `p12LeakArith` with bound collapsing to `1`; `Wire.ownerView` assumes `exposureCost ≤ residual` without bounding online disclosure/oracle consistency, payment arithmetic correspondence (`z.1 = o`), or commitment-derived challenge independence (`Hashed.lean`'s `collisions` is unbounded and omits tree collisions). `Wire.simulatorFormat` does not prove verifier acceptance, and `publish h o` retains prior keys and uses `hit.choose` on conflicts. |
| P12-PUBa | **NOT AN ISSUE** | Uniform independent-pool publication bound and degree proofs for the 4-group guard | `P12/Degree.lean:32-112`, `P12/Nodes.lean:11-55`, `P12/Fibre.lean:49-88`, `P12/Publication.lean:19-100`, `P12/Certificates.lean:41-46`, `P12/Liveness.lean:20-80` | Proves 4th minor degree `≤ 99,566`, combined node degree `≤ 188,190`, one-attempt publication `> 91.02557%` (exact failure `0.08974423064408026 < 897,443 / 10^7`), and eight-attempt failure `< 4.208e-9` including private sampling (`< 2^-200`), uniformly over all valid witnesses `w` and `u : Schedule.Rest` in the independent-pool model. |
| P12-PUBb | **CONFIRMED** | Publication liveness for commitment-derived (hashed) challenges remains unproved | `P12/Liveness.lean:20-80`, `P12/Hashed.lean:16-47`, `LEAN-P12.md:13` | `Online.liveness` and `Packed.Eval.uniform` apply strictly to independent pool draws (`uniformOfFintype Observer.Bundle`); no publication probability lower bound is proved for the online prover's commitment-derived hashed challenges. |
| P12-ENTa | **NOT AN ISSUE** | All `167,884` symbolic minor entries proved directly in Lean, kernel-light | `P12/Cells.lean`, `P12/Mask.lean`, `P12/Weights.lean`, `P12/WeightsTable.lean`, `P12/Fast.lean`, `P12/LastD.lean`, `P12/Direct.lean`, `P12/Low.lean`, `P12/High.lean`, `P12/Basis.lean`, `P12/Certificates.lean:17-39` | All `101,761 + 14,161 + 43,681 + 8,281 = 167,884` entry equalities against Lean's symbolic matrices are proved via `decide +kernel` with zero external script premises, zero `native_decide`, zero swaps, and peak RSS `5.11 GiB` (`P12/Direct.lean`). Rust matrix correspondence (`f5w24_rank.rs`) remains separate. |
| P12-NUMa | **NOT AN ISSUE** | Exact campaign subtotal and remaining allowance arithmetic | `P12/Bound.lean:26-30`, `P11/Numerics.lean:32-61`, `lean/P12-numbers.txt`, `p12_check.py:10-43` | Independent exact rational recomputation confirms subtotal `1.434929627468625e-40` (`132.356143810225` bits, `4.882813%` of `2^-128`) and remaining allowance `residual = 2.795242914308856e-39` (`128.072222037918` bits, `2^-129 < residual < 2^-128`, `residual / n = 2.665751375492912e-45`). Excludes all `exposureCost` terms, out-of-model channels, simulator runtime, and Rust refinement. |

### 7.2 Verdict

**Now proved (kernel-checked in Lean 4.32.0 under `[propext, Classical.choice, Quot.sound]`):**

1. **All `167,884` symbolic minor entries in Lean (`P12/Cells`..`Certificates`):** `directEntries` (`319^2`), `traceEntries` (`119^2`), `helperEntries` (`209^2`), and `maskEntries` (`91^2`) discharge `Packed.Eval.tests : Honest.Trial.Four.Tests` directly in the kernel (`5.11 GiB` peak RSS, `0` swaps, zero external script premises).
2. **Uniform independent-pool publication bound for the 4-group guard (`P12/Degree`..`Liveness`):** 4th minor degree `≤ 99,566`, combined node degree `≤ 188,190`, per-attempt publication `> 91.02557%` (`Packed.Eval.uniform`), and eight-attempt failure `< 4.208e-9` including private sampling (`Online.liveness`), uniform across all valid witnesses `w` and `u : Schedule.Rest`.
3. **Witness-independent masked-projection simulator and online exposure reduction (`P12/Oracle`..`Result`):** `Wire.interact` simulates `projectedCampaign` within `n * Strict.loss` (`201.16` bits at `n = 2^20`, `Wire.projectedView`) with `65,372`-byte `Sequential.format` outputs (`Wire.simulatorFormat`), `Wire.enlarge`/`Wire.consistent` eliminate the finite-domain artefact, `Online.hashedGuard` couples guard flags up to `collisions`, and `Wire.ownerView` reduces the 128-bit owner campaign target (`n = k = p = 2^20`, `q = 2^96`) to `Wire.exposureCost ≤ 2.795242914308856e-39`.

**Still remaining before the 128-bit privacy target and >128-bit classical security for Aspis V2 are established:**

1. **Discharging `Wire.exposureCost ≤ residual` for the real online prover (privacy):** Instantiate `Online.Arithmetic` with the real V2 payment prover, prove full payment arithmetic correspondence (`z.1 = o` including stopped/skipped coordinates, claims row 49, final certificate rows 50–55, balance, and displacement), bound online disclosure and oracle-consistency errors over hidden tree/rejected-attempt keys (`z.2 \ publish h o`, prior-store collisions, and conflicting disclosures), prove quantitative witness independence and publication liveness for commitment-derived hashed challenges (bounding `collisions` and tree collisions), and prove simulated proofs pass verification.
2. **F5 soundness, F6 extraction cost, and source-to-model refinement:** Define a standalone executable verifier deriving `(Recorded, readCoins, Nodes, claims, stops)` from `(z, p, env, x)`, add inverse public-bytes parsing, construct concrete `Geometry` and `Codes D`, unify Lean 4.36 ArkLib BCH+25 with Lean 4.32, prove Poseidon2 spend semantics, address the SHA-256 collision margin, close F6 extraction cost metering, and prove source-to-model refinement to the compiled Rust prover (`f5w24_prover.rs`, `f5w24_rank.rs`) and SBF v3 verifier and pool ELFs.
