# Independent Referee Report: Explicit Challenge Decoders and Stereographically Scaled Wire Leaves

**Verdict: ACCEPT-WITH-SCOPE.** The four Lean `4.36.0-rc2` modules in `docs/v2-128/lean436/GeomDec/` (merged at commit `f524f183e78`) compile cleanly from scratch in capped scopes under 3.7 GiB RSS with zero warnings, zero `sorry`, and standard axioms only, and they close the three model-side scope limits recorded in [REFEREE-GEOM.md](REFEREE-GEOM.md). Specifically, `v2EquivFDec` and `v2PackingDec` replace the opaque `Fintype.equivFin` and `Fintype.equivOfCardEq` bijections with canonical coordinate-level challenge decoders matching the pinned verifier's base-$p$ carry chain and 15-stage draw order, `ScaledLayout` and `v2ScaledLayout` apply the fibre-dependent factor $(1 + t_{u,s}^2)^{512}$ to raw C1 and C2 wire leaves so that `v2Geometry.inv₀` cancels it identically against the four-point circle fold, `NonVacuity.lean` exercises genuine SHA-256 digests and a valid fee-37 withdrawal, and the four rounding entries in [GEOM.md](GEOM.md) now read `133.6016`, `37.6016`, and `5.6016`. Scope limits remain because none of `GeomDec/*` imports `AspisV2/Funs.lean` (`d43f8547`), the strict canonical byte and leaf decoders in `Decoder.lean` are unreferenced by `ScaledLayout.lean` and `Soundness.lean`, the field-level decoders lift through `noncomputable` `AdjoinRoot.powerBasis`, and `NonVacuity.lean` leaves end-to-end inhabitance of `scaledOnlineAccepted` on a full proof trace open.

Target not yet established for more than 128 bits of classical security without grinding on the pinned Aspis V2 verifier ELF `86bd5702` (`V2-PIN-1`). Establishing the end-to-end contract still requires accepted-run code refinement connecting `AspisV2/Funs.lean` (`d43f8547`) to `scaledOnlineWireFailure` at `(v2Geometry, v2EquivFDec, v2PackingDec, v2ScaledLayout)`, linking the ArkLib proof of `BCH25_Theorem_4_6 G` into the Lean `4.36.0-rc2` build, completing prover zero-knowledge refinement, accounting for the SHA-256 birthday bound (crossing $1/2$ near $Q \approx 2^{127.19}$), Poseidon2 assumptions, and covering the SBF compiler, Solana runtime, and pool settlement boundary.

## Summary of Referee Checks

Before auditing `GeomDec/*`, I ran `bash docs/v2-128/pin_check.sh .` in the worktree at commit `f524f183e78`; all 28 checks passed with 0 failures against `V2-PIN-1` (rewritten verifier ELF `86bd5702`, `AspisV2/Funs.lean` `d43f8547`, base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`).

| Check | Status | Key evidence |
| --- | --- | --- |
| 1. Decoders vs `AspisV2/Funs.lean` (`d43f8547`), canonicality, bijectivity | **PARTIAL** | `ordinarySampleFCarry`, `pairToG`, and all 15 stages of `v2PackingDec` match `AspisV2/Funs.lean` (`d43f8547`) and Rust line by line (and little-endian `Exchange.digest` alignment was proved by probe), verified by manual cross-check because `GeomDec/*` imports no `AspisV2` module. Two-sided bijections are proved for M31, `F`, `G`, base-$p$, and all packing stages; whole-leaf strict decoders prove one-sided round-trips only and are unused by `v2ScaledLayout`, which uses total modular decoders while relying on `parseProof`/`format` for opened-leaf canonicality. |
| 2. Scaled layout `(1 + t^2)^512` factor and `v2ScaledLayout_honest_c1`/`c2` | **CONFIRMED** | `dFactor u s = (1 + tNode (u, s)^2)^512` is proved nonzero and non-unit across all $2^{21}$ fibres, cancels identically in `v2ScaledLayout_U_eq_raw_phi` to match `lane_vals_f`/`fold::phi` on raw C1/C2 leaves, and an independent Lean probe proves `honestCircleWireVal` equals the unscaled four-quadrant evaluation written by `phi_inverse_m31x4` in the pinned prover. |
| 3. Full statements of `v2_scaled_online_byteOracle` and siblings, hypotheses, satisfiability | **CONFIRMED** | Every headline theorem was printed in Lean `4.36.0-rc2`; every premise is an unrestricted adversary/statement/envelope/budget parameter plus `BCH25_Theorem_4_6 G`. Both `v2Codes` and `v2ScaledLayout_paths` are discharged internally, no hypothesis assumes the conclusion, and the hypotheses are jointly satisfiable (with `BCH25_Theorem_4_6 G` proved verbatim in `docs/v2-128/lean-arklib/`). |
| 4. Non-vacuity witnesses (`GeomDec/NonVacuity.lean`) | **PARTIAL** | `realDigest0`, `realDigest1`, `realSaltC1`, and `realSaltC2` match `hashlib.sha256` byte for byte; `expectedLimbs0`/`1`, `fibrePt (0, 0)`, and `dFactor (0, 0)` match exact arithmetic; `realWithdrawal` passes `Payment.validate` with a 2,037-byte public encoding; `realV2User` makes genuinely adaptive initial queries. At $Q \ge 5$, `realV2User` enters a period-3 cached query cycle (proved by probe), and no full proof trace inhabiting `scaledOnlineAccepted` is exhibited. |
| 5. Arithmetic recomputation (`133.6016`, `2^-37.6016`, `2^127.19`) | **CONFIRMED** | Exact Python `Fraction` and 100-digit `Decimal` arithmetic reproduces every proved rational inequality and computed bit figure (`readLimit` $= 2^{-133.60164963}$, $Q = 2^{96}$ bound $= 2^{-37.60164961}$, combined $1/2$ crossing at $\log_2 Q = 127.19036579$, $J(Q) = 1/2$ at $\log_2 Q = 127.20751875$). All four `*.6017` entries in `GEOM.md` are fixed to `*.6016`. |
| 6. Single-file recompilation in capped scopes and `#print axioms` | **CONFIRMED** | All four `GeomDec/*.lean` modules compiled from scratch on `BUILD_HOST` in individual `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes (total 21.86 s, max RSS 3,847,780 KiB, 0 swaps, 0 warnings); all 57 printed declarations plus 13 extra audited definitions depend solely on `[propext, Classical.choice, Quot.sound]`. |

## Ranked Findings

### Finding 1 (Medium, scope boundary): Decoders and fold correspondence are restated model definitions, without formal theorems over `AspisV2/Funs.lean` (`d43f8547`)

None of the four files under `docs/v2-128/lean436/GeomDec/` imports `AspisV2` or references any declaration generated by Aeneas in `AspisV2/Funs.lean` (`d43f8547`). Both `ordinarySampleFCarry` (`GeomDec/Decoder.lean:751-760`) and `rawFoldPhi` (`GeomDec/ScaledLayout.lean:790-796`) are hand-written model copies of the Rust algorithms in `crates/aspis-core/src/field/quintic.rs:611-650` and `crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs:80-126`. Section 6 of [GEOMDEC.md](GEOMDEC.md) states plainly that `AspisV2/Funs.lean` has not yet been proved to refine `scaledOnlineWireFailure`. Readers should therefore treat the tables and source citations in [GEOMDEC.md](GEOMDEC.md) §2 and §3 as manual correspondence checks, corroborated by my line-by-line inspection against `AspisV2/Funs.lean` (`d43f8547`), rather than machine-checked equivalence theorems against the Aeneas output.

### Finding 2 (Medium): Strict canonical leaf and field decoders in `Decoder.lean` are unreferenced by `ScaledLayout.lean` and `Soundness.lean`, and whole-leaf decoders prove one-sided round-trips only

`GeomDec/Decoder.lean` defines strict option-returning decoders `decodeM31Strict`, `decodeFCoordsStrict`, `decodeGCoordsStrict`, `decodeFStrict`, `decodeGStrict`, `decodeC1LeafStrict`, `decodeC2LeafStrict`, and `decodeFoldLeafStrict`, together with canonical byte equivalences `m31BytesEquiv`, `fBytesEquiv`, `gBytesEquiv`, `fWireEquiv`, and `gWireEquiv`. None of these declarations is invoked anywhere in `GeomDec/ScaledLayout.lean` or `GeomDec/Soundness.lean`. Instead, `v2ScaledLayout` (`GeomDec/ScaledLayout.lean:752-767`) calls the total modular decoders `Exchange.Payload.word`, `Geom.decodeFAt`, and `Geom.decodeGAt`, which silently reduce words $\ge p$ modulo $p$. In an independent Lean `4.36.0-rc2` probe (`v2ScaledLayout_accepts_noncanonical`, exit 0, 1.57 s, 3,624,796 KiB RSS), I proved that on a 546-byte C1 leaf whose first M31 limb is `0x7fffffff` ($= p$), `decodeC1LeafStrict` returns `none` while `(v2ScaledLayout.c1 (0, 0) badLeaf 0).1 0` evaluates to `0 : M`.

This totality in `ScaledLayout` is structurally required by the `P4`–`P10` Merkle-extraction framework, because `complete` and `allLeaves` decode every tree position including unopened leaves that never appear on the wire. For the 21 opened wire leaves accepted by `scaledOnlineAccepted`, canonicality (`< p`) and leaf framing are enforced separately by `parseProof` via `Exchange.Strict.Sequential.format` (`P9/Wire.lean:37-40`, checking `wordsOK` across the 672-byte C1+C2 region and 160-byte folded region of all 21 openings) and `openingsAt` (`P9/Wire.lean:127-131`, prepending `[0x10, 0x71]`, `[0x10, 0xf1]`, and `[0x10, 0x72]`). However, `GeomDec/` contains no bridge lemma showing that `format x` implies `decodeC1LeafStrict`/`decodeC2LeafStrict`/`decodeFoldLeafStrict` succeed on `openingsAt x j`, and for whole leaves `Decoder.lean` proves only the one-sided round-trips `decode*LeafStrict (encode*Leaf vals salt) = some (vals, salt)` rather than two-sided bijections onto canonical leaf subtypes or explicit rejection lemmas for malformed tags or lengths.

### Finding 3 (Low): Field-level challenge decoders are marked `noncomputable` in Lean because `F` and `G` are `AdjoinRoot` quotients

[GEOMDEC.md](GEOMDEC.md) §1 and §2 describe `v2EquivFDec` and `v2PackingDec` as "explicit computable decoders". In `GeomDec/Decoder.lean:867-868`, `v2EquivFDec`, `fWireEquiv`, `gWireEquiv`, `pairToG`, `decicBasis`, `affineBatchEquiv`, `foldEquiv`, and `v2PackingDec` sit inside `open scoped Classical` and `noncomputable section`, because `F = AdjoinRoot quintic` and `G = AdjoinRoot quadratic` (`Sound/Field.lean:19,53`) map to and from coordinate tuples through `AdjoinRoot.powerBasis` (`P6/Payload.lean:8-19`). The mathematical substance of the fix from [REFEREE-GEOM.md](REFEREE-GEOM.md) Finding 2 still holds completely: every bijection is canonically specified by the power basis $\{1, X, X^2, X^3, X^4\}$ of $F$ and $\{1, Y\}$ of $G$ rather than an arbitrary choice from `Fintype.equivFin` or `Fintype.equivOfCardEq`, and all coordinate-level definitions (`m31BytesEquiv`, `fBytesEquiv`, `gBytesEquiv`, `baseP5Equiv`, `ordinarySampleFCarry`, `decodeM31Strict`, `decodeFCoordsStrict`, `decodeGCoordsStrict`, `decodeC1LeafStrict`, `decodeC2LeafStrict`, `decodeFoldLeafStrict`) are defined outside `noncomputable section` and are genuinely computable.

### Finding 4 (Low): `realV2User` cycles on cached queries for $Q \ge 5$, and `NonVacuity.lean` exhibits no full proof trace inhabiting `scaledOnlineAccepted`

In `GeomDec/NonVacuity.lean:410-418`, `realV2User` inspects only the head entry `(_, d) :: _` of the trace and emits the constant `realC1Leaf` whenever `n % 3 = 2`. Because `Exchange.byteRun` (`P5/Packing.lean:69-74`) returns the cached answer `(l.lookup k).getD (w 0)` on repeated inputs, once `realC1Leaf` is queried a first time, every subsequent `n % 3 = 2` step receives the same cached digest `d_c1`, causing the following `n % 3 = 1` and `n % 3 = 0` steps to repeat the same cached strings `octets d_c1 ++ [2]` and `octets d_2 ++ [1]` indefinitely. My Lean probe `realV2User_period3_cycle` proved this repetition directly at $Q = 7$ (`tr[2]?.map Prod.fst = some realC1Leaf` and `tr[5]?.map Prod.fst = some realC1Leaf`). On its opening queries, `realV2User` is genuinely adaptive and non-degenerate (`realV2User_nontrivial` proves `tr[0]?.map Prod.fst = some (octets (y 0) ++ [1])` at $Q = 2$), so it is a valid non-trivial caller; nevertheless, at $Q = 1369$, $2^{96}$, and $2^{127}$ it issues at most five distinct oracle queries. Furthermore, while `NonVacuity.lean` witnesses valid payment inputs (`realWithdrawal_valid`), real canonical C1/C2 leaves (`nonvacuity_scaled_wire_leaves`), and real SHA-256 vectors (`nonvacuity_ordinarySampleF_real_digests`), it does not construct a complete 65,372-byte honest proof and matching oracle trace proving that `scaledOnlineAccepted` is inhabited.

## Detailed Evidence by Referee Check

### Check 1: Decoders vs `AspisV2/Funs.lean` (`d43f8547`), Canonicality, and Bijectivity (`PARTIAL`)

I inspected `GeomDec/Decoder.lean` alongside the pinned `AspisV2/Funs.lean` (`d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1`) and the reconstructed rewritten Rust tree (`crates/aspis-core/src/field/quintic.rs`, `decic.rs`, `r0/merkle.rs`, `crates/aspis-r1-cost-probe/src/f5w24_verify.rs`, `f5w24_one_tx.rs`, `f5w24_format.rs`, and `crates/aspis-statement/src/pool_v1/f5w24_terminal.rs`, `f5w24_copy.rs`).

1. **`ordinary_sample_f` and little-endian digest alignment.** Comparing `ordinarySampleFCarry` (`GeomDec/Decoder.lean:751-760`) against `aspis_core.field.quintic.ordinary_sample_f` (`AspisV2/Funs.lean:1220-1403`, `quintic.rs:611-650`) confirms identical 32-bit little-endian word extraction (`U32.from_le_bytes`), identical integer multipliers across all five limbs (`[1,2,4,8,16,32,64,128]`, `[2,8,24,64,160,384,896]`, `[4,24,96,320,960,2688]`, `[8,64,320,1280,4480]`, `[16,160,960,4480]`), and identical Mersenne-31 quotient/remainder steps (`h = a >> 31`, `t = (a & P) + h`, `e = (t + 1) >> 31`, `d = t - e * P`, `carry = h + e`). `mersenneStep_spec` proves every intermediate accumulator stays below $2^{58}$ (avoiding `u64` overflow), and `ordinarySampleFCarry_eq_natToDigits5` proves equality with `natToDigits5 (block.val % p^5)` for all $2^{256}$ digests. Every V2 call site of `f5w24_verify.TranscriptF5.scalar_f` (`AspisV2/Funs.lean:25503,27655,39557,39573`) and `scalar_g` passes `nonzero = false`, so `gamma_sample_f` and `gamma_sample_g` are never executed on the V2 verifier path. My probe `digest_eq_realDigest0` further proved that `Exchange.digest` (`P5/Grammar.lean:37-39`, via `finFunctionFinEquiv`) encodes 32-byte digests in little-endian order matching `ordinary_sample_f`.
2. **`ordinary_sample_g` and 15-stage `v2PackingDec`.** `pairToG` (`Decoder.lean:924-933`) and `ordinarySampleG_spec` (`Decoder.lean:946-953`) match `aspis_core.field.decic.ordinary_sample_g` (`AspisV2/Funs.lean:1410-1416`), which constructs `Decic { lo := ordinary_sample_f block0, hi := ordinary_sample_f block1 }`. All 15 stages of `v2PackingDec` (`Decoder.lean:1014-1029`) match the verifier's transcript schedule: `.copy` maps `v 0..3` to `((lambda1, chi1), (lambda2, chi2))`, matching `wide[13..16]` (`f5w24_verify.rs:575`, `f5w24_terminal.rs:553-556`, `f5w24_copy.rs:520-523`, `P7/Air.lean:25-48`); `.ood` maps three draws outside `Record.excluded = algebraMap M F` to `Triple`, matching `circle_point_from_param_f` (`quintic.rs:594-607`, rejecting `t ∈ M`); `.affineBatch` pairs 58 `F` draws into `g[1..29]` (`f5w24_verify.rs:105-127`, `P5/Grammar.lean:117`); `.fold₀` and `.fold₁` pair two `F` draws into `G`; `.queries` wraps the 64-draw 21-fibre scan; and `.masked` and `.finalRounds` are `Equiv.refl`, so `inRounds_v2PackingDec` holds definitionally.
3. **Bijectivity and canonicality.** Two-sided bijections (`left_inv` and `right_inv`, zero `sorry`) are proved for `m31BytesEquiv`, `fBytesEquiv`, `gBytesEquiv`, `fWireEquiv`, `gWireEquiv`, `baseP5Equiv`, `v2EquivFDec`, `pairToG`, `copyEquiv`, `oodEquiv`, `affineBatchEquiv`, and `foldEquiv`. Leaf tags `[0x10, 0x71]`, `[0x10, 0xf1]`, and `[0x10, 0x72]` and lengths 546, 194, and 194 match `merkle.rs:15-16`, `f5w24_format.rs:36-42`, and `f5w24_one_tx.rs:547-571`. Check 1 is graded **PARTIAL** due to Findings 1, 2, and 3.

### Check 2: Stereographically Scaled Layout and Real Honest Leaves (`CONFIRMED`)

In `GeomDec/ScaledLayout.lean`, `dFactor u s := (1 + Geom.tNode (u, s)^2)^512` is proved nonzero (`dFactor_ne_zero`) and non-unit (`dFactor_ne_one`) symbolically over all $2^{21}$ fibres and 4 lanes without domain enumeration. `v2ScaledLayout` multiplies raw C1 base/mask entries and C2 helper entries at `(u, s)` by `dFactor u s` (respectively `Geom.bHom (dFactor u s)`) and leaves folded `G` leaves unscaled. `v2ScaledLayout_Bword_eq` and `v2ScaledLayout_U_eq_raw_phi` prove that applying `v2Geometry.inv₀` to `scaledFill v2ScaledLayout` cancels `(1 + tNode (u, s)^2)^512` identically on every lane and produces `rawFoldPhi u (fun s => rawBword leaves w (u, s)) j`. Comparing against `f5w24_one_tx.rs:80-126,219-268` and `AspisV2/Funs.lean:24256` confirms that the pinned verifier reads raw unscaled C1/C2 leaf bytes and computes `fold::phi` directly without a $(1 + t^2)^{512}$ factor, so `v2ScaledLayout` aligns the byte-oracle model with the pinned wire convention (resolving Finding 1 of [REFEREE-GEOM.md](REFEREE-GEOM.md)).

To verify that `v2ScaledLayout_honest_c1` and `v2ScaledLayout_honest_c2` describe real V2 prover leaves rather than a circular cancellation of `honestCircleWireVal`, my independent Lean probe proved `honestCircleWireVal_eq_unscaled` (`GeomDecProbe2.lean`, exit 0, zero `sorry`):

```lean
theorem honestCircleWireVal_eq_unscaled (c : IOP.Row → M) (u : Line₁) (s : Lane) :
    let pt := Geom.storedPt (u, s)
    let x := pt.1; let y := pt.2; let yLine := 2 * x ^ 2 - 1
    let h (b : Lane) : M := ((Geom.lineBasis M).poly (fun m => c (m, b))).eval yLine
    honestCircleWireVal (RingHom.id M) c (u, s) =
      h 0 + y * h 1 + x * h 2 + x * y * h 3
```

Comparing this formula against `f5w24_prover.rs:909-920` and `speed_kernels.rs:410-420` (`phi_inverse_m31x4`: `[p0 + q0, p0 - q0, p1 - q1, p1 + q1]` for `p0 = h0 + x*h2`, `p1 = h0 - x*h2`, `q0 = y*h1 + x*y*h3`, `q1 = y*h1 - x*y*h3`) confirms that `honestCircleWireVal` is the exact unscaled four-quadrant circle evaluation that the pinned prover encodes into C1 and C2 leaves.

### Check 3: Full Elaborated Statements, Hypotheses, and Joint Satisfiability (`CONFIRMED`)

Running `#check` directly in Lean `4.36.0-rc2` (`GeomDecProbe.lean`) yielded the complete elaborated signatures of `v2_scaled_online_byteOracle` and every sibling theorem in `GeomDec/Soundness.lean`:

```lean
v2_scaled_sequential_paymentBound : ∀ (u : User) (p : Payment.Public),
  BCH25_Theorem_4_6 G → ∀ (Q : ℕ),
    prob (event fun y => scaledSeqFailure v2Geometry v2EquivFDec v2ScaledLayout
          v2PackingDec p v2Scan Q (byteRun u Q [] y)) ≤
        ↑Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / 2 ^ 95 ∧ factor * readLimit < R

v2_scaled_sequential_byteOracle : ∀ (u : User) (p : Payment.Public),
  BCH25_Theorem_4_6 G → ∀ (Q : ℕ),
    prob (event fun y => scaledSeqWireFailure v2Geometry v2EquivFDec v2ScaledLayout
          v2PackingDec p v2Scan Q (byteRun u Q [] y)) ≤
        ↑Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / 2 ^ 95 ∧ factor * readLimit < R

v2_scaled_run_byteOracle : ∀ (p : Payment.Public) (env : Strict.Run.Envelope) (u : User),
  BCH25_Theorem_4_6 G → ∀ (Q : ℕ),
    prob (event fun y => scaledRunWireFailure v2Geometry v2EquivFDec v2PackingDec
          v2ScaledLayout p env v2Scan Q (byteRun u Q [] y)) ≤
        ↑Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / 2 ^ 95 ∧ factor * readLimit < R

v2_scaled_online_byteOracle : ∀ (p : Payment.Public) (env : Strict.Run.Envelope) (u : User),
  BCH25_Theorem_4_6 G → ∀ (Q : ℕ),
    prob (event fun y => scaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
          v2ScaledLayout p env v2Scan Q (byteRun u Q [] y)) ≤
        ↑Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / 2 ^ 95 ∧ factor * readLimit < R

v2_scaled_online_byteOracle_at_2_96 : ∀ (p : Payment.Public) (env : Strict.Run.Envelope) (u : User),
  BCH25_Theorem_4_6 G →
    prob (event fun y => scaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
          v2ScaledLayout p env v2Scan (2 ^ 96) (byteRun u (2 ^ 96) [] y)) < 1 / 2 ^ 37

v2_scaled_online_byteOracle_at_2_127 : ∀ (p : Payment.Public) (env : Strict.Run.Envelope) (u : User),
  BCH25_Theorem_4_6 G →
    prob (event fun y => scaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
          v2ScaledLayout p env v2Scan (2 ^ 127) (byteRun u (2 ^ 127) [] y)) < 2 / 5

v2_dec_sequential_paymentBound : ∀ (u : User) (p : Payment.Public),
  BCH25_Theorem_4_6 G → ∀ (Q : ℕ),
    prob (event fun y => Strict.Sequential.failure v2EquivFDec v2Geometry v2Layout
          v2PackingDec p v2Scan Q (byteRun u Q [] y)) ≤
        ↑Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / 2 ^ 95 ∧ factor * readLimit < R

v2_dec_sequential_byteOracle : ∀ (u : User) (p : Payment.Public),
  BCH25_Theorem_4_6 G → ∀ (Q : ℕ),
    prob (event fun y => Strict.Sequential.wireFailure v2EquivFDec v2Geometry v2Layout
          v2PackingDec p v2Scan Q (byteRun u Q [] y)) ≤
        ↑Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / 2 ^ 95 ∧ factor * readLimit < R

v2_dec_run_byteOracle : ∀ (p : Payment.Public) (env : Strict.Run.Envelope) (u : User),
  BCH25_Theorem_4_6 G → ∀ (Q : ℕ),
    prob (event fun y => Strict.Run.wireFailure v2EquivFDec v2Geometry v2PackingDec
          v2Layout p env v2Scan Q (byteRun u Q [] y)) ≤
        ↑Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / 2 ^ 95 ∧ factor * readLimit < R

v2_dec_online_byteOracle : ∀ (p : Payment.Public) (env : Strict.Run.Envelope) (u : User),
  BCH25_Theorem_4_6 G → ∀ (Q : ℕ),
    prob (event fun y => Strict.Run.Online.wireFailure v2EquivFDec v2Geometry v2PackingDec
          v2Layout p env v2Scan Q (byteRun u Q [] y)) ≤
        ↑Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / 2 ^ 95 ∧ factor * readLimit < R

v2_readLimit_bracket : readLimit = 659 / 1000 * (1 / 2 ^ 133) ∧
  readLimit ^ 5 < 1 / 2 ^ 668 ∧ 1 / 2 ^ 3341 < readLimit ^ 25
```

Every hypothesis of `v2_scaled_online_byteOracle` and its siblings is either a universally quantified protocol/adversary input (`p`, `env`, `u`, `Q`) or the external proximity-gap hypothesis `BCH25_Theorem_4_6 G` (whose verbatim statement in `Sound/Query.lean` is proved in `docs/v2-128/lean-arklib/` under Lean `v4.36.0`). Both `v2Codes` and `v2ScaledLayout_paths` are proved internally with zero extra hypotheses. Inspecting `ScaledLayout.lean` lines 86–680 confirms that the scaled soundness pipeline lifts the full `P4`–`P10` reduction (`scaledReplace`, `scaledExtractable`, `scaledTransportWin`, `scaledDecodeWire`, `scaledRegistration`, `scaledRestore`, `scaledSequentialPaymentBound`, `scaledRunByteOracle`, `scaledOnlineByteOracle`) without assuming the conclusion or weakening the `Accept` or `extract` predicates.

### Check 4: Non-Vacuity Witnesses (`PARTIAL`)

Independent Python verification (`hashlib.sha256`) confirmed all four cryptographic constants in `GeomDec/NonVacuity.lean:37-63`:

- `SHA-256("ASPIS5BG:v2-f5h-a2t-gaff-b21-q21:sample0")` = `ce737899...755d6ab1`, little-endian integer `80247305026309181983802493819726672210682942179553752762658018608817053922254` (`realDigest0`), base-$p$ limbs `[188997650, 246961915, 1611287387, 1904597255, 1900803278]` (`expectedLimbs0`).
- `SHA-256("ASPIS5BG:v2-f5h-a2t-gaff-b21-q21:sample1")` = `ae58139b...f79140cf`, little-endian integer `93742845298711583372416586128034901791694863951492645452312475033713436219566` (`realDigest1`), base-$p$ limbs `[392597061, 732089500, 284732449, 757704577, 799093530]` (`expectedLimbs1`).
- `SHA-256("ASPIS5BG:v2-f5h-a2t-gaff-b21-q21:salt_c1")` = `36528d34...17c36fae` (`realSaltC1`, 32 bytes).
- `SHA-256("ASPIS5BG:v2-f5h-a2t-gaff-b21-q21:salt_c2")` = `4cd9d838...fbfba1eb` (`realSaltC2`, 32 bytes).

`realWithdrawal` is a genuinely valid fee-37 V2 withdrawal (`transfer = false`, `amount = 1_000_000`, `fee = 37`, `appendIndex = 0 -> 1`, nonzero 32-byte addresses derived from `realSaltC1` and `realSaltC2`) proved to satisfy `Payment.validate realWithdrawal = some realWithdrawal.toStatement` and `(Run.publicBytes realWithdrawal realEnvelope).length = 2037`. `realC1Leaf` (546 bytes) and `realC2Leaf` (194 bytes) carry nonzero honest circle evaluations at fibre `(0, 0)` with real salts, pass strict canonical decoding, recover exact cleared `circleBasis` evaluations via `v2ScaledLayout`, and are proved distinct from the superseded unscaled `Geom.v2Layout` on lane 0. `realV2User` is genuinely adaptive on its opening queries (`realV2User_nontrivial`), subject to the period-3 caching behaviour at $Q \ge 5$ and the absence of a full proof trace inhabiting `scaledOnlineAccepted` noted in Finding 4.

### Check 5: Exact Arithmetic Recomputation (`CONFIRMED`)

Using Python `fractions.Fraction` and 100-digit `decimal.Decimal` directly from the Lean definitions in `Sound/Numbers.lean`, `Sound/Query.lean`, `Sound/Charges.lean`, and `P4/Schedule.lean`:

| Quantity | Proved in Lean | Computed exact value & $-\log_2$ (Python) | `GEOMDEC.md` §5 |
| --- | --- | --- | --- |
| Per-submission bound $R$ | $R \le \frac{7}{10}\cdot 2^{-133}$, $\mathrm{submitLimit}^2 < 2^{-267}$ | $6.2884781534 \times 10^{-41}$, $-\log_2 = 133.5463409712$ (`H`: `133.6247929030`, others: `137.7862027783`) | `133.5463` (match) |
| `readLimit` | $\frac{659}{1000}\cdot 2^{-133}$, $2^{-133.64} < \mathrm{readLimit} < 2^{-133.60}$ | $6.0519591968 \times 10^{-41}$, $-\log_2 = 133.6016496297$ | `133.6016` (match) |
| `factor - 1` | $< 2^{-95}$ | $2.2876775298 \times 10^{-29}$, $-\log_2 = 95.1420310471$ | `95.1420` (match) |
| `factor * readLimit` | $< R$, $(\mathrm{factor}\cdot\mathrm{readLimit})^2 < 2^{-267}$ | $6.0519591968 \times 10^{-41}$, $-\log_2 = 133.6016496297$ | `133.6016` (match) |
| Online bound at $Q = 2^{96}$ | $< 2^{-37}$ | $4.7948561491 \times 10^{-12}$, $-\log_2 = 37.6016496052$ (`J`: $8.1315 \times 10^{-20} = 2^{-63.41503750}$) | `37.6016` (match) |
| Online bound at $Q = 2^{127}$ | $< 2/5 < 1/2$ | $0.3852968750$, $-\log_2 = 1.3759576100$ (STARK: `0.0102968750`, $J = 3/8 + 2^{-130}$) | `1.3760` (match) |
| Linear STARK term at $Q = 2^{128}$ | $\le 7/320 < 2^{-5}$ | $0.0205937500$, $-\log_2 = 5.6016496297$ | `5.6016` (match) |
| $J(Q) = (3Q^2+Q)/2^{257} = 1/2$ | n/a | $\log_2 Q = 127.2075187496$ | `127.2075` (match) |
| Combined $Q\cdot\mathrm{fr} + J(Q) = 1/2$ | n/a | $\log_2 Q = 127.1903657880$ | `127.1904` / `2^127.19` (match) |

Inspection of [GEOM.md](GEOM.md) lines 78, 80, 81, and 83 confirms that all four prior `*.6017` rounding errors were updated to `*.6016`.

### Check 6: Single-File Capped Recompilation and `#print axioms` Audit (`CONFIRMED`)

In a fresh sibling workspace on `BUILD_HOST` reusing compiled non-`GeomDec` `.olean` objects (all 186 shared Lean source files verified byte-identical to the worktree at commit `f524f183e78`, with `lib/GeomDec` absent), I compiled all four `GeomDec/*.lean` modules one file at a time via `docs/v2-128/lean436/check.sh` in individual `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroups (`-j1 -M7000 -DElab.async=false`), using pinned Lean `4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`) and pinned `Aeneas.olean` (`1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608`):

| Target (measured) | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Warnings | SHA-256 (prefix) | `#print axioms` |
| --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| `GeomDec/Decoder.lean` | 0 | 12.77 | 3,847,780 | 0 | 0 | `e38eb5f3` | `[propext, Classical.choice, Quot.sound]` (16 decls) |
| `GeomDec/ScaledLayout.lean` | 0 | 4.67 | 3,684,968 | 0 | 0 | `f4884393` | `[propext, Classical.choice, Quot.sound]` (17 decls) |
| `GeomDec/Soundness.lean` | 0 | 1.71 | 3,626,196 | 0 | 0 | `2a915e13` | `[propext, Classical.choice, Quot.sound]` (11 decls) |
| `GeomDec/NonVacuity.lean` | 0 | 2.71 | 3,655,100 | 0 | 0 | `1826b48c` | `[propext, Classical.choice, Quot.sound]` (13 decls) |

Total measured compile time was `21.86` s, maximum peak RSS was `3,847,780` KiB (`3.67` GiB), swaps were `0`, and warnings were `0`. Independent referee probes (`GeomDecProbe.lean`, 1.46 s, 3,623,480 KiB RSS; `GeomDecProbe2.lean`, 1.57 s, 3,624,796 KiB RSS, 0 swaps) printed all headline theorem signatures, verified 13 additional unprinted declarations (`decodeM31Strict`, `decodeFStrict`, `decodeGStrict`, `decodeC1LeafStrict`, `decodeC2LeafStrict`, `decodeFoldLeafStrict`, `v2PackingDec_roundOrder`, `realDigest0`, `realDigest1`, `realC1Leaf`, `realC2Leaf`, `realWithdrawal`, `realV2User`) to depend exclusively on `[propext, Classical.choice, Quot.sound]`, and proved `digest_eq_realDigest0`, `v2ScaledLayout_accepts_noncanonical`, `honestCircleWireVal_eq_unscaled`, and `realV2User_period3_cycle` with standard axioms only and zero `sorry`.

## Precise Surviving Claim

Subject to `BCH25_Theorem_4_6 G` (proved verbatim in `docs/v2-128/lean-arklib/` under Lean `v4.36.0`, not yet linked into the Lean `4.36.0-rc2` build), `docs/v2-128/lean436/GeomDec/` proves in Lean `4.36.0-rc2` with standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. Explicit canonical byte-to-field bijections (`m31BytesEquiv`, `fBytesEquiv`, `gBytesEquiv`, `fWireEquiv`, `gWireEquiv`, `baseP5Equiv`, `v2EquivFDec`, `pairToG`, and 15-stage `v2PackingDec`) whose coordinate-level carry chain (`ordinarySampleFCarry`) and draw order match `AspisV2/Funs.lean` (`d43f8547`) by manual inspection, removing `Fintype.equivFin` and `Fintype.equivOfCardEq` from the byte-oracle instantiations.
2. Fibre-indexed stereographic wire-leaf scaling (`ScaledLayout`, `v2ScaledLayout`, `dFactor_ne_zero`, `dFactor_ne_one`) that cancels `(1 + tNode (u, s)^2)^512` identically against `v2Geometry.inv₀` (`v2ScaledLayout_U_eq_raw_phi`) and recovers exact cleared `circleBasis` evaluations from unscaled honest C1 and C2 circle leaves (`v2ScaledLayout_honest_c1`, `v2ScaledLayout_honest_c2`, matching `phi_inverse_m31x4`).
3. Re-instantiated sequential, strict-run, and online byte-oracle soundness bounds (`v2_scaled_sequential_paymentBound`, `v2_scaled_sequential_byteOracle`, `v2_scaled_run_byteOracle`, `v2_scaled_online_byteOracle`, plus `< 2^-37` at $Q = 2^{96}$ and `< 2/5` at $Q = 2^{127}$) on real V2 data (`realWithdrawal`, `realEnvelope`, `realV2User`), with verified rational bracket $2^{-133.64} < \mathrm{readLimit} < 2^{-133.60}$ (`133.6016` bits).

These theorems establish a model-level byte-oracle soundness target aligned with the pinned V2 wire format and challenge decoders, while code-to-model refinement from `AspisV2/Funs.lean` (`d43f8547`), formal bridging of the strict leaf decoders to `parseProof`, full witness inhabitance of `scaledOnlineAccepted`, ArkLib unification, prover refinement, and on-chain settlement/runtime correspondence remain open.

## Where This Comes From

Branch `v2-128-geomdecref` from merged commit `f524f183e78` (`V2-PIN-1`, rewritten verifier ELF `86bd5702`, `AspisV2/Funs.lean` `d43f8547`, base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`). Audited files: `docs/v2-128/GEOMDEC.md`, `docs/v2-128/GEOM.md`, `docs/v2-128/REFEREE-GEOM.md`, `docs/v2-128/lean436/GeomDec/*.lean`, `docs/v2-128/lean436/Geom/*.lean`, `docs/v2-128/lean436/Sound/*.lean`, `docs/v2-128/lean436/P4/*.lean`, `docs/v2-128/lean436/P5/*.lean`, `docs/v2-128/lean436/P6/Payload.lean`, `docs/v2-128/lean436/P7/Air.lean`, `docs/v2-128/lean436/P9/Wire.lean`, and `docs/v2-128/lean436/P10/*.lean`, cross-checked against `AspisV2/Funs.lean` (`d43f8547`) and the reconstructed `V2-PIN-1` Rust sources. Single-file Lean recompilations and referee probes ran on `BUILD_HOST` under `BUILD_USER` in isolated `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` cgroup scopes.
