# Independent Referee Report: V2 Disclosed-Nullifier Redirect Closure

**Verdict: ACCEPT-WITH-SCOPE.** The seventeen Lean 4.36.0-rc2 modules in [docs/v2-128/redirect](redirect/) and [docs/v2-128/redirect2](redirect2/) prove that same-nullifier withdrawal redirects on fresh public bytes collapse the campaign residual term identically (`remainder = 0`) under two explicit named Poseidon2-24 assumptions (`OwnerNfPre` and `NullifierCR`), while charging honest proof disclosure through the refereed adaptive privacy bound `Joint.campaignBound(n, Q, 0, 0)` inside `overhead(n, Q)`. Every module recompiled cleanly from empty object directories on `BUILD_HOST` in capped memory scopes with exit status `0`, zero swaps, zero `sorry`, and `#print axioms` matching [redirect/axioms.tsv](redirect/axioms.tsv) and [redirect2/axioms.tsv](redirect2/axioms.tsv). Independent exact rational recomputation matched every cell and SHA-256 digest in both [redirect/grid.csv](redirect/grid.csv) and [redirect2/grid.csv](redirect2/grid.csv), and direct inspection of the pinned `V2-PIN-2` Rust sources and `AspisV2Pool/Funs.lean` (`19acebaa`) confirmed every destination-determining field check. Five scope conditions govern adoption: renaming or namespacing `redirect/Reduction.lean` before unified manifest inclusion because it collides with `refine/Reduction.lean` (`SELECTION-V2.tsv` row `760`), recording the gap between Poseidon2-24's `128`-bit round-number parameterisation (`R_F = 8`, `R_P = 22`) and the ideal-permutation `179.16`-bit extrapolation in `ownerBound`, naming wallet key uniformity and cross-key independence as prerequisites of same-nullifier redirect resistance itself, retaining `accounted` (`U = 3840 Q`) and `Interleaved.lean`'s parent condition as open obligations, and noting that overall classical security above `128` bits without grinding on the compiled one-transaction `V2-PIN-2` path remains unestablished.

Target not yet established for overall classical security above `128` bits without grinding within `1,300,000` compute units (CU) for verification and pool settlement in one Solana transaction after proof staging. Throughout this report, quantities are labelled as **proved** (established by Lean 4.36.0-rc2 verification, exact rational arithmetic, or direct source inspection), **measured** (observed directly from Lean compilation or runtime logs on `BUILD_HOST`), or **estimated** (derived analytically from work formulas).

## 1. Pin verification and summary of checks

Before inspecting any redirect file, I ran both pin checks on commit `17dd4d208c43c3d18ec784d402b86fbf78ac5bd9` (`v2-128-redirectref`). `bash docs/v2-128/pin_check2.sh .` passed all `33` checks with `0` failures against verifier ELF `86bd5702` (`AspisV2/Funs.lean` `d43f8547`) and `V2-PIN-2` Pool ELF `af42551c` (`AspisV2Pool/Funs.lean` `19acebaa`), and `bash docs/v2-128/pin_check.sh .` passed all `28` verifier checks with `0` failures. A source scan across all seventeen Lean modules in `redirect/` and `redirect2/` (including the three Python-generated files `Reference.lean`, `Coupling.lean`, and `Witness.lean`) and the eleven referee probes in [redirect2/Referee/RedirectProbe.lean](redirect2/Referee/RedirectProbe.lean) found `0` occurrences of `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `implemented_by`, or `extern`.

| Check | Classification | Subject | Independent finding |
|---|---|---|---|
| 1 | `PARTIAL` | `OwnerNfPre` and `NullifierCR` statement, instantiation, honest-proof disclosure, bit-level plausibility, and non-circularity ([OwnerGame.lean](redirect2/OwnerGame.lean), [Disclosure.lean](redirect2/Disclosure.lean), [Bound.lean](redirect2/Bound.lean)) | Exact Lean statement, domain-separated Plonky3 Poseidon2-24 instantiation (`0x41530001` vs `0x41530002`), citations, privacy-bound discharge of honest proofs via `Joint.campaignBound`, and non-circularity are **proved** (`probe_owner_nf_domain_separation`, `probe_unbounded_meter_refutes_ownerNfPre`). Scope gaps: `ownerBound` (`179.163555` bits at `Q = 2^96`, `~288.4`-bit preimage scale) and `crBound` (`91.497035` bits, `~155`-bit birthday scale) extrapolate ideal-permutation scaling past Plonky3's `128`-bit round-number parameterisation (`R_F = 8`, `R_P = 22`), `games128_k40` evaluates `t > 2^141 > 2^128`, and `meter` plus `U = 3840 Q` remain external obligations. |
| 2 | `PARTIAL` | Composition, `remainder = 0`, key independence, and averaging versus per-victim events ([Disclosure.lean](redirect2/Disclosure.lean), [Bound.lean](redirect2/Bound.lean), [Joint.lean](redirect2/Joint.lean)) | `remainder = 0` holds genuinely for same-nullifier withdrawal redirects (`no_remainder`) and generalises to any same-nullifier fresh redirect predicate (`probe_general_same_nullifier_no_remainder`). `avg` over `Keys h` equals the exact multi-user ("any-victim") joint probability over uniform independent keys (`probe_avg_eq_joint_prob`) and dominates every individual victim (`probe_per_victim_le_any_victim`, `probe_markov_bad_keys`). Scope gaps: wallet key uniformity and cross-key independence are required for same-nullifier redirects themselves rather than only for cross-nullifier theft as [REDIRECT2.md](REDIRECT2.md#L83) states, `covers` does not yet partition corrupted keys from honest keys in one family, `V2.Redirect2.sound` restricts `target` to withdrawal destinations, and `View I` omits terminal output `V`. |
| 3 | `CONFIRMED` | Destination audit on `V2-PIN-2` (`pair_forest_w24.rs`, `f5w24_types.rs`, `vault.rs`, `AspisV2Pool/Funs.lean`) | Direct inspection of the pinned `V2-PIN-2` sources (`c3677e1d`, `aaa23318`, `25199ff7`, `bb67958d`, `e3e05f9c`) and `AspisV2Pool/Funs.lean` (`19acebaa`) **proved** that every destination-determining field of `PaymentPublic24` and `PairForestTerminalRequest24` is canonically validated, hashed into the initial Fiat-Shamir SHA-256 absorption and `ASR24V01` `binding_24`, and checked by the Pool with `verify_return_data_w24` (`Funs.lean:38881`) running before `settle_custody_w24` (`Funs.lean:38891`). [REDIRECT.md](REDIRECT.md#L90) audited the superseded `V2-PIN-1` Pool (`a0f5175f`), while [REDIRECT2.md](REDIRECT2.md#L63-L79) accurately re-audited `V2-PIN-2`. |
| 4 | `PARTIAL` | Exact recomputation of `grid.csv`, clean recompilation from empty object dirs, `#print axioms`, and replay-manifest collisions ([replay/](replay/)) | Independent Python `Fraction` arithmetic matched all `9` rows of [redirect/grid.csv](redirect/grid.csv) and all `9` rows (`20` columns, `36` SHA-256 digests) of [redirect2/grid.csv](redirect2/grid.csv) with `0` mismatches. Clean recompilation from empty object directories passed `10/10` targets in `redirect/` (`19.92` s, peak `4,615,748` KiB, `0` swaps), `7/7` in `redirect2/` (`40.74` s, peak `4,236,544` KiB, `0` swaps, `0` warnings), and `11/11` probes in `RedirectProbe.lean` (`2.15` s, `3,981,384` KiB, `0` swaps, `0` warnings), matching all axiom records. Hard collision found: `redirect/Reduction.lean` (`module = Reduction`) collides directly with `refine/Reduction.lean` (`SELECTION-V2.tsv` row `760`), which is transitively required by `campaign/Forward.lean` and `redirect/Interleaved.lean`. `redirect2/` has `0` top-level collisions with `SELECTION-V2.tsv`. |

## 2. Check 1: `OwnerNfPre` and `NullifierCR`

### 2.1 Exact Lean statements and pinned nullifier instantiation

In [redirect2/OwnerGame.lean](redirect2/OwnerGame.lean#L10-L115) and [redirect/Opening.lean](redirect/Opening.lean#L12-L18), verified verbatim by `probe_ownerNfPre_exact_statement` and `probe_nullifierCR_exact_statement` in [RedirectProbe.lean](redirect2/Referee/RedirectProbe.lean#L21-L35), the assumptions and underlying sponge definitions have the following exact Lean statements:

```lean
abbrev Key := Payment.Digest          -- Fin 10 → M
abbrev Keys (h : ℕ) := Fin h → Key
abbrev Input20 := Fin 20 → M
abbrev Answers (k : ℕ) := Fin k → Option Input20

structure Schedule (h m : ℕ) where
  idx : Fin m → Fin h
  salt : Fin m → Key

structure Public (h m : ℕ) where
  pk : Fin h → Key
  serial : Fin m → Payment.Digest

def owner (x : Key) : Key :=
  let init : StateM := fun i => if i = 14 then 0x41530001 else if i = 15 then 10 else 0
  let msg : StateM := fun i => if hi : i < 10 then x ⟨i,hi⟩ else 0
  fun i => blockState init msg 11 i.val

def initial25 : StateM := fun i => if i = 14 then 0x41530002 else if i = 15 then 20 else 0
def nf (x : Input20) : Payment.Digest :=
  fun i => blockState (blockState initial25 (first x) 11) (second x) 11 i.val

def input (d : Schedule h m) (x : Keys h) (j : Fin m) : Input20 :=
  fun i => if hi : i.val < 10 then x (d.idx j) ⟨i.val,hi⟩ else d.salt j ⟨i.val-10,by omega⟩

def publish (d : Schedule h m) (x : Keys h) : Public h m :=
  ⟨fun i => owner (x i), fun j => nf (input d x j)⟩

def guessed (x : Keys h) (a : Answers k) :=
  ∃ i y, a i = some y ∧ ∃ r, keyPart y = x r

def clash (d : Schedule h m) (x : Keys h) (a : Answers k) :=
  ∃ i y, a i = some y ∧ ∃ j, y ≠ input d x j ∧ nf y = nf (input d x j)

def ownerBound (t h m : ℕ) : ℚ :=
  if h + 2*m ≤ t ∧ (t : ℚ) < pM^10 then
    min 1 ((t : ℚ) * (h / (pM^10 - t) + ((h : ℚ) + m) / (pM^14 - t) +
      2*(m : ℚ) / (pM^24 - t - h - 2*m) + ((h : ℚ) + m) * pM^14 / (pM^24 - t)))
  else 1

def crBound (t : ℕ) : ℚ :=
  if (t : ℚ) < pM^10 then min 1 ((2 * (t.choose 2 : ℚ) + t) * (pM^14 / (pM^24 - t)))
  else 1

abbrev Meter (h m k : ℕ) (Ω : Type) :=
  Schedule h m → PMF Ω → (Public h m → Ω → Answers k) → (Public h m → Ω → ℕ) → Prop

def within (meter : Meter h m k Ω) (d : Schedule h m) (μ : PMF Ω)
    (a : Public h m → Ω → Answers k) (t : ℕ) :=
  ∃ cost, meter d μ a cost ∧ ∀ p ω, cost p ω ≤ t

def OwnerNfPre (meter : Meter h m k Ω) : Prop :=
  ∀ d μ a t, within meter d μ a t →
    avg (fun x : Keys h => mass μ (fun ω => guessed x (a (publish d x) ω))) ≤
      (ownerBound t h m : ℝ)

def NullifierCR (meter : Meter h m k Ω) : Prop :=
  ∀ d μ a t, within meter d μ a t →
    avg (fun x : Keys h => mass μ (fun ω => clash d x (a (publish d x) ω))) ≤
      (crBound t : ℝ)
```

Direct comparison with the pinned Rust overlay [f5w24_statement.py](f5w24_statement.py#L510-L600) (`hash_fields_24`, `derive_owner_key_24`, `derive_nullifier_24`) and `crates/aspis-statement/src/spend.rs:14-15` confirms (**proved** by source inspection) that `owner` and `nf` instantiate the exact pinned width-24 Plonky3 0.6.1 Poseidon2 sponge over `M = F_p` (`p = 2^31 - 1`, rate `r = 14`, capacity `c = 10`, S-box exponent `5`, `R_F = 8`, `R_P = 22`). Both sponges use additive absorption into lanes `0..13` followed by `external_linear_24`, four initial full rounds, `22` partial rounds, and four final full rounds, outputting lanes `0..9`. `owner` initialises lane `14` to `DOMAIN_OWNER_KEY = 0x41530001` and lane `15` to length `10` with one permutation block, while `nf` initialises lane `14` to `DOMAIN_NULLIFIER = 0x41530002` and lane `15` to length `20`, absorbs `sk[0..9] || salt[0..3]` in block `25`, and absorbs `salt[4..9]` with eight zero padding words in block `26`. `probe_owner_nf_domain_separation` verifies in Lean that both capacity lanes `14` and `15` are distinct in `M`. In addition, [redirect/Permutation.lean](redirect/Permutation.lean#L80-L116) and [redirect/Opening.lean](redirect/Opening.lean#L127-L149) prove from the AIR equations alone that every valid spend witness evaluates this exact two-block `nf` construction on its copied key and salt words.

The citations in [OwnerGame.lean](redirect2/OwnerGame.lean#L98-L103) and [REDIRECT2.md](REDIRECT2.md#L21) are appropriate and honest about scope: Rogaway and Shrimpton (FSE 2004) for the multi-target hash game conventions, Grassi, Khovratovich, and Schofnegger (AFRICACRYPT 2023) for Poseidon2, and Bertoni, Daemen, Peeters, and Van Assche (EUROCRYPT 2008) for the sponge ideal-permutation model, with an explicit statement that `ownerBound` is a concrete fixed-permutation hypothesis rather than a theorem derived from those references. The bound is expressed explicitly as a function of `Q` via `work n Q k U = U + 5912 * (Q + 1124 * n) + 99014419355 * k` (`allSlots`, `chargedAll`), subject to the external work allowance `U` and abstract predicate `meter` in `accounted`.

### 2.2 Attacker view, honest-proof leakage, and non-circularity

In `OwnerNfPre`, the adversary `a` receives `publish d x` (all `h` owner digests and all `m` published nullifiers) together with full knowledge of the schedule `d` (including all key indices and all `m` public salts) and independent coins `ω` drawn from `μ`. Disclosing all `m` salts in `d` strengthens the adversary relative to a wallet that keeps salts private.

Honest proofs from `Wire.real` are not assumed away inside `OwnerNfPre`. Instead, for every fixed key vector `x`, `V2.Redirect2.sound` ([Bound.lean](redirect2/Bound.lean#L49-L59)) invokes `V2.Redirect.sound`, which invokes `V2.Campaign.simulate` ([Simulation.lean](campaign/Simulation.lean#L125)) and applies the refereed adaptive privacy theorem `campaignPrivacy`. That hybrid step replaces all `n` real `65,372`-byte proofs by simulated proofs drawn from `simWorldLaw` at explicit statistical distance `Joint.campaignBound(n, Q, 0, 0)` (`2^(-130.242762)` at `n = 2^20`, `Q = 2^96`), which is charged inside `overhead(n, Q)`. After that transition, `(build (publish d x)).family`, the adaptive client tree, the simulator tape `sw`, and `algorithm build (publish d x) sw` depend only on `publish d x` and fresh coins, never on the secret keys `x` or honest witnesses `w x`. During the real interaction, `Client I V n Q` observes every `65,372`-byte proof returned by `.pay` and can branch adaptively on it (as `Joint.adaptive` does by slicing `c1_root` from proof bytes `[16..48]`), so all information leaked by honest proofs to the adaptive client is genuinely charged through `campaignPrivacy`.

Neither `OwnerNfPre` nor `NullifierCR` hides the redirect-resistance conclusion. Neither assumption mentions Circle STARKs, SHA-256, Fiat-Shamir transcripts, verification, extraction, payment destinations, or fees; all of those pieces are proved in Lean (`publicBytes_ne_of_destination_ne`, `campaignPrivacy`, `Close_interact_coupled`, `recoverBatch`, `allSlots`, `Permutation.block`, and `Opening.opened`). Moreover, `probe_unbounded_meter_refutes_ownerNfPre` ([RedirectProbe.lean](redirect2/Referee/RedirectProbe.lean#L86-L133)) proves `¬ OwnerNfPre (fun _ _ _ _ => True)` at `h = 1, m = 0, k = 4, t = 1` by exhibiting four fixed keys that win with probability `4 / p^10 > ownerBound 1 1 0`, establishing that `OwnerNfPre` is non-vacuous and depends strictly on the work meter `meter`. What remains external is `accounted`: Lean does not prove that a concrete classical RAM or circuit implementation of `algorithm build` runs within `U + batchSteps` steps (with `U = 3840 Q` in the numerical grid).

### 2.3 Plausibility of `179.16` bits against Poseidon2-24 security claims

An independent term-by-term evaluation of `ownerBound(t, 2^20, 2^20)` at `Q = 2^96`, `k = 2^20`, `U = 3840 Q` (`t = 772,633,040,839,105,924,043,352,273,059,840 ≈ 2^109.251482` elementary steps) gives:

| Term in `ownerBound(t, h, m)` | Ideal-permutation event | Exact `-log2` at `Q = 2^96, k = 2^20` |
|---|---|---:|
| `t * h / (p^10 - t)` | Forward key guesses on `0x41530001` or `0x41530002` block 1 | `180.748518` |
| `t * (h + m) / (p^14 - t)` | Inverse completion guesses on `h + m` published digests | `303.748518` |
| `t * 2m / (p^24 - t - h - 2m)` | Hits on `2m` hidden intermediate nullifier states | `613.748518` |
| `t * (h + m) * p^14 / (p^24 - t)` | Accidental `10`-word prefix hits across `h + m` targets | `179.748518` |
| **Sum `ownerBound`** | Combined multi-target key recovery (`≈ 3 h t / p^10`) | **`179.163555`** |

Two distinct regimes separate generic capacity scaling from Poseidon2's concrete round-number security claims:

1. **Generic ideal-permutation capacity.** With `c = 10` M31 words (`310` bits), an ideal random permutation on `M^24` gives `155`-bit birthday collision resistance (`p^5`, yielding `crBound ≈ 2^-91.497035` at `t ≈ 2^109.25`) and `~288.4`-bit multi-target key recovery (`p^10 / (3 h)` for `h = m = 2^20`, yielding `ownerBound ≈ 2^-179.163555` at `t ≈ 2^109.25`). The four terms of `ownerBound` accurately upper-bound the ideal-permutation multi-target game, because each forward query fixes one `10`-word prefix and can therefore test at most `h` secret keys whether it queries the owner domain or a nullifier block-1 domain with a scheduled salt.
2. **Concrete Plonky3 0.6.1 round-number design target (`128` bits).** Plonky3 0.6.1 selects `R_F = 8`, `R_P = 22` for Mersenne31 Poseidon2 width `24` (`d = 5`) using the Poseidon2 round-number methodology (Grassi et al., AFRICACRYPT 2023) for a **128-bit** security target against statistical, interpolation, and Gröbner basis / CICO attacks, not for `155`-bit collision security or `288`-bit preimage security. At `Q = 2^96`, `probe_work_regime_and_single_victim` proves `t < 2^110` elementary steps (roughly `~2^101` Poseidon2-24 permutations), which lies well below `2^128`, and no published attack breaks full 30-round width-24 Mersenne31 Poseidon2 in under `2^110` steps. Even so, claiming `ownerBound(t) ≈ 2^-179.16` and `crBound(t) ≈ 2^-91.50` assumes that the fixed 30-round permutation behaves like an ideal permutation far below its `128`-bit round-number design floor. Specifically, keeping `openingBound(t)` smaller than `overhead(2^20, 2^96) ≈ 2^-37.60` requires concrete advantage strictly below `2^-37.60` at `t ≈ 2^109.25` (at least `~147` work-normalised bits in elementary steps, or `~139` bits in permutation evaluations); a hypothetical `128`-bit attack with advantage `t / 2^128 ≈ 2^-18.75` would dominate `overhead`. At `Q = 2^128`, `probe_work_regime_and_single_victim` proves `t > 2^141 > 2^128`, so `games128_k40` evaluates the ideal-permutation formula outside Poseidon2's `128`-bit design regime (though at `Q = 2^128`, SHA-256's birthday term `J(s) > 1` already drives `total > 1`).

## 3. Check 2: Composition, `remainder = 0`, Key Independence, and Averaging

### 3.1 Genuine collapse of `remainder` and scope of `target`

In [redirect2/Disclosure.lean](redirect2/Disclosure.lean#L58-L95), `covers_of_openings` uses `Opening.opened` (`redirect/Opening.lean:127`) to bind every honest family nullifier to `nf(input d x l)`, `diverted_hit` (`redirect/Reduction.lean:52-63`) extracts a valid witness `y` via `runBatch` whose `opening y` hashes to the same nullifier, and `hit_game` partitions `opening y` by equality with `input d x l` into `guessed` (`OwnerNfPre`) and `clash` (`NullifierCR`). Hence `diverted` implies `wins` pointwise on every simulator tape `sw` and every key tuple `x`, making `remainder ... (wins d build x) = 0` genuinely (`no_remainder`).

The proved theorems `V2.Redirect.sound`, `V2.Redirect2.sound`, and `V2.Redirect2.destination` instantiate `target` solely for withdrawal-destination redirects (`a.pay.transfer = false`, `(family i).data.transfer = false`, equal nullifiers, unequal `destination`). However, `probe_general_same_nullifier_no_remainder` ([RedirectProbe.lean](redirect2/Referee/RedirectProbe.lean#L209-L234)) proves that `remainder = 0` holds identically for any predicate `target'` whose matched offers share the disclosed request's nullifier, including fee-payout redirects, fee-amount changes, withdrawal-amount changes, transfer-to-withdrawal mode flips, recipient-commitment changes, and delivery-digest changes, while `probe_payout_and_delivery_redirects_preserve_witness` confirms that changing `payout` or `envelope.delivery` alters `publicBytes` while preserving `keyTrace sk` for every `sk`. Cross-nullifier theft remains outside `W` and requires an authenticated pool history with the full collision suite.

### 3.2 Wallet key entropy freshness and cross-key independence

In `OwnerGame.lean` and `Bound.lean`, `avg` computes the unweighted mean over all `x : Keys h = Fin h → (Fin 10 → M)`. That choice encodes two wallet-side requirements that must be named explicitly for real deployments: every owner key `x_r` must be drawn uniformly from `M^10` (`~310` bits of entropy), and the `h` distinct keys `x_0, ..., x_{h-1}` must be mutually independent and independent of the public schedule `d` and the attacker's auxiliary state. (`Schedule.idx : Fin m → Fin h` is arbitrary, so a single owner key may safely be reused across multiple notes and spends with distinct salts; the independence requirement applies across the `h` distinct keys.)

[REDIRECT2.md](REDIRECT2.md#L83) currently mentions wallet key entropy only as "enforcing fresh wallet key entropy and authenticated pool history for cross-nullifier theft claims". That phrasing understates the dependency: fresh, uniform, cross-key independent wallet entropy is already a prerequisite of `V2.Redirect2.sound` and `V2.Redirect2.destination` for same-nullifier redirect resistance itself.

### 3.3 Averaging over keys versus per-victim security

For a concrete fixed permutation and fixed public keys, a worst-case bound `∀ x, Pr[realLoss(x)] ≤ ε` is impossible because an adversary with one fixed key `x*` hard-coded succeeds with probability `1` on `x = x*`. Sampling keys uniformly inside the experiment is therefore the standard security game.

In `Bound.lean`, `probe_avg_eq_joint_prob` ([RedirectProbe.lean](redirect2/Referee/RedirectProbe.lean#L139-L154)) proves that `avg (fun x : Keys h => mass (law x) (ev x))` equals the exact joint probability `mass ((uniformOfFintype (Keys h)).bind fun x => (law x).map fun y => (x, y)) (fun p => ev p.1 p.2)`. Because `attempt` and `realLoss` trigger whenever the attacker redirects any user in the family, `avg_x Pr[attempt(x)]` is the multi-user ("any-victim") security event `Pr_{x, coins}[∃ victim r, attacker redirects victim r]`, rather than an average over victims. Three consequences follow from this event structure.

1. **Per-victim dominance under uniform keys.** `probe_per_victim_le_any_victim` proves that for any fixed victim index `r₀ : Fin h`, the probability of redirecting victim `r₀` is at most `avg_x Pr[attempt(x)] ≤ min 1 (total n Q k U h m)`.
2. **Conditional key-tuple tail bound.** `probe_markov_bad_keys` proves Markov's inequality over `Keys h`: for any threshold `c > 0`, the fraction of key tuples `x` with `realLoss(x) ≥ c` is at most `min 1 (total n Q k U h m) / c`.
3. **Single-victim (`h = 1`) instantiation versus mixed compromised pools.** Because `V2.Redirect2.sound` is polymorphic in `h`, setting `h = 1, m = 2^20` models one honest victim making up to `2^20` spends against an attacker who creates any number of its own keys locally, yielding `ownerBound(t, 1, 2^20) < 2^-180` at `Q = 2^96` (`probe_work_regime_and_single_victim`). However, `covers` ([Disclosure.lean](redirect2/Disclosure.lean#L58-L59)) requires every honest request `j : I` in `(P x).family` to use a key in `x : Keys h`. If a single shared honest proving oracle serves both fresh-key victims and users with weak or compromised keys in the same `family`, `V2.Redirect2.sound` does not separate those two subsets without partitioning `family` and restricting `target` to the fresh-key subset.

Finally, as noted in [REFEREE-CAMPAIGN.md](REFEREE-CAMPAIGN.md#L54), `View I = Exchange.Trace × List I` omits the client's terminal value `V` (inherited from `Campaign.lean`), while `Interleaved.lean`'s `linkedCall` parent condition remains unproved for general accepting verifier executions and `Positive.lean`'s `requests` client ignores honest proof responses.

## 4. Check 3: Destination Audit on `V2-PIN-2`

I hashed and inspected the reconstructed `V2-PIN-2` Rust files and strict Aeneas emission on `BUILD_HOST`: `pair_forest_w24.rs` (`c3677e1d...`), `f5w24_types.rs` (`aaa23318...`), `vault.rs` (`25199ff7...`), `r1_pool_adapter_w24.rs` (`bb67958d...`), `f5w24_verify.rs` (`e3e05f9c...`), and `AspisV2Pool/Funs.lean` (`19acebaa...`). Every file matched its pinned `V2-PIN-2` SHA-256 digest byte for byte.

1. **Canonical decoding and Fiat-Shamir transcript binding.** `PaymentPublic24::decode` (`f5w24_types.rs:408-467`) rejects any length other than `316` bytes, rejects non-zero trailing padding `[312..316]`, rejects non-zero withdrawal padding `[200..204]`, checks canonical `< P` limbs on `asset_id` and all digests, and calls `validate()` (`f5w24_types.rs:334-369`), enforcing non-zero `pool`, `deployment_domain`, `destination_token_account` (on withdrawals), `0 < amount < VALUE_LIMIT`, `fee_amount < VALUE_LIMIT`, and `(fee_amount == 0) == (fee_payout_token_account == [0; 32])`. In `r1_pool_adapter_w24.rs:516-535`, `pay_bytes = &data[113..429]` is passed directly inside `CanonicalPublicSlices` into `verify_unobserved_with_slices` -> `read_state_f5_with_slices` (`f5w24_verify.rs:339-385`), which hashes `DOMAIN || DOMAIN_TAG || 0 || u32_le(2037) || "ASF24V01" || pay_bytes || output_lane || checkpoint_seq || live_seq || live_tree_bytes || afterstate_bytes || c1_root` with SHA-256 before sampling any challenge, and then hashes `pay_bytes` into `binding_24` (`r1_pool_adapter_w24.rs:538-559`) for the `ASR24V01` return data.
2. **Pool checks and execution order on `V2-PIN-2`.** Every destination-determining field is checked by `pair_forest_w24.rs` and `vault.rs` and reflected at the exact lines cited in [REDIRECT2.md](REDIRECT2.md#L67-L77) in `AspisV2Pool/Funs.lean` (`19acebaa`):
   - `check_inputs_identity_w24` (`pair_forest_w24.rs:896-932`, `Funs.lean:36363, 36370, 36509`) verifies `pool`, `deployment_domain`, `asset_id`, `anchor_sequence`, `anchor_root`, `output_lane`, and non-zero `destination_token_account` against authenticated `master`, `ckpt`, and `lane` accounts.
   - `validate_terminal_fee_and_hints_w24` (`pair_forest_w24.rs:1548-1563`) checks `fee_amount < VALUE_LIMIT` and rejects non-zero vault bump hints on zero-fee private transfers (Finding F4).
   - `plan_spend_layout_w24` (`pair_forest_w24.rs:878-879`) enforces exact account count and `require_unique_accounts(accounts)`, preventing destination, fee-payout, and vault aliasing.
   - `validate_delivery_carrier_w24` (`pair_forest_w24.rs:1567-1589, 1708-1713`) checks the instructions sysvar and matches the `ASC8` delivery carrier against `req.payment.delivery_digest()` before custody planning.
   - `plan_custody_transfers_w24` (`pair_forest_w24.rs:1189-1301, 1720-1730`, `Funs.lean:37332-37650`) passes `w.destination_token_account`, `w.amount`, `req.payment.fee_payout_token_account()`, and `fee_amount` directly into `plan_legacy_withdrawal_transfer_from_identity_v1` (`vault.rs:505-614`, verifying `*mint_account.key == expected_mint`, `*destination_account.key == *destination`, mints, vault authority, and non-native/no-delegate/no-close-authority constraints) and `plan_native_withdrawal_transfer_from_identity_v1` (`vault.rs:997-1061`, verifying native identity, vault PDA, `*destination_account.key == *destination`, system ownership, empty data, writable, non-executable, and rent floor). For SPL fees, `fee_account_indices_w24` (`pair_forest_w24.rs:1175-1184`) maps `[mint, vault, payout, authority, token_program]` accurately for both `withdrawal = false` (`shift = 0`) and `withdrawal = true` (`shift = 1`).
   - `prepare_marker_account_24` (`pair_forest_w24.rs:1734-1745`) derives the deterministic zero-bump B1 `create_with_seed` nullifier marker (Finding F1), and `validate_verifier_and_proof_accounts_w24` (`pair_forest_w24.rs:1595-1646, 1748-1757`) enforces supported verifier loader and policy owner (Finding F2).
   - `verify_return_data_w24` (`pair_forest_w24.rs:1374-1420, 1791-1792`, `Funs.lean:38101, 38881`) recomputes `binding_24` over `req.payment.encode()` and rejects any mismatch **before** `settle_custody_w24` (`pair_forest_w24.rs:1331-1369, 1795-1802`, `Funs.lean:37815, 38891`) executes any lamport or SPL Token transfer, and `settle_spl_plan_w24` checks exact post-CPI vault and destination balance deltas (`validate_exact_withdrawal_delta_v1`).

While [REDIRECT.md](REDIRECT.md#L15-L27,L90) documented line numbers from the now-superseded `V2-PIN-1` Pool (`a0f5175f`), [REDIRECT2.md](REDIRECT2.md#L63-L79) re-audited `V2-PIN-2` (`af42551c`, `19acebaa`) completely and accurately.

## 5. Check 4: Grid Recomputation, Clean Recompilation, Axioms, and Replay Manifest Collisions

### 5.1 Independent exact recomputation of `grid.csv`

Without importing `redirect/evaluate.py`, `redirect2/evaluate.py`, or `campaign/evaluate.py`, I recomputed every entry of [redirect/grid.csv](redirect/grid.csv) and [redirect2/grid.csv](redirect2/grid.csv) directly from the Lean formulas using Python `fractions.Fraction` and `80`-digit `decimal.Decimal` logarithms (`p = 2^31 - 1`, `M = 2^256`, `N = 2^21`, `n = h = m = 2^20`, `U = 3840 Q`, `s = Q + 1124 n`, `t = U + 5912 s + 99014419355 k`). All `9` rows of `redirect/grid.csv` and all `9` rows (`20` columns, including every `9`-decimal logarithm and all `36` exact hex-ratio SHA-256 digests of `A`, `W`, `raw`, and `full`) of `redirect2/grid.csv` matched with `0` mismatches (**proved**). Running `bash docs/v2-128/redirect/replay.sh --check` and `bash docs/v2-128/redirect2/replay.sh --check` also passed all source, fixture (`1,254` keys, digest `b780a12c...`), and grid checks.

### 5.2 Clean recompilation from empty object directories and `#print axioms`

I created a new sibling workspace on `BUILD_HOST` under `BUILD_USER` and ran [redirect/replay.sh](redirect/replay.sh) from an empty `build-redirect/` directory, followed by [redirect2/replay.sh](redirect2/replay.sh) from an empty `build-redirect2/` directory pointing `REDIRECT` to `build-redirect/`, followed by [redirect2/Referee/RedirectProbe.lean](redirect2/Referee/RedirectProbe.lean) in `build-probe/`. Every Lean `4.36.0-rc2` (`b35cb10cf2ce`) invocation ran inside its own `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroup with `lake env lean -j1 -M7000 -DElab.async=false` and `0` swaps (**measured**).

| Suite / Target | Source SHA-256 prefix | Exit | Wall (s, measured) | Peak RSS (KiB, measured) | Swaps | Warnings | `#print axioms` result |
|---|---|---:|---:|---:|---:|---:|---|
| `redirect/Fresh.lean` | `ac5223c330bb` | `0` | `1.77` | `3,938,100` | `0` | `0` | `propext`, `Classical.choice`, `Quot.sound` (`4` decls) |
| `redirect/Reference.lean` (gen.) | `10ad0a16c039` | `0` | `2.68` | `3,788,784` | `0` | deprecated `if_pos`/`if_neg` | `propext`, `Classical.choice`, `Quot.sound` (`1` decl) |
| `redirect/Permutation.lean` | `a782d076b85b` | `0` | `1.98` | `3,776,664` | `0` | `0` | `propext`, `Classical.choice`, `Quot.sound` (`1` decl) |
| `redirect/Opening.lean` | `f6246a2d03fe` | `0` | `2.55` | `3,784,040` | `0` | `0` | `propext`, `Classical.choice`, `Quot.sound` (`3` decls) |
| `redirect/Reduction.lean` | `86f492e08566` | `0` | `1.89` | `3,948,016` | `0` | `0` | `propext`, `Classical.choice`, `Quot.sound` (`4` decls) |
| `redirect/Coupling.lean` (gen.) | `ac20d39384d4` | `0` | `1.67` | `3,942,856` | `0` | `0` | `propext`, `Classical.choice`, `Quot.sound` (`1` decl) |
| `redirect/Interleaved.lean` | `7e2bc766be46` | `0` | `2.42` | `4,615,748` | `0` | `0` | Standard (`unprogrammed`); standard + `5` Aeneas host externs (`transferCall`, `interleaved`) |
| `redirect/Support.lean` | `c2363c0c5ae8` | `0` | `1.56` | `3,947,352` | `0` | `0` | `propext`, `Classical.choice`, `Quot.sound` (`2` decls) |
| `redirect/Positive.lean` | `25bf1cc85a8a` | `0` | `1.83` | `3,949,984` | `0` | `0` | `propext`, `Classical.choice`, `Quot.sound` (`1` decl) |
| `redirect/Composition.lean` | `30eccbd43f75` | `0` | `1.57` | `3,943,188` | `0` | `0` | `propext`, `Classical.choice`, `Quot.sound` (`3` decls) |
| `redirect2/OwnerGame.lean` | `06ef50fdb47c` | `0` | `1.63` | `3,952,572` | `0` | `0` | `propext`, `Quot.sound` (+ `Classical.choice` on `avg_*`, `4` decls) |
| `redirect2/Disclosure.lean` | `c4c5d158fa11` | `0` | `1.73` | `3,953,544` | `0` | `0` | `propext`, `Classical.choice`, `Quot.sound` (`7` decls) |
| `redirect2/Bound.lean` | `df8f4b86decd` | `0` | `1.69` | `3,946,300` | `0` | `0` | `propext`, `Classical.choice`, `Quot.sound` (`2` decls) |
| `redirect2/Enclosure.lean` | `95901769ed0e` | `0` | `2.70` | `3,960,668` | `0` | `0` | `propext`, `Classical.choice`, `Quot.sound` (`6` decls) |
| `redirect2/Witness.lean` (gen.) | `0ecbb194a234` | `0` | `28.94` | `4,236,544` | `0` | `0` | `propext`, `Classical.choice`, `Quot.sound` (`4` decls) |
| `redirect2/Joint.lean` | `36862167c6fd` | `0` | `2.44` | `3,985,108` | `0` | `0` | `propext`, `Classical.choice`, `Quot.sound` (`3` decls) |
| `redirect2/Summary.lean` | `dbcd0ce4561a` | `0` | `1.61` | `3,931,984` | `0` | `0` | `propext`, `Classical.choice`, `Quot.sound` (`13` decls) |
| `redirect2/Referee/RedirectProbe.lean` | `b57a14df5635` | `0` | `2.15` | `3,981,384` | `0` | `0` | `propext`, `Classical.choice`, `Quot.sound` (`11` probes) |

All `23/23` axiom records in `redirect/` and all `39/39` axiom records in `redirect2/` matched [redirect/axioms.tsv](redirect/axioms.tsv) and [redirect2/axioms.tsv](redirect2/axioms.tsv) identically. Total measured wall times were `19.92` s for `redirect/*`, `40.74` s for `redirect2/*`, and `2.15` s for `RedirectProbe.lean`.

### 5.3 Module-name collisions with the unified replay manifest (`docs/v2-128/replay`)

Scanning all `1,094` compiled modules in [docs/v2-128/replay/SELECTION-V2.tsv](replay/SELECTION-V2.tsv) against all seventeen modules in `redirect/*` and `redirect2/*` established two findings (**proved** by direct manifest and import-graph traversal):

1. **Hard collision on `Reduction` (`redirect/Reduction.lean` vs `refine/Reduction.lean`).** `docs/v2-128/redirect/Reduction.lean` has top-level module name `Reduction`, which collides directly with `docs/v2-128/refine/Reduction.lean` (`SELECTION-V2.tsv` order `760`, `module = Reduction`, SHA-256 `cef8513b47cb...`). Tracing the import graph confirms that `campaign/Forward.lean` transitively requires `refine/Reduction.lean` along the chain `Forward -> fwd8.Adaptive8 -> fwd8.Oracle8 -> fwd8.Compose8 -> fwd8.TopForward8 -> fwd8.SupertraceLift -> fwd8.DecoderBridge -> QueryWeightRefine -> PoseidonArithmetic -> Square -> Reduction`, and `redirect/Interleaved.lean` imports `Forward`. In `redirect/replay.sh`, compilation succeeds only because `$PWD` (`redirect/Reduction.olean`) shadows `$FORWARD/lib/Reduction.olean` after `Square.olean` was already compiled separately. In the single-`lib/` replay harness [verify-v2.sh](replay/verify-v2.sh), both modules map to `lib/Reduction.olean` and cannot coexist. Before `redirect/*` and `redirect2/*` are added to `SELECTION-V2.tsv`, `redirect/*` must be placed under a dedicated module prefix such as `Redirect.*` (or `redirect/Reduction.lean` renamed, with imports updated in `redirect/Composition.lean` and `redirect2/OwnerGame.lean`).
2. **Zero top-level collisions for `redirect2/*` itself.** None of `OwnerGame`, `Disclosure`, `Bound`, `Enclosure`, `Witness`, `Joint`, or `Summary` collides with any module name in `SELECTION-V2.tsv`, `campaign/*`, or `redirect/*` (earlier `Checks` and `Audit` collisions with `campaign/` were already resolved). A minor build-path caution also applies to `redirect2/Referee/RedirectProbe.lean`: because `COST2REF/lib` already owns a `Referee/` directory (`Referee/XCost2Probe.olean`), a probe build directory containing `Referee/` must not precede `COST2REF/lib` on `LEAN_PATH`.

## 6. Verdict and required scope conditions

**Verdict: ACCEPT-WITH-SCOPE.** The mathematical closure of the disclosed-nullifier redirect term (`remainder = 0`) and its composition with adaptive campaign privacy and `V2-PIN-2` destination checks are sound and cleanly reproduced in Lean `4.36.0-rc2`. Adoption into the unified `V2-PIN-2` proof ledger and any downstream security reporting must carry five scope conditions:

1. **Resolve the `Reduction` module collision** before adding `redirect/*` and `redirect2/*` to `docs/v2-128/replay/SELECTION-V2.tsv` (`redirect/Reduction.lean` vs `refine/Reduction.lean`, row `760`).
2. **State the Poseidon2-24 quantitative security scope explicitly:** `ownerBound` (`179.16` bits at `Q = 2^96`) and `crBound` (`91.50` bits at `Q = 2^96`) are concrete fixed-permutation assumptions extrapolating ideal-permutation capacity scaling beyond Plonky3 0.6.1's `128`-bit round-number target (`R_F = 8, R_P = 22`), and `games128_k40` evaluates `t > 2^141 > 2^128`.
3. **Promote wallet key uniformity and cross-key independence** to an explicit prerequisite of same-nullifier redirect resistance (`V2.Redirect2.sound`, `V2.Redirect2.destination`) rather than listing it only under cross-nullifier theft, and note that `covers` does not yet separate fresh-key honest users from compromised keys inside one shared family.
4. **Track remaining reduction and model boundaries:** `meter` and `accounted` (`U = 3840 Q`), extending `target` from withdrawal destinations to all same-nullifier payment fields (straightforward via `probe_general_same_nullifier_no_remainder`), widening `View I` to include `V`, proving `Interleaved.lean`'s `linkedCall` parent condition for all accepting verifier runs, and certifying an accepting log with successful honest proof disclosure for `Positive.lean`.
5. **Retain the open overall V2 contract status:** overall classical security above `128` bits without grinding on the pinned one-transaction `V2-PIN-2` path (`af42551c`, `86bd5702`, `1,300,000`-CU budget) remains unestablished until the SHA-256 birthday crossing before `Q = 2^128`, full verifier/prover/pool refinement, cross-nullifier theft with authenticated history, and SBF/runtime correspondence are closed.

## Where this comes from

Audited on branch `v2-128-redirectref` at base commit `17dd4d208c43c3d18ec784d402b86fbf78ac5bd9` against `V2-PIN-2` (`bash docs/v2-128/pin_check2.sh .`: `33/33` passed; `bash docs/v2-128/pin_check.sh .`: `28/28` passed; verifier ELF `86bd5702`, `AspisV2/Funs.lean` `d43f8547`, Pool ELF `af42551c`, `AspisV2Pool/Funs.lean` `19acebaa`). Independent probes live in [docs/v2-128/redirect2/Referee/RedirectProbe.lean](redirect2/Referee/RedirectProbe.lean) (`b57a14df5635...`). All Lean `4.36.0-rc2` (`b35cb10c`) compilations ran sequentially from empty object directories on `BUILD_HOST` under `BUILD_USER` inside `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `0` swaps, zero Rust/overlay edits, and no deployments or network transactions.
