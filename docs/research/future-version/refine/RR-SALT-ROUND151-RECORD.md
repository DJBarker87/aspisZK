# RR-SALT round 151

Proved the quantitative one-call salt-candidate good-submass estimate from round 149's no-read law and round 150's queried bound. Proved its conservative coordinate sum, its original-law form with every doubled collision and entropy charge retained, and a 66-candidate attachment to the actual submitted parsed leaf-preimage material. N2 is PARTIAL: these material events have not been identified with the corrected instrumented terminal event, and the unrouted stored-label event is not bounded. Stopped at that N2 event-attachment boundary, before M3 D0. M4 A2/A3, M5 RR_end_R3 and its complete size table, and M6 remain open. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's corrected execution transport toward obligations 14 and 13. All new results are model event/mass or arithmetic theorems. None is a source-to-model refinement or the composed END result.

## Accepted boundary and owner contract

Read RR-SALT-ROUND150-RECORD.md first. No round-151 record existed. Round 150 at d08312b8c5d is reused unchanged at its accepted masked one-call scope. The required RR-SALT reviews, RR-LEAN reviews 152-154 and 159-221, missing-label definitions, consumer directions, window/stopped kernels and fresh-salt inventory law were read. Origin was fetched and merged before writing new sources; already up to date. Only new round-151 files are added. No wallet or account key was created, removed or changed.

Owner ruling, 25 November 2026, relayed by the privacy lead:

> an honest spend the attacker observes counts as one unit of attacker work, alongside each submitted proof and each hash query. So this lane's per-honest-call terms are acceptable only if PROVED and at most one unit of 2^-100 per call: state each per-call term's size against that line. It is an accounting rule, not a credit; the target is unchanged.

## N2: exact event and carrier

`candidateHit candidates a z` means that the 32-byte encoding of a equals the final-32-byte suffix of one of W candidate strings. `candidates` is an arbitrary function of the actual adversary's complete view, including its submitted Input and its own ordered oracle answers. Its type has exactly W slots; no constraint on an issued address or submitted byte is assumed. Padding and repeated candidate slots are allowed.

`goodCandidateMass` uses exactly round 149/150's product of NZ seed vectors, installed salt vectors and independent replacement salt, followed by the same observationProgram and reserved table. Its score keeps seed injectivity, BOTH salt-injectivity indicators, the accepted-only opening exclusion, and candidateHit at the old selected salt. It does not require the three inputs to be unread. `good_candidate_bound` splits the score into no-read and queried submasses and proves, per selected coordinate,

```
goodCandidateMass <= W/2^256 + 8*n*Z/(2^256-1) + 2*Z/2^256.
```

`masked_candidate_bound` derives the first term from round 149's nonnegative-score domination and a finite union of fresh uniform salt tests. The same-coordinate law is never normalized by the mass of a good event. The queried contribution is exactly round 150's theorem; it is not replaced by a pre-call view estimate. Z counts only the issued reads of post, repeats included. No honest, diagnostic or terminal-verifier read is charged to Z in the parser instance below.

`observed_salt_at` identifies the diagnostic family salt with its actual installed coordinate by the observation characteristic equation, the named built-family projection and one list lookup. It never reduces the height-18 tree. `candidateEvent` then states the same opening exclusion and the same candidateHit directly on the original observation data. `originalCandidateMass` is this event's mass before installing any derivation values.

`original_candidate_bound` uses round 145's original_good_bound, with p the named observation program and an unused entropy-coin argument. The entropy-free installed submass is dominated by goodCandidateMass. Dropping that entropy indicator is justified by nonnegativity; the excluded complement keeps its displayed charge. The original mass is at most the three terms above PLUS

```
seedTwo n = 2 * 4*n*(8*n-1)/(2^256-1)
saltTwo n = 2 * choose(24*n*262144,2)/2^256
entropyTerm n = 8*n*(2/2^256)^16.
```

The doubled seed term is deliberately retained, even though the seed indicator is shared across the two worlds. Both old/replacement salt collisions remain accounted for. No collision law is conditioned on a non-collision event.

## Candidate, coordinate, call and read multipliers

Write M = 2^256, A = 8n, K = 8*3*262144 = 6,291,456 and N = Kn. B is the selected coordinate-tuple count; `Target n` includes call, attempt, family and leaf position. `good_coordinate_sum` proves the SUM OF LOCAL SUBMASSES is at most

```
F + SQ + LQ
F  = B*W/M
SQ = B*Z*A/(M-1)
LQ = 2*B*Z/M.
```

`original_coordinate_sum` proves the sum of original local masses is at most those three terms PLUS

```
SB = B * 2*4*n*(8*n-1)/(M-1)
LB = B * 2*choose(N,2)/M
EF = B * A*(2/M)^16.
```

Every coordinate is conservatively assigned its own two-world exclusion. Thus SB, LB and EF carry B as well; no claim that the exclusions can be shared across this sum is made. For one full call set B = K. Summing local estimates across n calls gives B = Kn and retains the n already in A and N. The derivation arm is not silently charged only once, and no extra family multiplier is hidden inside it. A smaller eligible-coordinate census can be supplied explicitly.

These sums are not identified with a union-event mass on one adaptive campaign. In particular, the forced diagnostics vary with the selected attempt. The observable post still receives only the actual honest reply. A2/A3 must provide the chronological history and law pairing before the sum can be substituted into corrected orderedEnd. The present statement does not assert that pairing as a premise.

## Actual submitted parsed-preimage material

`parsedCandidates` uses AspisOneTx.parseSummed on the actual Input.stored. Its 66 slots enumerate all three parsed kinds and all 22 parsed positions. Failed parsing supplies padding only. `parsedTarget` is an EVENT: the actual stored bytes parse and one of those 66 leaf inputs equals the selected honest family's salted input, with the opening exclusion retained.

`parsed_target_included` proves this event is contained in candidateEvent for parsedCandidates: the index is kind*22+pos, and famAddr_suffix extracts the same observed salt. No proposition requiring the adversary to submit an honest leaf is assumed. `parsed_mass_bound` therefore bounds that event on the original one-call observation law by

```
66/M + A*Z/(M-1) + 2*Z/M + seedTwo n + saltTwo n + entropyTerm n.
```

`parsed_sum_and_unit` gives its coordinate sum with B explicit and proves K*66*2^100/M < 1. This enumerator does not scan arbitrary stored-label windows, and it does not claim to cover the unrouted stored-label arm. It uses the already defined model parser; no claim about pinned Rust parsing is made.

## Hypothesis audit

- OrderedData, ShowPlan and post are the unchanged executable model interfaces. Private inputs are supplied separately from the seed tape by that interface; no new independence premise is introduced.
- PublishFactors D shown is the existing structural publication factorisation. Its actual pinned-prover instance remains open. The theorem does not package the requested probability bound inside an honest-code hypothesis.
- The final mass theorems add only the existing resource budget `forall H reply, (eval H (post reply)).1.length <= Z`. This does not restrict query addresses, oracle answers or submitted bytes. It is an issued-read budget, not a first-read budget.
- `masked_candidate_bound` and `observed_salt_at` take fixed-seed injectivity. The final masses average every NZ seed vector and keep injectivity as an indicator, or charge its complement in the original-law theorem.
- Old and replacement global salt injectivity remain event indicators. They are not premises on every sampled vector.
- The opening exclusion applies only if the selected attempt is the actually accepted published attempt. There is no opening condition on a rejected, terminal, exhausted or unexecuted attempt. This accepted-only implication is not proof that a terminal missing-label witness exists.
- The candidate function and its finite slot type are scoring data. The parser instance derives its count 66 from its enumerator. The parsed equality and parse success occur only inside parsedTarget; they are not final-theorem assumptions on an adversary.
- targets may repeat. No injective target enumeration or adversary submission restriction is needed for an upper bound on a sum.
- `base : Input` is round 150's proof-only cut-output datum; it does not change post.
- Private helper cached_le assumes pointwise score domination and discharges it at the use. No transport or event-mass premise remains in the public quantitative bounds.

## Per-honest-call units

This table prices the conservative local coordinate sum with B = K and W = 66, in units of 2^-100. Decimal displays are rounded evaluations of the exact rational expressions. At both stated n points every listed per-call contribution is strictly below one unit, PROVED. The F, amplified SB/LB/EF comparisons are new; the SQ/LQ comparisons reuse round 150's queried_terms_one and queried_terms_million unchanged.

| n | Z | F: 66 candidate tests | SQ: seed-query | LQ: two leaf-query tests | SB: doubled seed exclusion | LB: doubled salt exclusion | EF: entropy exclusion | comparison |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 1 | 4.545857e-39 | 5.510130e-40 | 1.377532e-40 | 3.857091e-39 | 2.726303e-27 | 4.003671e-1191 | each < 1, proved |
| 1 | 2^40 | 4.545857e-39 | 6.058452e-28 | 1.514613e-28 | 3.857091e-39 | 2.726303e-27 | 4.003671e-1191 | each < 1, proved |
| 2^20 | 1 | 4.545857e-39 | 5.777790e-34 | 1.377532e-40 | 4.846761e-27 | 2.997602e-15 | 4.198154e-1185 | each < 1, proved |
| 2^20 | 2^40 | 4.545857e-39 | 6.352747e-22 | 1.514613e-28 | 4.846761e-27 | 2.997602e-15 | 4.198154e-1185 | each < 1, proved |

At n = 1000 the corresponding exclusion entries are SB = 4.407553e-33, LB = 2.726303e-21 and EF = 4.003671e-1188. F and LQ do not change; SQ is 5.510130e-37 at Z = 1 and 6.058452e-25 at Z = 2^40. These intermediate arithmetic displays do not claim a separate new comparison theorem. `candidate_exclusion_unit_checks` also checks the arithmetic candidate-count points W = 1 and W = 2^40. Those generic points are not assertions about the stored-label census.

Multiply all entries by n for the full conservative sum of local bounds. This is not M5's complete END size table. Exact event inclusions and laws add charge 0, at most the one-unit line; the new candidate component and amplified exclusions above are priced separately.

## Exact stopping point

N2's local quantitative salt-candidate estimate, its collision/entropy accounting, its explicit coordinate sum and its submitted parsed-preimage material instance are delivered. N2 AS REQUESTED remains partial at the event attachment: there is no theorem here that identifies the corrected indexed terminal/stored candidates with these local events on orderedEnd. In particular, a salt law does not by itself supply an independent law for an unqueried hidden LABEL in an arbitrary stored window. No zero bound for that arm is asserted.

Next concrete deliverable: attach the selected corrected honest leaf, its accepted-attempt opening exclusion and its parsed terminal preimage to this candidate event on the current one-call observation, and separately discharge the unrouted stored-label branch or use a proved terminal-only consumer with its residual decomposition re-established. Then identify the entropy-free installed good submass of that consumer with the local submasses before claiming N2 complete. Do not substitute the coordinate sum directly into orderedEnd.

M3 D0 is NOT reached. The round-108 joint satisfier is still only a satisfier of its earlier visit-level premise list; round 146's example is still only a local publication-factor instance. No concrete datum satisfying their FULL corrected joint conjunction is claimed here.

Pinned-prover instance obligations remain: private-expander noninterference; actual dependent payload, transcript, scanner and acceptance inputs; publication factorisation; opening paths, positions and wire encoding; every retry, rejection, terminal-error and exhaustion branch; seed/salt/entropy sampling versus the product carrier; corrected indexed stage/cache/marker/inventory instrumentation; terminal consumer and history/law pairing on nodeC. These are instance/refinement obligations, not new cryptographic assumptions.

M4 A2 (one-call history/law pairing) and A3 (campaign induction) are not reached. M5 RR_end_R3 and its complete term table are not reached. M6 is not reached: no end-theorem cone list or FORMAT CHECK is asserted without RR_end_R3.

Inherited ten-item status is unchanged at its accepted earlier scope: items 1-3 at visit/stage scope; corrected indexed ordered-campaign construction/replay for items 4-5 open; item 6 partial; item 7 only for the earlier premise list; item 8's corrected quantitative attachment open; items 9-10 open.

## Source evidence reused

No Rust inspection was repeated and no new source finding is made. Reused round 146/147's accepted seed-reader inventory at c88da9f6fbd and its spend chain: crates/aspis-wallet/src/spend.rs:93,107 → crates/aspis-r1-cost-probe/src/publication_binding.rs:12,22 → crates/aspis-r1-cost-probe/src/RealR1_publication.rs:139-145,116-125,104-108,51-61 → crates/aspis-r1-cost-probe/src/prover.rs:916-926,949-966 → prove_masked_attempt_timed_with_digest (:246-258) → prove_masked_with_attempt (:282-334, salt setup :321) → derive_private_salts (:411-422, step :417) → derive_private_salt_step (:1057-1059) → crates/aspis-prover/src/state_only_entropy.rs:791-808, seed in the hash input at :807. The accepted inventory identified no additional spend-path seed reader. This is reused evidence, not whole-program refinement.

## Validation

Ten final focused X20 module compiles exit 0, one per new module. Every public theorem audit has only propext, Classical.choice and Quot.sound. Twenty attempts, including failed source versions, are recorded in RR-SALT-ROUND151-RECEIPTS.json. Every failed source version is retained in git; no failed attempt supplies final evidence. The committed path list is RR-SALT-ROUND151-PATH-LIST.json, sha256 27c5bfd2e2ccd1881f87fd478a6c1f839f669fedab419299dfed62d57240d26d. Receipts contain the module, source hash/revision, attempt, exit, wall time, peak RSS, swap, cgroup cap, axioms output and ordered relative LEAN_PATH.

Fresh attempts 1-5 resolved finite/classical existential and equality-decision mismatches; attempt 6 uses explicit indicator equalities. Good attempt 1 corrected the logical read split and already-solved conditional branches; attempt 2 passes. Original attempt 1 reached the default elaboration recursion guard while specializing a cached-law statement. Attempt 2 factors the generic cached comparison before specialization and keeps the named observation opaque. Subsequent local fixes discharge seed/salt injectivity by contradiction, identify complete/reserved and installed forms, and remove proof-only entropy-coin dependence from the event's decision procedure. Original attempt 5 passes. No memory-pressure termination occurred, and no limit was raised. One connection failed before the fourth original attempt started; the absent receipt was checked before the launch was retried. No unchanged compile or full regression was repeated.

All launches checked HOLD and used one capped slot at a time. MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Maximum recorded peak RSS was 4,790,544 KiB; swap was 0 throughout. Dependency objects were reused by reference, with the lane overlay first, the read-only main RR overlay second, then the X20 roots. All started jobs completed. Mac free space was checked before each commit and the merge operation.

landing check exits 0.

## Exact public statements

All statements are in AspisRR.RoundSalt151, with the namespace opens from their source files. Definitions in these new files and the explicitly named earlier interfaces fix the complete events and carriers; there is no hidden probability premise.

`AspisRRSalt151Fresh.lean:33`

```lean
theorem masked_candidate_bound {Private : Type} {n W : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input)
    (candidates : View Bytes State Input → Fin W → Bytes) :
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        observationMass D shown s v m k f i r (v (coordinate m k f i)) post
          (candidateScore candidates)
      else 0)) ≤ (W:ℚ)/(2:ℚ)^256
```

`AspisRRSalt151Good.lean:38`

```lean
theorem good_candidate_bound {Private : Type} {n W : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input)
    (candidates : View Bytes State Input → Fin W → Bytes)
    (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    goodCandidateMass D shown m k f i post candidates ≤
      (W:ℚ)/(2:ℚ)^256 + (8*n:Nat) * (Z:ℚ)/((2:ℚ)^256-1) + 2*Z/(2:ℚ)^256
```

`AspisRRSalt151Actual.lean:25`

```lean
theorem observed_salt_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s) (v : Values n)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (H : Bytes → State) (post : Reply → Program Bytes State Input) :
    observedSalt (eval (RoundSalt147.installed D s v H)
      (observationProgram D s m k post)).2 f i = v (coordinate m k f i)
```

`AspisRRSalt151Original.lean:47`

```lean
theorem original_candidate_bound {Private : Type} {n W : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input)
    (candidates : View Bytes State Input → Fin W → Bytes) (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    originalCandidateMass D shown m k f i post candidates ≤
      (W:ℚ)/(2:ℚ)^256 + (8*n:Nat)*(Z:ℚ)/((2:ℚ)^256-1) + 2*Z/(2:ℚ)^256 +
      seedTwo n + saltTwo n + entropyTerm n
```

`AspisRRSalt151Census.lean:23`

```lean
theorem good_coordinate_sum {Private : Type} {n B W : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown) (targets : Fin B → Target n)
    (post : Reply → Program Bytes State Input)
    (candidates : View Bytes State Input → Fin W → Bytes) (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    (∑ j : Fin B, goodCandidateMass D shown (targets j).1 (targets j).2.1
      (targets j).2.2.1 (targets j).2.2.2 post candidates) ≤
      (B:ℚ)*W/(2:ℚ)^256 + (B:ℚ)*Z*guessRate n
```

`AspisRRSalt151Sum.lean:23`

```lean
theorem original_coordinate_sum {Private : Type} {n B W : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown) (targets : Fin B → Target n)
    (post : Reply → Program Bytes State Input)
    (candidates : View Bytes State Input → Fin W → Bytes) (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    (∑ j : Fin B, originalCandidateMass D shown (targets j).1 (targets j).2.1
      (targets j).2.2.1 (targets j).2.2.2 post candidates) ≤
      (B:ℚ)*W/(2:ℚ)^256 + (B:ℚ)*Z*guessRate n +
      (B:ℚ)*seedTwo n + (B:ℚ)*saltTwo n + (B:ℚ)*entropyTerm n
```

`AspisRRSalt151Sizes.lean:40`

```lean
theorem candidate_exclusion_unit_checks :
    candidateCallUnits 1 < 1 ∧ candidateCallUnits (2^40) < 1 ∧
    amplifiedSeedUnits 1 < 1 ∧ amplifiedSaltUnits 1 < 1 ∧ amplifiedEntropyUnits 1 < 1 ∧
    amplifiedSeedUnits (2^20) < 1 ∧ amplifiedSaltUnits (2^20) < 1 ∧
      amplifiedEntropyUnits (2^20) < 1
```

`AspisRRSalt151Parsed.lean:39`

```lean
theorem parsed_target_included {n : Nat} (shown : ShowPlan)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144) (d : Observation) :
    parsedTarget shown m k f i d → candidateEvent shown m k f i parsedCandidates d
```

`AspisRRSalt151Preimage.lean:29`

```lean
theorem parsed_mass_bound {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    parsedMass D shown m k f i post ≤
      66/(2:ℚ)^256 + (8*n:Nat)*(Z:ℚ)/((2:ℚ)^256-1) + 2*Z/(2:ℚ)^256 +
      seedTwo n + saltTwo n + entropyTerm n
```

`AspisRRSalt151PreimageSum.lean:24`

```lean
theorem parsed_sum_and_unit {Private : Type} {n B : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown) (targets : Fin B → Target n)
    (post : Reply → Program Bytes State Input) (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    ((∑ j : Fin B, parsedMass D shown (targets j).1 (targets j).2.1
      (targets j).2.2.1 (targets j).2.2.2 post) ≤
      (B:ℚ)*66/(2:ℚ)^256 + (B:ℚ)*Z*guessRate n +
      (B:ℚ)*seedTwo n + (B:ℚ)*saltTwo n + (B:ℚ)*entropyTerm n) ∧
      candidateCallUnits 66 < 1
```

Status: target not yet established.
