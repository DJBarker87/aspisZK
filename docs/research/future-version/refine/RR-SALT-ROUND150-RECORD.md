# RR-SALT round 150

Proved N1 on the corrected one-call observable interface: for one selected coordinate, the seed-averaged queried submass is at most `8*n*Z/(2^256-1) + 2*Z/2^256`, where Z counts adversary continuation reads only. The seed-injectivity indicator and both salt-injectivity indicators remain in that submass. The derivation-input arm is proved after the actual honest reply, rather than borrowed from a pre-call view bound. Both leaf alternatives are counted explicitly. Proved the coordinate-sum multiplier and the requested unit comparisons for these new terms. N2's quantitative good-submass bound remains open; M3 D0, M4 A2/A3, M5 RR_end_R3 and its complete size table, and M6 remain open. Stopped immediately before N2. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's corrected execution transport toward obligations 14 and 13. These are model event/mass theorems, not source-to-model refinement or a composed security theorem.

## Accepted boundary and owner contract

Read RR-SALT-ROUND149-RECORD.md first; no round-150 record existed. Reused round 149 at 9510e296976 unchanged, including its two-world no-read law and both salt-collision indicators. The prescribed RR-SALT reviews, RR-LEAN reviews 152-154 and 159-221, and the named missing-label, window, consumer and salt-inventory interfaces were read. Origin was fetched and merged before compiling; already up to date. Only new round-150 paths are added. No wallet or account key was created, removed or changed.

Owner ruling, 25 November 2026, relayed by the privacy lead:

> an honest spend the attacker observes counts as one unit of attacker work, alongside each submitted proof and each hash query. So this lane's per-honest-call terms are acceptable only if PROVED and at most one unit of 2^-100 per call: state each per-call term's size against that line. It is an accounting rule, not a credit; the target is unchanged.

## N1: experiment, event and charge

`queriedMass` is the mean over all NZ seed vectors, all installed salt vectors and one independent replacement salt, followed by the same lazy observation program and reserved table as round 149. Its score keeps `Function.Injective s`, `saltPairGood v (coordinate m k f i) r`, and `queriedData`. The last is the actually accepted selected attempt's opening exclusion together with a read of the selected derivation input, old leaf input or replacement leaf input. `queried_data_actual` proves its exact identification with `openingSafe AND readsThree` on the actual afterCall view. No normalized conditional law is asserted.

`before_read_eval` executes just the preceding adversary reads and returns the next input before asking it. `observation_before_read` transports that cut to the full observation program, preserving its honest diagnostics. No honest or diagnostic read is included in the cut count.

`masked_old_salt_test` applies round 149's nonnegative-score domination to a suffix test chosen from the actual adversary view. It costs at most `1/2^256`. `masked_two_salt_tests` uses the exact old/replacement law to pay both alternatives, at most `2/2^256`. `leaf_step_bound`, `leaf_slot_bound` and `leaf_before_bound` attach these tests to actual next leaf addresses and sum over Z adversary read slots. Their opening exclusion and all three preceding no-read tests are exactly the existing round-149 mask.

`executed_reply_seed_congr` proves that, for fixed installed salt values and background oracle, every injective seed vector gives the same actual honest reply. It derives this from `global_attempt`, an abstract retry-loop result congruence, and `reply_factorisation`; no view-independence premise is added. Errors, rejections and exhaustion retain their existing behavior.

`first_touch_congr` identifies the first changed-address read in two oracle executions that agree elsewhere. `reference_seed_bound` pays one suffix test per reference read and seed slot. `derivation_read_bound` joins those facts to the actual post-publication reply and the installed-table experiment using `lazyMean_family_bound`. Its mass is at most `8*n*Z/(2^256-1)`. It covers a read of ANY globally installed derivation address. Thus this component has 8n seed slots and no extra family/leaf-position multiplier before a coordinate union. No fixed, publicly hard-coded seed is treated as secret.

`queried_first_split` splits the actual three-input queried event at its first hit, into that derivation arm or the first leaf arm. `salt_guess_mass` integrates the split on the round-149 carrier:

```
queriedMass <= 8*n*Z/(2^256-1) + 2*Z/2^256
```

`coordinate_sum_bound` explicitly sums these one-call submasses over B selected coordinate tuples:

```
sum_j queriedMass(target_j) <= B*Z*(8*n/(2^256-1) + 2/2^256)
```

B can be a smaller eligible/unshown-coordinate census. A conservative full-call census is `24*262144 = 6,291,456`; the full n-call inventory census is `24*n*262144`. Using the latter in this coordinate SUM costs at most

```
(24*n*262144)*Z*(8*n/(2^256-1) + 2/2^256).
```

The factor n already appears inside the seed component because the installed table contains every call's seed slots. The additional n in the full coordinate census is explicit; no linear-in-n campaign improvement is claimed. The coordinate sum is not identified with a mass on one interleaved campaign. That identification belongs to A2/A3 and remains open. An eventual campaign proof may share the globally covered derivation arm once; this round does not subtract that over-count.

## Hypotheses and scope audit

- OrderedData, Private, ShowPlan, the coordinate and post remain arbitrary existing model data. Private inputs are supplied separately from the seed tape by the existing executable interface. No earlier definition or premise is changed.
- `PublishFactors D shown` is the existing structural publication factorisation, unchanged. Its pinned-prover instance remains open. It is used for the old-salt law and for seed-independent actual replies; it is not replaced by a probability or independence assumption.
- The only new final-theorem premise is the resource budget `forall H reply, (eval H (post reply)).1.length <= Z`. It bounds issued adversary reads for every oracle and reply, repeats included. It places no constraint on their addresses, answers, or submitted bytes. It is an issued ask-read budget, not an unproved first-read budget.
- Fixed-seed component lemmas use injectivity solely to look up distinct installed derivation coordinates. The final `salt_guess_mass` quantifies over the whole NZ product and retains injectivity as an event indicator. Seed collision is not silently removed.
- `saltPairGood` keeps old and replacement global salt injectivity. Both indicators remain. Their excluded complements retain the accepted doubled birthday accounting; this round neither re-estimates nor discharges them.
- The opening exclusion applies only if the selected attempt is actually accepted and published. No rejected, terminal, exhausted or unexecuted attempt is forced to satisfy an opening restriction.
- Generic helpers assume only their named list/oracle agreement data. Those agreement facts are discharged at the final use; none is a premise of `salt_guess_mass`.
- `base : Input` is arbitrary proof-only cut-output data. The cut returns the next input in its stored field without issuing that query. Its other fields never enter the charge. The original adversary post is unchanged.

The new quantitative event is a one-call, post-publication queried branch. It includes no earlier adversary history. It is not the terminal missing-label event, the complete good submass of orderedEnd, or the END weakMass.

## N1 size accounting in units of 2^-100

`guess_rate_units` proves the exact per-adversary-read, per-coordinate conversion:

```
2^100*(8*n/(2^256-1) + 2/2^256)
  = (8*n)*2^100/(2^256-1) + 2^-155.
```

The two components are named `seedReadUnits` and `leafReadUnits`. Multiply by B and by Z. At n = 1 the coefficients per read and coordinate are approximately `8.758115e-47` and `2.189529e-47` units; at n = 2^20 they are approximately `9.183550e-41` and `2.189529e-47` units.

The following table conservatively assigns a full call's 6,291,456 coordinates to each query component. Z is the adversary read budget; earlier briefs' Q points are evaluated here at Z = Q. Decimal entries are rounded arithmetic displays of the exact rational definitions. The comparisons with one are compiled as `queried_terms_one` and `queried_terms_million`.

| n | Z | seed query component per call | two-leaf query component per call | each versus one unit |
|---:|---:|---:|---:|---|
| 1 | 1 | 5.510130e-40 | 1.377532e-40 | both < 1, proved |
| 1 | 2^40 | 6.058452e-28 | 1.514613e-28 | both < 1, proved |
| 2^20 | 1 | 5.777790e-34 | 1.377532e-40 | both < 1, proved |
| 2^20 | 2^40 | 6.352747e-22 | 1.514613e-28 | both < 1, proved |

At n = 1000 these same per-call arithmetic expressions are respectively `5.510130e-37, 1.377532e-40` at Z = 1 and `6.058452e-25, 1.514613e-28` at Z = 2^40. No separate new comparison theorem for that intermediate point is claimed. For the full coordinate sum multiply each per-call entry by n; at n = 2^20, Z = 2^40 this gives approximately `6.661338e-16` and `1.588187e-22` units in total.

`no_read_no_query_charge` proves that both query contributions are zero when Z = 0. There is no new free per-honest-call transport charge: exact cuts, laws and event identifications add 0 units, at most the one-unit line. These statements price only N1. The inherited doubled seed birthday, doubled salt birthday and entropy terms remain separately named in round 144/145; their accepted comparisons are reused. No complete END per-call term table or M5 claim is made.

## Exact stopping point

N1 delivered at the one-call masked-submass scope above, including its actual-event identification, seed average, two leaf alternatives, explicit coordinate-sum multiplier and unit comparisons.

N2 is next and is not delivered: combine round 149's fresh-test domination and N1 with the corrected good-submass event and its terminal/stored candidates, keeping every named exclusion term. In particular retain `2*4*n*(8*n-1)/(2^256-1)`, `2*choose(24*n*262144,2)/2^256`, and `8*n*(2/2^256)^16`; do not condition the salt law on their complements. A one-call queried mass is not by itself the quantitative bound on orderedEnd's good submass. Stopped before writing that next theorem.

M3 D0 is not reached. The round-108 joint satisfier remains accepted for its earlier visit-level premise list, and round 146's concrete publication example remains accepted only as a local factor instance. The full current D0 conjunction remains open. Pinned-prover instance obligations still open: private-expander noninterference; actual dependent payload/transcript/scanner/acceptance inputs; publication factorisation; opening paths, positions and wire encoding; every retry/rejection/error/exhaustion branch; seed/salt/entropy draws versus the product carrier; corrected indexed stage/cache/marker/inventory instrumentation and terminal consumer on nodeC. These are instance/refinement obligations, not cryptographic assumptions.

M4 A2 one-call history/law pairing and A3 campaign induction are not reached. M5 RR_end_R3 and its complete size table are not reached. M6 is not reached: no end-theorem cone list or FORMAT CHECK is asserted before RR_end_R3 exists.

Inherited ten-item status is unchanged at the earlier accepted nodeC scope: items 1-3 at visit/stage scope; corrected indexed ordered-campaign construction/replay for items 4-5 open; item 6 partial; item 7 for the earlier premise list only; item 8 quantitative corrected attachment open; items 9-10 open.

## Source evidence reused

No Rust inspection was repeated and no new source finding is made. Reused round 146/147's accepted seed-reader inventory at c88da9f6fbd and its spend chain: crates/aspis-wallet/src/spend.rs:93,107 → crates/aspis-r1-cost-probe/src/publication_binding.rs:12,22 → crates/aspis-r1-cost-probe/src/RealR1_publication.rs:139-145,116-125,104-108,51-61 → crates/aspis-r1-cost-probe/src/prover.rs:916-926,949-966 → prove_masked_attempt_timed_with_digest (:246-258) → prove_masked_with_attempt (:282-334, salt setup :321) → derive_private_salts (:411-422, step :417) → derive_private_salt_step (:1057-1059) → crates/aspis-prover/src/state_only_entropy.rs:791-808, seed in the hash input at :807. The accepted inventory identified no additional spend-path seed reader. This is reused evidence, not whole-program refinement.

## Validation

Fifteen final focused X20 module compiles exit 0. All twenty-two public theorem audits contain only propext, Classical.choice and Quot.sound. Thirty-three attempts, including failed source revisions, are recorded in RR-SALT-ROUND150-RECEIPTS.json. Every final source has one clean exit-0 entry. The path list is RR-SALT-ROUND150-PATH-LIST.json, sha256 27c5bfd2e2ccd1881f87fd478a6c1f839f669fedab419299dfed62d57240d26d. Receipts record source revision/hash, target, attempt, exit, wall time, peak RSS, swap, cgroup cap, axioms output and the ordered relative LEAN_PATH. No unchanged compile or complete regression was repeated.

Observation attempt 1 hit the kernel memory guard while projecting the concrete nested observation. Attempt 2 replaced that reduction shape with an abstract-program observation helper, then specialized it to the actual call; it exits 0 at 4,521,300 KiB. No resource limit was raised. Other failed attempts corrected local elaboration, namespace, quantifier-scope and indicator-decision mismatches. Finite and classical existential decisions are explicitly identified by uniqueness rather than forcing reduction of the concrete observation. Every failed source version remains in git.

All launches checked HOLD and used one capped slot at a time. MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Maximum recorded peak RSS was 7,168,560 KiB on the failed observation attempt; swap was 0 throughout. Existing dependency objects were reused by reference, with the lane overlay before the read-only main RR overlay and X20 roots. All started jobs completed. Mac free space was checked before every commit and the merge operation.

landing check exits 0.

## Exact public statements

All statements are in AspisRR.RoundSalt150, with the namespace opens in their source files. Full definitions and proof bodies are in the new sources. No additional probability or view-independence proposition is hidden in the helper definitions.

`AspisRRSalt150Actual.lean:15`

```lean
theorem queried_data_actual {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (post : Reply → Program Bytes State Input) :
    queriedData D shown s v m k f i r
      (eval (RoundSalt147.installed D s v H) (observationProgram D s m k post)).2 ↔
      openingSafe D shown s v m k f i H ∧
        readsThree D s v m k f i r H (afterCall D s v m H post)
```

`AspisRRSalt150Census.lean:19`

```lean
theorem coordinate_sum_bound {Private : Type} {n B : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown) (targets : Fin B → Target n)
    (post : Reply → Program Bytes State Input) (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    (∑ j : Fin B, queriedMass D shown (targets j).1 (targets j).2.1
      (targets j).2.2.1 (targets j).2.2.2 post) ≤ (B:ℚ) * Z * guessRate n
```

`AspisRRSalt150Cut.lean:20`

```lean
theorem before_read_eval (base : Input) (H : Bytes → State) :
    ∀ q (p : Program Bytes State Input),
    eval H (beforeRead base q p) =
      ((eval H p).1.take q,
        {base with stored := ((eval H p).1[q]?).map Prod.fst |>.getD []})
```

`AspisRRSalt150Derivation.lean:21`

```lean
theorem derivation_suffix {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (j : RoundSalt147.Coord n) :
    ∃ h : Fin (8*n), Round123.seedSuffix (derivAddress (inventoryData D) s j) = bytes (s h).1
```

`AspisRRSalt150Derivation.lean:41`

```lean
theorem derivation_read_bound {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown) (v : Values n)
    (m : Fin n) (k : Fin 8) (post : Reply → Program Bytes State Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    derivationMass D v m k post ≤ (8*n:Nat) * (Z:ℚ) / ((2:ℚ)^256-1)
```

`AspisRRSalt150First.lean:22`

```lean
theorem first_three (d a b : Bytes) (log : List (Bytes × State))
    (hit : hasThree d a b log) :
    (∃ q, q < log.length ∧ ¬ hasThree d a b (log.take q) ∧
      ((log[q]?).map Prod.fst |>.getD []) = d) ∨
    (∃ q, q < log.length ∧ ¬ hasThree d a b (log.take q) ∧
      (((log[q]?).map Prod.fst |>.getD []) = a ∨
       ((log[q]?).map Prod.fst |>.getD []) = b))
```

`AspisRRSalt150First.lean:66`

```lean
theorem queried_first_split {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (v : Values n) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (r : State) (base : Input) (Z : Nat)
    (d : Observation) (budget : d.2.2.1.length ≤ Z)
    (hit : queriedData D shown s v m k f i r d) :
    touches (derivDanger D s) d.2.2.1 ∨ leafBefore D shown s v m k f i r base Z d
```

`AspisRRSalt150LeafOld.lean:24`

```lean
theorem masked_old_salt_test {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) :
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        observationMass D shown s v m k f i r (v (coordinate m k f i)) post saltTest
      else 0)) ≤ 1/(2:ℚ)^256
```

`AspisRRSalt150Leaves.lean:20`

```lean
theorem masked_two_salt_tests {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) :
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        observationMass D shown s v m k f i r (v (coordinate m k f i)) post saltTest
      else 0)) +
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        observationMass D shown s v m k f i r r post saltTest
      else 0)) ≤ 2/(2:ℚ)^256
```

`AspisRRSalt150Observation.lean:41`

```lean
theorem observation_before_read {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (base : Input) (q : Nat) :
    (eval H (observationProgram D s m k
      (fun reply => beforeRead base q (post reply)))).2 =
      cutObservation base q (eval H (observationProgram D s m k post)).2
```

`AspisRRSalt150Queried.lean:42`

```lean
theorem salt_guess_mass {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    queriedMass D shown m k f i post ≤
      (8*n:Nat) * (Z:ℚ) / ((2:ℚ)^256-1) + 2 * Z / (2:ℚ)^256
```

`AspisRRSalt150SeedKernel.lean:19`

```lean
theorem first_touch_congr {O : Type} (S : Bytes → Prop) (H K : Bytes → State)
    (agree : ∀ a, ¬ S a → H a = K a) (p : Program Bytes State O) :
    touches S (eval H p).1 ↔ touches S (eval K p).1
```

`AspisRRSalt150SeedKernel.lean:33`

```lean
theorem reference_seed_bound (N : Nat) (qs : List Bytes) :
    mean (fun s : Fin N → NZ =>
      if ∃ j q, q ∈ qs ∧ bytes (s j).1 = Round123.seedSuffix q then (1:ℚ) else 0) ≤
      (N:ℚ) * qs.length / ((2:ℚ)^256-1)
```

`AspisRRSalt150SeedReply.lean:34`

```lean
theorem executed_reply_seed_congr {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s t : Fin (8*n) → NZ) (hs : Function.Injective s) (ht : Function.Injective t)
    (v : Values n) (m : Fin n) (H : Bytes → State) :
    executedReply D s v m H = executedReply D t v m H
```

`AspisRRSalt150Sizes.lean:11`

```lean
theorem guess_rate_units (n : Nat) :
    guessRate n * (2:ℚ)^100 = seedReadUnits n + leafReadUnits
```

`AspisRRSalt150Sizes.lean:21`

```lean
theorem queried_terms_one :
    seedCallUnits 1 1 < 1 ∧ leafCallUnits 1 < 1 ∧
    seedCallUnits 1 (2^40) < 1 ∧ leafCallUnits (2^40) < 1
```

`AspisRRSalt150Sizes.lean:26`

```lean
theorem queried_terms_million :
    seedCallUnits (2^20) 1 < 1 ∧ leafCallUnits 1 < 1 ∧
    seedCallUnits (2^20) (2^40) < 1 ∧ leafCallUnits (2^40) < 1
```

`AspisRRSalt150Sizes.lean:31`

```lean
theorem no_read_no_query_charge (n : Nat) :
    seedCallUnits n 0 = 0 ∧ leafCallUnits 0 = 0
```

`AspisRRSalt150Slot.lean:26`

```lean
theorem leaf_slot_bound {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) (base : Input) (q : Nat) :
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        slotMass D shown s v m k f i r post base q else 0)) ≤ 2/(2:ℚ)^256
```

`AspisRRSalt150Step.lean:46`

```lean
theorem leaf_step_bound {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) :
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        leafStepMass D shown s v m k f i r post else 0)) ≤ 2/(2:ℚ)^256
```

`AspisRRSalt150Union.lean:18`

```lean
theorem lazy_finite_union {O J : Type} [Fintype J]
    (p : Program Bytes State O) (t : Table Bytes State) (E : J → View Bytes State O → Prop) :
    lazyMean p t (fun z => if ∃ j, E j z then (1:ℚ) else 0) ≤
      ∑ j, lazyMean p t (fun z => if E j z then (1:ℚ) else 0)
```

`AspisRRSalt150Union.lean:54`

```lean
theorem leaf_before_bound {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) (base : Input) (Z : Nat) :
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        leafBeforeMass D shown s v m k f i r post base Z else 0)) ≤
      2 * Z / (2:ℚ)^256
```

Status: target not yet established.
