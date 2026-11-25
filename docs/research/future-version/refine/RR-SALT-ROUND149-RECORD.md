# RR-SALT round 149

Proved M2''(i): round 148's actual adaptive-payload two-world law is joined to round 147's actual no-read observable-view event and M1'. The resulting exact, unnormalised law replaces the selected old salt by an independent uniform cell in every observable-view score, retaining both salt-injectivity indicators, the accepted-only opening exclusion, and all three adversary no-read tests. The seed-averaged form retains seed injectivity as an event indicator. A nonnegative-score corollary dominates this no-read submass by the fresh uniform salt test of the actual view. M2''(ii), the queried-branch ask-read mass bound, remains open; consequently M2''(iii)'s quantitative good-submass bound, M3 D0, M4 A2/A3, M5 RR_end_R3 and its size table, and M6 remain open. Stopped immediately before M2''(ii). Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's corrected execution transport toward obligations 14 and 13. This is a model law and event/score transport, not source-to-model refinement or a composed security theorem.

## Accepted boundary and contract

Read RR-SALT-ROUND148-RECORD.md first; no round-149 record existed. Round 148 at 50fe7293410 is reused unchanged, including both salt-collision indicators and the actual adaptive prefix. The prescribed RR-SALT and RR-LEAN reviews and the missing-label, window, consumer and inventory interfaces were read. Origin was fetched and merged before compiling; already up to date. Only new round-149 paths are added. No wallet or account key was created, removed or changed.

Owner ruling, 25 November 2026, relayed by the privacy lead:

> an honest spend the attacker observes counts as one unit of attacker work, alongside each submitted proof and each hash query. So this lane's per-honest-call terms are acceptable only if PROVED and at most one unit of 2^-100 per call: state each per-call term's size against that line. It is an accounting rule, not a credit; the target is unchanged.

## M2''(i): what the law establishes

AspisRRSalt149Guards.lean proves that the selected adaptive payload, all roots and received squeezes selecting openings, and the exact accepted-only opening exclusion survive the coupled salt/leaf-address swap. The root proof is factored through abstract family traces, without normalising a height-18 tree.

AspisRRSalt149Exchange.lean proves that the old and replacement leaf addresses exchange roles, that reversing the salt exchange uses the same key involution, and that readsThree is symmetric on a fixed adversary log. The derivation input remains explicitly present.

AspisRRSalt149NoRead.lean defines observableGood as openingSafe AND the absence of all three inputs from the actual afterCall adversary log. observable_good_swap proves preservation of this event in both directions, using the reverse coupling when necessary. observable_score_swap then transports an arbitrary rational score of the actual observable view with this whole event retained. No restriction on submitted bytes or queried addresses is imposed.

AspisRRSalt149Observation.lean represents these exact diagnostics and the actual adversary view by observationProgram. Its diagnostic forcedBuild covers an unexecuted selected attempt as well; it is proof-only data for the event, not a claim that this attempt executed. observation_at identifies the output with builtAt, the actual corrected call exit and afterCall. data_score_actual identifies the dataGood/dataScore test with observableGood and its actual-view score on every complete oracle. Honest and diagnostic read logs are never arguments of the user-supplied observable score. This does not claim equality of the diagnostic program's full read log with the actual call's read log.

AspisRRSalt149Tables.lean proves that syntactically resolving the reserved derivation reads leaves every remaining adaptive query on the same lazy oracle. resolved_law permits an arbitrary external reserved value vector: the internally resolved values are the ones used. This discharges the installed-table mismatch in the event join. rekey_output preserves nested output data while renaming physical outer reads. installed_leaf_swap records the disjointness of leaf and derivation inputs.

AspisRRSalt149Cut.lean proves observable_cut_join: the actual adaptive prefix followed by the rekeyed resolved observation has exactly the old world's masked observable score. The proof uses cached_eval_transport, the prefix's actual-selector equation, the observation characteristic equation, and observable_score_swap. No premise asserting view independence or the desired probability bound is introduced.

AspisRRSalt149Law.lean proves no_read_observable_law by composing that join with round 148's actual_payload_two_world_law and the reserved-read law. On the same product/lazy-oracle carrier, the selected old salt in any score can be exchanged for the independent replacement. Both salt-collision indicators stay inside the mean. The opening/no-read mask stays inside observationMass.

AspisRRSalt149Average.lean proves seed_averaged_no_read_law on the full NZ seed product, with non-injectivity excluded by an indicator rather than a premise on every draw. no_read_observable_domination drops the masks only for nonnegative scores and moves the independent salt mean inside the actual-view score. This is unnormalised domination. No uniformity conditioned on a collision-free or no-read branch is asserted.

## Hypotheses and scope

- OrderedData, ShowPlan, the chosen coordinate, and post remain the existing arbitrary model parameters. PublishFactors D shown is the existing structural publication factorisation, unchanged; its pinned-prover instance remains open.
- Deterministic swap lemmas use old/new global salt injectivity. The final law retains these as saltPairGood event indicators; their complements keep the accepted doubled salt-birthday accounting. No new salt-distinctness assumption is added to the averaged event.
- Fixed-seed lemmas use Function.Injective s so global derivation addresses are distinct. The generic installed-table helpers use injectivity of their address map; resolved_mass discharges this from the existing derivation_inputs_distinct theorem. seed_averaged_no_read_law retains the seed condition as an indicator on the NZ product. The accepted seed-birthday charge is not removed or re-estimated here.
- openingSafe is exactly the actually accepted attempt's exclusion. Rejected, terminal, exhausted and unexecuted attempts carry no additional opening restriction.
- Nonnegativity is the only extra condition on the arbitrary score in no_read_observable_domination. It justifies dropping indicators; the exact law itself allows every rational score. No bound on a missing-label event, seed-guess event or salt-guess event is assumed.
- No new theorem restricts what the adversary submits or queries. These results concern the corrected one-call observable interface, not the campaign-history pairing or the pinned prover.

The new transport laws add charge 0. Their per-honest-call charge is therefore exactly 0 units of 2^-100, against the one-unit line, at n = 1 and n = 2^20 (also n = 1000), for Q = 1 and Q = 2^40. This comparison applies only to these new exact transport components. It does not price the open queried branch, the open good-submass event, or the complete END bound. No M5 size table is claimed.

## Exact stopping point and remaining ordered work

M2''(i) delivered as the exact masked law above. M2''(ii) is next: stop the actual adversary continuation before its first read of the derivation input or either salted leaf input, attach that first-hit event to the new observable law, and prove its ask-read-only bound after averaging the private seed carrier. The derivation-input arm must be paid as a seed guess; the two leaf alternatives must be explicitly counted or proved to share one coefficient. A result for fixed, publicly hard-coded seeds cannot supply that averaged seed-guess arm. No coefficient in units of 2^-100, nor a coefficient multiplied by Z or by the coordinate census, is claimed before this argument exists. The unchanged census is 24*n*262144; the seed carrier is NZ.

M2''(iii) not delivered: the fresh-test domination proved here is an ingredient, not the requested quantitative good-submass estimate with all collision/entropy/queried terms composed.

M3 D0 not reached: the joint satisfier of every current premise remains open. The round-108 visit-level satisfier and round-146 local publication example are reused only at their accepted scope. Pinned-prover instance obligations still open: private-expander noninterference; actual dependent payload/transcript/scanner/acceptance inputs; publication factorisation; opening paths, positions and wire encoding; every retry, rejection, terminal-error and exhaustion branch; source seed/salt/entropy sampling versus the product carrier; corrected stage/cache/marker/inventory instrumentation and terminal consumer on nodeC. These are instance/refinement obligations, not new cryptographic assumptions.

M4 A2 one-call history/law pairing and A3 induction over calls not reached. M5 RR_end_R3 and its complete term/size accounting not reached. M6 not reached: no cone list or FORMAT CHECK is asserted before RR_end_R3 exists.

The inherited ten-item list is unchanged at its accepted earlier nodeC scope: items 1-3 at visit/stage scope; corrected indexed ordered-campaign construction/replay for items 4-5 open; item 6 partial; item 7 for the earlier premise list only; item 8 quantitative corrected attachment open; items 9-10 open.

## Source evidence reused

No Rust inspection was repeated and no new source finding is made. Reused round 146/147's seed-reader inventory at c88da9f6fbd and its spend chain: crates/aspis-wallet/src/spend.rs:93,107 → crates/aspis-r1-cost-probe/src/publication_binding.rs:12,22 → crates/aspis-r1-cost-probe/src/RealR1_publication.rs:139-145,116-125,104-108,51-61 → crates/aspis-r1-cost-probe/src/prover.rs:916-926,949-966 → prove_masked_attempt_timed_with_digest (:246-258) → prove_masked_with_attempt (:282-334, salt setup :321) → derive_private_salts (:411-422, step :417) → derive_private_salt_step (:1057-1059) → crates/aspis-prover/src/state_only_entropy.rs:791-808, seed in the hash input at :807. The accepted inventory identified no additional spend-path seed reader. This is reused evidence, not a whole-program refinement.

## Validation

Eight final focused X20 module compiles exit 0; all nineteen public theorem audits contain only propext, Classical.choice and Quot.sound. Fifteen attempts, including failed source revisions, are recorded in RR-SALT-ROUND149-RECEIPTS.json. Every current Lean source hash has a clean exit-0 entry. The path list is RR-SALT-ROUND149-PATH-LIST.json, sha256 27c5bfd2e2ccd1881f87fd478a6c1f839f669fedab419299dfed62d57240d26d. Receipts retain its hash, ordered relative LEAN_PATH, source revision/hash, attempt, exit, wall time, peak RSS, swap, cgroup cap and axioms output.

Guards attempts 1-2 exposed a namespace ambiguity, finite-family simplification errors and excessive kernel memory in the concrete root projection. Attempt 3 factored root replacement but the concrete replay projection still exceeded the kernel memory budget. Attempt 4 replaced that projection with an abstract FamilyTrace replay-root helper; it exits 0 at 4,521,748 KiB. This is the replacement for the failed reduction shape. Tables attempts 1-2 corrected a reserved binder, the definitional swap inverse and a pointwise table equality. Law attempt 1 hit the default elaboration recursion guard while inferring the cached-program interface and failed to infer the captured-cut score; attempt 2 supplies those named interfaces explicitly. Average attempt 1 corrected the explicit lazy-score monotonicity application. Every failed source version is retained in git. No resource limit was raised and no unchanged compile or full regression was repeated.

All launches checked HOLD and used one capped slot at a time. MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Maximum peak RSS was 7,168,680 KiB on a failed guards attempt; swap 0 throughout. Existing dependency objects were reused by reference; the lane overlay preceded the read-only main RR overlay and the X20 roots. All started jobs completed. Mac free space was checked before every commit and the merge operation.

landing check exits 0.

## Exact public statements

All statements are in AspisRR.RoundSalt149 with the namespace opens in their source files. Their definitions and full proof bodies are in the new sources. Values, coordinate, afterCall, readsThree and PublishFactors are unchanged earlier-round definitions.

`AspisRRSalt149Guards.lean:31`

```lean
theorem selected_payload_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    selectedPayload D (Function.update v (coordinate m k f i) r) m k f
      (H ∘ leafSwap D v m k f i r H) = selectedPayload D v m k f H
```

`AspisRRSalt149Guards.lean:77`

```lean
theorem roots_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    rootsOf (builtAt D (Function.update v (coordinate m k f i) r) m k
      (H ∘ leafSwap D v m k f i r H)) = rootsOf (builtAt D v m k H)
```

`AspisRRSalt149Guards.lean:94`

```lean
theorem opening_safe_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    openingSafe D shown s (Function.update v (coordinate m k f i) r) m k f i
      (H ∘ leafSwap D v m k f i r H) ↔ openingSafe D shown s v m k f i H
```

`AspisRRSalt149Exchange.lean:17`

```lean
theorem update_back {I A : Type} [DecidableEq I] (v : I → A) (j : I) (r : A) :
    Function.update (Function.update v j r) j (v j) = v
```

`AspisRRSalt149Exchange.lean:25`

```lean
theorem selected_leaves_exchange {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    selectedOldLeaf D (Function.update v (coordinate m k f i) r) m k f i
        (H ∘ leafSwap D v m k f i r H) = selectedNewLeaf D v m k f i r H ∧
    selectedNewLeaf D (Function.update v (coordinate m k f i) r) m k f i
        (v (coordinate m k f i)) (H ∘ leafSwap D v m k f i r H) =
      selectedOldLeaf D v m k f i H
```

`AspisRRSalt149Exchange.lean:42`

```lean
theorem leaf_swap_reverse {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    leafSwap D (Function.update v (coordinate m k f i) r) m k f i
      (v (coordinate m k f i)) (H ∘ leafSwap D v m k f i r H) =
      leafSwap D v m k f i r H
```

`AspisRRSalt149Exchange.lean:57`

```lean
theorem reads_three_exchange {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3)
    (i : Fin 262144) (r : State) (H : Bytes → State) (z : View Bytes State Input)
    (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    readsThree D s (Function.update v (coordinate m k f i) r) m k f i
      (v (coordinate m k f i)) (H ∘ leafSwap D v m k f i r H) z ↔
      readsThree D s v m k f i r H z
```

`AspisRRSalt149NoRead.lean:31`

```lean
theorem observable_good_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (post : Reply → Program Bytes State Input)
    (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    observableGood D shown s (Function.update v (coordinate m k f i) r) m k f i
      (v (coordinate m k f i)) (H ∘ leafSwap D v m k f i r H) post ↔
      observableGood D shown s v m k f i r H post
```

`AspisRRSalt149NoRead.lean:70`

```lean
theorem observable_score_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (post : Reply → Program Bytes State Input)
    (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (score : State → View Bytes State Input → ℚ) :
    (if observableGood D shown s (Function.update v (coordinate m k f i) r) m k f i
        (v (coordinate m k f i)) (H ∘ leafSwap D v m k f i r H) post then
      score r (afterCall D s (Function.update v (coordinate m k f i) r) m
        (H ∘ leafSwap D v m k f i r H) post) else 0) =
    (if observableGood D shown s v m k f i r H post then
      score r (afterCall D s v m H post) else 0)
```

`AspisRRSalt149Observation.lean:50`

```lean
theorem observation_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s) (v : Values n)
    (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) :
    (eval (RoundSalt147.installed D s v H) (observationProgram D s m k post)).2 =
      (builtAt D v m k H,
        (eval (RoundSalt147.installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2.exit,
        afterCall D s v m H post)
```

`AspisRRSalt149Observation.lean:80`

```lean
theorem data_score_actual {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r a : State) (H : Bytes → State) (post : Reply → Program Bytes State Input)
    (score : State → View Bytes State Input → ℚ) :
    dataScore D shown s v m k f i r a score
      (eval (RoundSalt147.installed D s v H) (observationProgram D s m k post)).2 =
      if observableGood D shown s v m k f i r H post then
        score a (afterCall D s v m H post) else 0
```

`AspisRRSalt149Tables.lean:20`

```lean
theorem install_none_transfer {N : Nat} (derive : Fin N → Bytes)
    (distinct : Function.Injective derive) (v w : Fin N → State) (x : Bytes)
    (absent : Round102.install derive v emptyTable x = none) :
    Round102.install derive w emptyTable x = none
```

`AspisRRSalt149Tables.lean:32`

```lean
theorem resolved_law {O : Type} {N : Nat} (derive : Fin N → Bytes)
    (distinct : Function.Injective derive) (v w : Fin N → State)
    (p : Program Bytes State O) (score : View Bytes State O → ℚ) :
    lazyMean (Round179.cachedProgram (Round102.install derive v emptyTable) p)
      (Round102.install derive w emptyTable) (fun z => score z.2) =
    lazyMean p (Round102.install derive v emptyTable) score
```

`AspisRRSalt149Tables.lean:46`

```lean
theorem rekey_output {O : Type} (e : Bytes ≃ Bytes) (p : Program Bytes State O)
    (H : Bytes → State) :
    (eval H (rekey e p)).2 = (eval (H ∘ e) p).2
```

`AspisRRSalt149Tables.lean:54`

```lean
theorem installed_leaf_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v w : Values n) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (r : State) (H : Bytes → State)
    (pay : Nat → Bytes) :
    RoundSalt147.installed D s w (H ∘ payloadSwap v m k f i r pay) =
      (RoundSalt147.installed D s w H) ∘ payloadSwap v m k f i r pay
```

`AspisRRSalt149Cut.lean:38`

```lean
theorem observable_cut_join {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (post : Reply → Program Bytes State Input)
    (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (score : State → View Bytes State Input → ℚ) :
    lazyMean (exchangedObservation D s v m k f i r post)
      (reserved D s (Function.update v (coordinate m k f i) r)) (fun z =>
        dataScore D shown s (Function.update v (coordinate m k f i) r) m k f i
          (v (coordinate m k f i)) r score z.2.2) =
    lazyMean (resolvedObservation D s v m k post)
      (reserved D s (Function.update v (coordinate m k f i) r)) (fun z =>
        dataScore D shown s v m k f i r r score z.2.2)
```

`AspisRRSalt149Law.lean:74`

```lean
theorem no_read_observable_law {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input)
    (score : State → View Bytes State Input → ℚ) :
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        observationMass D shown s v m k f i r (v (coordinate m k f i)) post score
      else 0)) =
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        observationMass D shown s v m k f i r r post score
      else 0))
```

`AspisRRSalt149Average.lean:23`

```lean
theorem seed_averaged_no_read_law {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input)
    (score : State → View Bytes State Input → ℚ) :
    mean (fun s : Fin (8*n) → NZ => if Function.Injective s then
      mean (fun v : Values n => mean (fun r : State =>
        if saltPairGood v (coordinate m k f i) r then
          observationMass D shown s v m k f i r (v (coordinate m k f i)) post score
        else 0)) else 0) =
    mean (fun s : Fin (8*n) → NZ => if Function.Injective s then
      mean (fun v : Values n => mean (fun r : State =>
        if saltPairGood v (coordinate m k f i) r then
          observationMass D shown s v m k f i r r post score
        else 0)) else 0)
```

`AspisRRSalt149Average.lean:47`

```lean
theorem no_read_observable_domination {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input)
    (score : State → View Bytes State Input → ℚ) (nonneg : ∀ a z, 0 ≤ score a z) :
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        observationMass D shown s v m k f i r (v (coordinate m k f i)) post score
      else 0)) ≤
    mean (fun v : Values n => lazyMean (observationProgram D s m k post) (reserved D s v)
      (fun z => mean (fun a : State => score a z.2.2.2)))
```

Status: target not yet established.
