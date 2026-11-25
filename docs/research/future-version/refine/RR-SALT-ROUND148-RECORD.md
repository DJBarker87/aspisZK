# RR-SALT round 148

Proved an exact two-world law with the actual adaptive payload-selection prefix and with both salt-collision complements retained in the unnormalised submass. The selected address is no longer treated as a fixed oracle-independent selector: the prefix that computes it is named, identified with round 147's actual `selectedPayload`, proved to avoid both swapped leaf inputs, and integrated against the lazy oracle. This is a model transport component of M2'. M2' is NOT finished: the actual no-read submission-view event has not yet been joined to this law and M1', the queried branch has no ask-read mass bound, and the resulting good-submass bound is open. M3 D0, M4 A2/A3, M5 `RR_end_R3` and its size table, and M6 remain open. Stopped inside M2' at that event/score join. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's corrected execution transport toward obligations 14 and 13. No source-to-model refinement, terminal mass bound, or composed security result is established.

## Accepted boundary and contract

Read `RR-SALT-ROUND147-RECORD.md` first; no round-148 record existed. Round 147 at `4420c50cfea` is reused unchanged: M1' for the actual corrected call through dependent builds and retries, published-opening exclusion only, and the deterministic three-input queried/invariant split. The specified RR-SALT reviews, RR-LEAN reviews 152-154 and 159-221, missing-label targets and both arms, window and stopped kernels, consumer transports, and salt-inventory law were read. Origin was fetched and merged before compiling; already up to date. Only new round-148 paths are added. No wallet or account key was created, removed or changed.

Owner ruling, 25 November 2026, relayed by the privacy lead:

> an honest spend the attacker observes counts as one unit of attacker work, alongside each submitted proof and each hash query. So this lane's per-honest-call terms are acceptable only if PROVED and at most one unit of 2^-100 per call: state each per-call term's size against that line. It is an accounting rule, not a credit; the target is unchanged.

## M2': adaptive selector law, precise scope

`AspisRRSalt148Stopped.lean` defines `fixesCache e t` as `t ∘ e.symm = t`. `cache_writes_fixed` derives it after actual finite writes from initial-table invariance and fixed write keys. `stopped_rekey_law` permits the permutation to depend on the complete stopped prefix. Its cache-fixing guard is an event indicator on both sides; no branch mass is divided out. Every adaptive suffix and complete suffix score is allowed. `stopped_leaf_swap_law` specialises this to two leaf addresses chosen from that prefix. These are generic model lemmas; the prefix cache conditions are discharged below.

`AspisRRSalt148Prefix.lean` names `payloadPrefix`. For family 0 it makes no reads. For family 1 it evaluates family 0. For family 2 it evaluates family 0, family 1 with the received first root, and the adaptive received-transcript program with both received roots. It stops before the selected family. `payload_prefix_actual` identifies its result with round 147's `selectedPayload` for every background oracle. It is the prefix of the selected attempt's ordered materialisation. If that attempt is unexecuted or exits early, this is a proof-only prefix, not a claim that its reads occurred in the actual call.

`AspisRRSalt148Avoid.lean` proves `other_family_prefix_avoids` from global salt injectivity in both worlds. A leaf in another family has a different product salt coordinate regardless of its payload, and every nodeC input is disjoint from a leaf input. Adaptive squeeze inputs are disjoint by length. `payload_prefix_avoids` combines those facts for all three selected families. It works for every `targetPay`, so the target payload may be chosen after evaluating the prefix. `payloadPlan` and its generic sequencing lemma keep concrete height-18 terms opaque in this proof.

`AspisRRSalt148CutLaw.lean` names `payloadSwap`. `payload_prefix_cache_fixed` proves that this swap, chosen from the actual evaluated prefix's result, fixes the whole stopped cache. Every installed derivation address is disjoint from either leaf address, and the preceding theorem fixes every actual prefix write key. The initial installed vector `w` is arbitrary; seed injectivity is unnecessary for this cache invariance. `payload_prefix_rekey_law` therefore removes the generic cache guard, for arbitrary suffixes and complete-view scores.

`AspisRRSalt148Adaptive.lean` proves `invisible_prefix_law`: an oracle prefix whose result and reads are not passed to a fixed suffix changes only the retained cache, not the suffix's complete-view law. It preserves all memoised hits and adaptive branches. `actual_payload_adaptive_law` combines this with the actual prefix law; the selected swap may depend on the real oracle-dependent prefix. Its two hypotheses are old/new product salt injectivity, not a probability or independence premise.

`AspisRRSalt148Worlds.lean` defines `saltPairGood` as those two injectivity events. `salt_pair_good_exchange` proves that their conjunction is preserved when the selected coordinate is exchanged with its independent replacement. `actual_payload_two_world_law` then composes the adaptive law with round 144's `exchange_law`. The theorem is an equality of the complete product/lazy-oracle submasses, for an arbitrary indexed suffix program `q` and every complete suffix score. Both salt-collision complements remain as indicators. There are no probability, view-independence or event-mass hypotheses. Extra indicators can be retained inside the arbitrary score; the seed-collision and entropy indicators have not been composed into an END theorem here.

This closes the fixed-selector limitation of round 144's two-world law at the actual selected payload cut. It does NOT yet identify the transformed suffix score with round 147's actual `afterCall` score on the no-read branch. The complete rekeyed suffix log still includes honest internal reads; M1' preserves the published reply and no-read adversary view, not that complete log. The next proof must select precisely that observable projection, retain the actual accepted-only opening exclusion and the three-input no-read indicator, and prove their score transport through the new two-world law. It must then derive the asked-for invariant-branch submass domination without normalizing the good branch.

The queried branch must still charge an adversary read of the derivation input or either salted leaf input. There is no proved per-read coefficient in this round, including no claim that the two leaf alternatives have coefficient one rather than two. A numerical expression multiplied by the ask-read count Z and the honest-coordinate census would be unsupported until that event is attached and bounded. The census remains `24*n*262144`; the derivation seed carrier remains NZ. Neither a salt-guess probability nor a good-submass bound is added as a premise. No adversary's submissions or query choices are constrained.

## Hypotheses and accounting

- `cache_writes_fixed` is a generic cache lemma: `base` and `keys` describe the permutation's structural action on the initial table and honest prefix writes. Both are discharged in `payload_prefix_cache_fixed`.
- `stopped_rekey_law` and `stopped_leaf_swap_law` have no cache premise: the cache condition is retained as an event on both sides. Their suffix and score are arbitrary.
- `payload_prefix_actual`, `invisible_prefix_law`, `salt_pair_good_exchange` and `actual_payload_two_world_law` have no Prop-valued hypotheses. Parameters such as `q` and `score` are arbitrary programs and observations, not certificates carrying a desired conclusion.
- `other_family_prefix_avoids` and `payload_prefix_avoids` use old/new salt-vector injectivity. The different-family premise `g ≠ f` selects an earlier honest family. `payload_prefix_cache_fixed`, `payload_prefix_rekey_law` and `actual_payload_adaptive_law` retain only that same old/new injectivity pair. In `actual_payload_two_world_law` both conditions are event indicators rather than hypotheses; their complements have the already accepted round-144/145 doubled salt-birthday charge. No new uncharged collision assumption is introduced.
- The prefix proof itself neither needs nor asserts `PublishFactors`. That existing structural publication obligation is still required to use M1' for the observable view. Its pinned-prover instance is open.

All new mass statements are exact equalities. Their additional charged term is 0, hence 0 units per honest call against the one-unit line at n = 1, n = 1000 and n = 2^20, for both Q = 1 and Q = 2^40. This statement concerns the new transport equalities only. It is not a size bound for the still-unbounded good submass or queried branch. The accepted seed/salt/entropy charge formulas and their proved per-call comparisons from rounds 144-147 are reused unchanged; they are not a complete END size table. No M5 table is claimed.

## Remaining ordered work

M2' next: the observable no-read event/score join described above, its invariant-branch submass bound, the ask-read-only queried-branch estimate with every multiplier, and their good-submass composition.

M3 not reached: one concrete D0 satisfying EVERY current premise jointly remains open. The earlier local public-factor example and round-108 visit-level satisfier are not promoted to that result. Inherited pinned-prover obligations: private-expander noninterference; the actual payload, transcript, scanner and acceptance inputs; publication factorisation; opening path/slot correctness and wire encoding; all retry/rejection/terminal/exhaustion branches; source seed/salt/entropy sampling versus the product carrier; corrected campaign stage/cache/marker/inventory instrumentation and the nodeC terminal consumer. They are source/model obligations, not cryptographic assumptions.

M4 A2 one-call history/law pairing and A3 campaign induction remain open. M5 `RR_end_R3` and its full term/size accounting remain open. M6 is not reached: no cone list or FORMAT CHECK is asserted before `RR_end_R3` exists.

The inherited ten-item list is unchanged at its accepted earlier nodeC scope: items 1-3 at the earlier visit/stage scope; corrected indexed ordered-campaign construction/replay for items 4-5 open; item 6 partial; item 7 for the earlier premise list only; item 8 quantitative corrected attachment open; items 9-10 open.

## Source evidence reused

No Rust inspection was repeated and no new Rust source finding is made. Reused round 146/147's seed-reader inventory at `c88da9f6fbd` and its spend chain: `crates/aspis-wallet/src/spend.rs:93,107` → `crates/aspis-r1-cost-probe/src/publication_binding.rs:12,22` → `crates/aspis-r1-cost-probe/src/RealR1_publication.rs:139-145,116-125,104-108,51-61` → `crates/aspis-r1-cost-probe/src/prover.rs:916-926,949-966` → `prove_masked_attempt_timed_with_digest` (`:246-258`) → `prove_masked_with_attempt` (`:282-334`, salt setup `:321`) → `derive_private_salts` (`:411-422`, step `:417`) → `derive_private_salt_step` (`:1057-1059`) → `crates/aspis-prover/src/state_only_entropy.rs:791-808`, seed in the hash input at `:807`. The accepted inventory identified no additional spend-path seed reader. This is reused evidence, not a whole-program refinement.

## Validation

Six final focused X20 module compiles exit 0. All twelve public theorems have printed axioms contained in `propext`, `Classical.choice`, `Quot.sound`. Fourteen attempts, including failed earlier source versions, have short receipts in `RR-SALT-ROUND148-RECEIPTS.json`. Every current source hash has a clean exit-0 entry. The committed `RR-SALT-ROUND148-PATH-LIST.json` hashes to `27c5bfd2e2ccd1881f87fd478a6c1f839f669fedab419299dfed62d57240d26d`; each receipt includes its hash and ordered relative LEAN_PATH. The lane overlay precedes the main RR overlay, which is reused read only, followed by the X20 roots. Existing dependency objects are reused by reference.

Stopped attempts 1-3 corrected a reserved binder and the leaf namespace. Prefix attempts 1-2 corrected the explicit family tests and finite coercions. Avoid attempt 1 had an empty-branch goal and hit the kernel recursion guard while checking the concrete prefix proof, peak RSS 5,393,028 KiB. It was replaced by `payloadPlan` and an abstract sequencing proof; no resource limit was raised. Avoid attempt 2 needed the empty transcript implication closed. Worlds attempt 1 corrected namespace resolution. All failed source versions remain in git. The replacement avoid attempt 3 exits 0 at 4,537,304 KiB. No unchanged compile or complete regression was repeated.

All launches checked HOLD and used one capped slot. Maximum peak RSS across all attempts is 5,393,028 KiB; swap 0. Caps: MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. The lane footprint is 52 MiB. Every started job completed; no task background job remains. Mac free space was checked before each commit and merge operation.

landing check exits 0.

## Exact public statements

All statements are in `AspisRR.RoundSalt148`, with the namespace opens in their source files. `Values n` and `Coord n` are round 147's product vector and finite coordinate carrier; `coordinate m k f i` is unchanged. Definitions and every public theorem statement follow; proof bodies are in the committed sources.

`AspisRRSalt148Stopped.lean:14`

```lean
def fixesCache (e : Bytes ≃ Bytes) (t : Table Bytes State) : Prop :=
  t ∘ e.symm = t
```

`AspisRRSalt148Stopped.lean:18`

```lean
theorem cache_writes_fixed (e : Bytes ≃ Bytes) (t : Table Bytes State)
    (log : List (Bytes × State)) (base : fixesCache e t)
    (keys : ∀ av ∈ log, e av.1 = av.1) :
    fixesCache e (Round167.cacheWrites log t)
```

`AspisRRSalt148Stopped.lean:38`

```lean
theorem stopped_rekey_law {X O : Type} (preProg : Program Bytes State X)
    (suffix : View Bytes State X → Program Bytes State O)
    (choose : View Bytes State X → Bytes ≃ Bytes) (t : Table Bytes State)
    (score : View Bytes State X → View Bytes State O → ℚ) :
    lazyMean preProg t (fun pre =>
      let u := Round167.cacheWrites pre.1 t
      if fixesCache (choose pre) u then
        lazyMean (rekey (choose pre) (suffix pre)) u
          (fun z => score pre (rekeyView (choose pre).symm z))
      else 0) =
    lazyMean preProg t (fun pre =>
      let u := Round167.cacheWrites pre.1 t
      if fixesCache (choose pre) u then lazyMean (suffix pre) u (score pre) else 0)
```

`AspisRRSalt148Stopped.lean:65`

```lean
theorem stopped_leaf_swap_law {X O : Type} (preProg : Program Bytes State X)
    (suffix : View Bytes State X → Program Bytes State O)
    (a b : View Bytes State X → PVSim.Round23.Leaf)
    (t : Table Bytes State)
    (score : View Bytes State X → View Bytes State O → ℚ) :
    lazyMean preProg t (fun pre =>
      let e := Equiv.swap (a pre).address (b pre).address
      let u := Round167.cacheWrites pre.1 t
      if fixesCache e u then
        lazyMean (rekey e (suffix pre)) u (fun z => score pre (rekeyView e.symm z))
      else 0) =
    lazyMean preProg t (fun pre =>
      let e := Equiv.swap (a pre).address (b pre).address
      let u := Round167.cacheWrites pre.1 t
      if fixesCache e u then lazyMean (suffix pre) u (score pre) else 0)
```

`AspisRRSalt148Prefix.lean:16`

```lean
def payloadPrefix {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) :
    Program Bytes State (Nat → Bytes) :=
  let p := D.privateInput m.val k.val
  if f = 0 then .done (D.pay m.val k.val p 0 []) else
  bind (program nodeC
    (famAddr 0 (D.pay m.val k.val p 0 []) (familySalt (saltsAt v m k 0))) 18 0) fun r0 =>
  if f = 1 then .done (D.pay m.val k.val p 1 [r0]) else
  bind (program nodeC
    (famAddr 1 (D.pay m.val k.val p 1 [r0]) (familySalt (saltsAt v m k 1))) 18 0) fun r1 =>
  bind (receivedTranscript (D.transcript m.val k.val p r0 r1)) fun cs =>
    .done (D.pay m.val k.val p 2 ([r0,r1] ++ cs))
```

`AspisRRSalt148Prefix.lean:31`

```lean
theorem payload_prefix_actual {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (H : Bytes → State) :
    (eval H (payloadPrefix D v m k f)).2 = selectedPayload D v m k f H
```

`AspisRRSalt148Avoid.lean:41`

```lean
theorem other_family_prefix_avoids {n : Nat} (v : Values n)
    (m : Fin n) (k : Fin 8) (f g : Fin 3) (i : Fin 262144) (r : State)
    (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (ne : g ≠ f) (pay targetPay : Nat → Bytes) (H : Bytes → State) :
    ∀ av ∈ (eval H (program nodeC (famAddr g.val pay (familySalt (saltsAt v m k g))) 18 0)).1,
      av.1 ≠ (familyLeaf f targetPay (saltsAt v m k f) i.val).address ∧
      av.1 ≠ (familyLeaf f targetPay (Function.update (saltsAt v m k f) i r) i.val).address
```

`AspisRRSalt148Avoid.lean:97`

```lean
def payloadPlan (f : Fin 3) (p0 : Nat → Bytes)
    (t0 : Program Bytes State State) (t1 : State → Program Bytes State State)
    (tx : State → State → Program Bytes State (List State))
    (p1 : State → Nat → Bytes) (p2 : State → State → List State → Nat → Bytes) :
    Program Bytes State (Nat → Bytes) :=
  if f = 0 then .done p0 else bind t0 fun r0 =>
    if f = 1 then .done (p1 r0) else bind (t1 r0) fun r1 =>
      bind (tx r0 r1) fun cs => .done (p2 r0 r1 cs)
```

`AspisRRSalt148Avoid.lean:106`

```lean
def avoids {O : Type} (p : Program Bytes State O) (H : Bytes → State)
    (a b : Bytes) : Prop := ∀ av ∈ (eval H p).1, av.1 ≠ a ∧ av.1 ≠ b
```

`AspisRRSalt148Avoid.lean:147`

```lean
theorem payload_prefix_avoids {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (targetPay : Nat → Bytes) :
    avoids (payloadPrefix D v m k f) H
      (familyLeaf f targetPay (saltsAt v m k f) i.val).address
      (familyLeaf f targetPay (Function.update (saltsAt v m k f) i r) i.val).address
```

`AspisRRSalt148CutLaw.lean:15`

```lean
def payloadSwap {n : Nat} (v : Values n) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (r : State) (pay : Nat → Bytes) : Bytes ≃ Bytes :=
  Equiv.swap (familyLeaf f pay (saltsAt v m k f) i.val).address
    (familyLeaf f pay (Function.update (saltsAt v m k f) i r) i.val).address
```

`AspisRRSalt148CutLaw.lean:22`

```lean
theorem payload_prefix_cache_fixed {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v w : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3)
    (i : Fin 262144) (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    let t := Round102.install (derivAddress (inventoryData D) s) w emptyTable
    let pre := eval (complete t H) (payloadPrefix D v m k f)
    fixesCache (payloadSwap v m k f i r pre.2) (Round167.cacheWrites pre.1 t)
```

`AspisRRSalt148CutLaw.lean:45`

```lean
theorem payload_prefix_rekey_law {Private O : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v w : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3)
    (i : Fin 262144) (r : State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (suffix : View Bytes State (Nat → Bytes) → Program Bytes State O)
    (score : View Bytes State (Nat → Bytes) → View Bytes State O → ℚ) :
    let t := Round102.install (derivAddress (inventoryData D) s) w emptyTable
    lazyMean (payloadPrefix D v m k f) t (fun pre =>
      let e := payloadSwap v m k f i r pre.2
      lazyMean (rekey e (suffix pre)) (Round167.cacheWrites pre.1 t)
        (fun z => score pre (rekeyView e.symm z))) =
    lazyMean (payloadPrefix D v m k f) t (fun pre =>
      lazyMean (suffix pre) (Round167.cacheWrites pre.1 t) (score pre))
```

`AspisRRSalt148Adaptive.lean:14`

```lean
theorem invisible_prefix_law {X O : Type} (preProg : Program Bytes State X)
    (q : Program Bytes State O) (t : Table Bytes State) (score : View Bytes State O → ℚ) :
    lazyMean preProg t (fun pre =>
      lazyMean q (Round167.cacheWrites pre.1 t) score) = lazyMean q t score
```

`AspisRRSalt148Adaptive.lean:30`

```lean
theorem actual_payload_adaptive_law {Private O : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v w : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3)
    (i : Fin 262144) (r : State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (q : Program Bytes State O) (score : View Bytes State O → ℚ) :
    let t := Round102.install (derivAddress (inventoryData D) s) w emptyTable
    lazyMean (payloadPrefix D v m k f) t (fun pre =>
      let e := payloadSwap v m k f i r pre.2
      lazyMean (rekey e q) (Round167.cacheWrites pre.1 t)
        (fun z => score (rekeyView e.symm z))) = lazyMean q t score
```

`AspisRRSalt148Worlds.lean:15`

```lean
def saltPairGood {n : Nat} (v : Values n) (j : RoundSalt147.Coord n) (r : State) : Prop :=
  Function.Injective v ∧ Function.Injective (Function.update v j r)
```

`AspisRRSalt148Worlds.lean:26`

```lean
theorem salt_pair_good_exchange {n : Nat} (v : Values n) (j : RoundSalt147.Coord n) (r : State) :
    saltPairGood (Function.update v j r) j (v j) ↔ saltPairGood v j r
```

`AspisRRSalt148Worlds.lean:34`

```lean
theorem actual_payload_two_world_law {Private O : Type} {n : Nat}
    (D : OrderedData Private) (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144)
    (q : Values n → Program Bytes State O)
    (score : Values n → State → View Bytes State O → ℚ) :
    mean (fun v : Values n => mean (fun r : State =>
      let fresh := Function.update v (coordinate m k f i) r
      let t := Round102.install (derivAddress (inventoryData D) s) fresh emptyTable
      if saltPairGood v (coordinate m k f i) r then
        lazyMean (payloadPrefix D v m k f) t (fun pre =>
          let e := payloadSwap v m k f i r pre.2
          lazyMean (rekey e (q fresh)) (Round167.cacheWrites pre.1 t)
            (fun z => score fresh (v (coordinate m k f i)) (rekeyView e.symm z)))
      else 0)) =
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        lazyMean (q v) (Round102.install (derivAddress (inventoryData D) s) v emptyTable)
          (score v r)
      else 0))
```

Status: target not yet established.
