# RR-SALT round 144

Proved K1: the exact installed-family history equation and the recorded `honest_stage_swap` statement, closing A1 at the honest-family stage. Proved Y2's installed two-world law for arbitrary adaptive programs and complete-view scores, the factor-two combined seed/salt exclusion, and the entropy union on its explicit product carrier. Proved each new charged term below one unit of `2^-100` per observed call at the three tabulated call counts. The corrected END event has not been connected to that exclusion. X2, D0, A2, A3, `RR_end_R3`, the complete END size table and its dependency-cone format check remain open. Out of scope: the real program; any bit figure.

Obligation note: these are model execution and probability theorems advancing RR obligation 15 toward obligations 14 and 13. They are not source refinements or a composed security theorem.

## Continuation and accounting contract

Both round-143 sections, including its final compile-free cone note and the submitted residual, were read first. No round-144 record existed. The upstream branch was merged before new compiles. Round 143 and earlier dependency objects were reused, without repeating their compiles. Only new round-144 files are authored here. No wallet key was created, removed or changed.

Owner ruling, 25 November 2026, relayed by the privacy lead:

> an honest spend the attacker observes counts as one unit of attacker work, alongside each submitted proof and each hash query. So this lane's per-honest-call terms are acceptable only if PROVED and at most one unit of 2^-100 per call: state each per-call term's size against that line. It is an accounting rule, not a credit; the target is unchanged.

## K1: installed histories and A1

`AspisRRSalt144Family.lean:68`, `installed_family_history`, is the characteristic equation requested by the round-143 residual. The prefix is exactly the finite ordered list `(derivation address, installed salt)`; its suffix is the complete nodeC tree evaluation under the background oracle. `tree_eval_installed` proves that installing derivation answers changes no leaf or node answer, from address separation. This avoids evaluating a height-18 recurrence.

`AspisRRSalt144Honest.lean:58`, `honest_stage_swap`, proves exactly the statement submitted in round 143: change the chosen installed derivation answer, swap its old/new leaf addresses in the background oracle, update the prefix answer, rename the rest of the complete history, and preserve the root. Neither the conclusion nor its old/new salt-injectivity premises was weakened. `family_leaf_pairing` uses round 143's materialised pairing. The generic prefix and history-join lemmas in `AspisRRSalt144History.lean` discharge the concrete history assembly.

A1 is closed at this stage scope. This does not yet pair a whole ordered call, accepted reply or campaign. The two injectivity exclusions are charged in Y2 below; they are not restrictions on an adversary.

Resource event: `rr-salt-r144-honest-a3` exited 1 at the kernel memory guard, peak RSS 7,169,156 KiB. Its replacement factors finite-prefix mapping and view concatenation into symbolic lemmas. `rr-salt-r144-history-a2` and `rr-salt-r144-honest-a4` exit 0, the latter at 4,441,876 KiB. No cap or Lean limit was increased. Earlier family elaboration failures were replaced by explicit address-function rewrites and bounded lookup simplification. Every attempt, including failed versions, has a short receipt.

## K2: two-world law, exclusions and entropy

`AspisRRSalt144Relabel.lean` proves the complete lazy-oracle relabeling law by induction on an arbitrary adaptive program. It retains hits, repeated queries, answer-dependent branches, the complete log and the output. The inverse view map restores the score. The installed table is unchanged by a permutation fixing its derivation keys.

`AspisRRSalt144Worlds.lean:31`, `installed_two_world_law`, combines that law with `exchange_law`: exchange one uniformly sampled salt coordinate and an independent uniform replacement, and swap two leaf addresses in the oracle. Every complete-view score has exactly the same mean in both worlds. The two leaves may depend on the entire old vector and replacement. Domain separation discharges that the swap fixes every campaign derivation key. This theorem has no proposition premises, not even distinct seeds. It is a law on the installed campaign coordinate carrier for any program; it does not assert that an actual call or campaign equals its renamed partner. That is the later execution pairing.

Write `N(n) = 24*n*262144` and

`B(n) = 4*n*(8*n-1)/(2^256-1) + choose(N(n),2)/2^256`.

`coin_collision_bound` proves the combined charge on independent nonzero seeds and uniform salt vectors. The replacement exchange preserves this law as well. `two_world_collision_bound` bounds a collision in either world by **`2 * B(n)`**. The factor two is explicit and proved by union, with no good-branch normalization. The seed and salt terms each occur twice; no exclusion is silently discarded. The seed carrier has cardinality `2^256-1`, reusing round 2's proved nonzero-seed law.

`two_world_exclusion_with_entropy` attaches the entropy event to that same exclusion on the product of seeds, salts, replacement and the round-143 entropy coins. Its bound is

`2 * B(n) + 8*n*(2/2^256)^16`.

This is an explicit event bound on that product carrier. Identifying an entropy-related terminal outcome of the corrected END execution with this union remains open; a zero public nonce and OS entropy failure are still outside the bounded redraw-exhaustion arm. The existing round-133 END uses the earlier `genR3`; no equality with the corrected ordered execution is asserted.

## Sizes of the new exclusion terms

`AspisRRSalt144Sizes.lean` splits `2*B(n)` into `seedTwo` and `saltTwo`. The three `charged_terms_*` theorems prove, separately for each listed term, `term(n) * 2^100 < n` at `n = 1`, `1000`, and `2^20`. Thus its per-observed-call contribution is strictly below one contract unit at each tabulated count. These are exact rational Lean proofs; the decimal entries below are rounded upward. These terms contain no query budget, so the same entries apply at `Q = 1` and `Q = 2^40`.

| Contribution in units of `2^-100` | n = 1 total / per call | n = 1000 total / per call | n = 2^20 total / per call |
|---|---:|---:|---:|
| Doubled seed birthday | 6.131E-46 / 6.131E-46 | 7.006E-40 / 7.006E-43 | 7.704E-34 / 7.347E-40 |
| Doubled salt birthday | 4.334E-34 / 4.334E-34 | 4.334E-28 / 4.334E-31 | 4.765E-22 / 4.544E-28 |
| Redraw exhaustion | `1 * 2^-3977` / `2^-3977` | `1000 * 2^-3977` / `2^-3977` | `1048576 * 2^-3977` / `2^-3977` |

This is the table for the newly proved exclusion, not the requested complete END size table. No redirect-resistance security figure follows from it.

## Pinned seed-reader inventory

At `c88da9f6fbd`, the checked spend chain is `crates/aspis-wallet/src/spend.rs:93,107` → `crates/aspis-r1-cost-probe/src/publication_binding.rs:12,22` → `RealR1_publication.rs:139-145,116-125,104-108,51-61` → `prover.rs:916-926,949-966` → `prove_masked_attempt_timed_with_digest` (`prover.rs:246-258`) → the attempt body (`:282-334,321,411-420`) → `derive_private_salt_step` (`:1057-1059`) → `crates/aspis-prover/src/state_only_entropy.rs:791-808`. The seed is read in the salt-hash input at `:807`. The pin-wide seed-name inventory for these crates and the entropy module was checked again: construction, zero checks, moves and tests, plus the profile/spend derivation readers at `:700,724,747`, give no additional reader on this publication chain. This agrees with round 142's inventory; it is not a new source refinement or a proof of the full call graph. The conclusion concerns this chain, not the earlier state-only spending implementation.

## K3 through K5: precise stopping point

Stopped before X2. The corrected `orderedCall` currently returns only `Exit`. No corrected public reply interface is defined. The older `R3Data.pubF` takes the call seeds and entire internal log (`AspisRRSalt11Code.lean:129`), so its public-replay factorisation cannot be inferred from its type. No salt-independent callback assumption or arbitrary-adversary restriction is introduced to cover this gap.

Next deliverable: retain the actual ordered attempt's public transcript, roots and shown opening data; define the reply replay from exactly that public data; prove projection to the existing ordered execution and reply/payload factorisation. Then construct D0 satisfying `ChalSeparatedReal`, those factorisations and the private/received-transcript acceptance-input form jointly. D0 is not delivered here. The round-108 satisfier still covers only its recorded earlier premises.

Pinned-prover instance obligations remaining open: the private expander's noninterference; correspondence of the full transcript plan and scanner/check inputs; every retry/abort path; reply serialization and shown-opening replay; payload factorisation; correspondence of source salt/seed draws with the product carrier and the entropy terminal arm; complete corrected-call/campaign instrumentation and its nodeC terminal verifier. A2 (one-call pairing), A3 (campaign pairing), the adaptive queried/invariant mass attachment and corrected END composition are not proved. No `RR_end_R3` theorem has been defined, so no actual end-theorem cone or complete END size table can be reported.

The inherited ten-item list remains at its earlier nodeC scope for items 1-3; item 4 and item 5 do not yet cover the corrected retry campaign; item 6 remains partial; item 7 covers its earlier premises only; item 8's pointwise terminal inclusion is reused but its corrected mass attachment remains open; items 9-10 remain open.

## Preliminary format inventory; K5 not delivered

There is no end theorem to audit. Consequently the answer for each possible end dependency below is **undetermined**, not an assertion of independence. The lexical inventory of RR-SALT sources finds 20 files naming the old verifier explicitly, including an explicit old-instance comparison and parameterised predecessors. It is not a declaration-level cone. Every match is `AspisR33.dV_aspisR33`; none of the other three fully qualified names is directly spelled in an RR-SALT source. Imports can still reach them.

The direct old-verifier definitions found are:

| File | Definition | Uses previous verifier in this definition? | End dependence at previous format |
|---|---|---|---|
| `AspisRRSalt11Code.lean:188` | `genR3` | Yes | Undetermined; END absent |
| `AspisRRSalt25Run.lean:31` | `genR3S` | Yes | Undetermined; END absent |
| `AspisRRSalt28Run.lean:34` | `genR3S` | Yes | Undetermined; END absent |
| `AspisRRSalt3Run.lean:319` | `genR` | Yes | Undetermined; END absent |
| `AspisRRSalt4Code.lean:344` | `genR2` | Yes | Undetermined; END absent |
| `AspisRRSalt61Campaign.lean:29` | `genR3Node` | Yes | Undetermined; END absent |
| `AspisRRSalt66Campaign.lean:22` | `genR3I` | Yes | Undetermined; END absent |
| `AspisRRSalt6Shape.lean:138` | `gen` | Yes | Undetermined; END absent |

Additional lexical matches occur in the following theorem statements or proofs:

- `AspisRRSalt11Code.lean`: `erase_genR3` (line 253).
- `AspisRRSalt29Inventory.lean`: `campaign_save_origin` (line 19).
- `AspisRRSalt31NoMarker.lean`: `campaign_no_marker` (line 40).
- `AspisRRSalt43Received.lean`: `visit_stage_received` (line 21).
- `AspisRRSalt43Visit.lean`: `campaign_visit_agree` (line 105).
- `AspisRRSalt44Received.lean`: `projected_visit_received` (line 20).
- `AspisRRSalt49Visit.lean`: `visit_stage_received_nodeC` (line 21).
- `AspisRRSalt4Lazy.lean`: `touch_obs_view` (line 226).
- `AspisRRSalt60Stage.lean`: `visit_computed_root_stage` (line 42).
- `AspisRRSalt68Terminal.lean`: `terminal_old` (line 18).
- `AspisRRSalt6Blocks.lean`: `genG_blocks` (line 197), `genG_blocks` (line 200), `genG_blocks` (line 204).
- `AspisRRSalt6Generic.lean`: `genS_blocks` (line 200), `genS_blocks` (line 203), `genS_blocks` (line 207), `samplerReads_le_gen` (line 260).
- `AspisRRSalt6Partition.lean`: `operational_count_le` (line 28), `accepted_residual_bound_le` (line 48), `residual_bound_one_le` (line 88), `RR_end_collision_partition_le` (line 128).

The requested four-name end-cone verdict remains: `dV_aspisR33` — undetermined; `AspisRows40.FinalStarts.decFinal` — undetermined; `BinMerkle32Path.nodeInput` — undetermined; `BinRawByteCollisionTargets.pred` — undetermined. The proved family trees use `nodeC`, whose shared layout equality was proved in round 143. This local fact is not a substitute for the missing end-cone audit.

## Hypotheses and validation

All top-level statements below are model theorems. Their exact statements include every quantified parameter. Finite/nonempty carrier and decidable-equality instances are mathematical interfaces for finite means, maps and tables. No source contract, axiom, probability assertion, or adversary restriction is added as a premise.

- `honest_stage_swap` and `family_leaf_pairing`: old and updated salt-vector injectivity, precisely the two collision exclusions charged above.
- `tree_eval_congr`: pointwise equality at every leaf and node input; `tree_eval_installed` discharges both by derivation-domain separation.
- `tree_history_map`: leaf/node separation from the changed derivation key; discharged in `honest_stage_swap` by the proved grammar facts.
- `derivation_prefix_map`: derivation-key injectivity and the renaming fixing those keys; discharged for the family by `family_derivation_injective` and leaf/derivation separation.
- `history_join`: the five displayed equalities are generic view-algebra inputs, each supplied by the characteristic, tree, prefix and map theorems in A1.
- `installed_table_fixed` and `lazy_installed_rekey`: the permutation fixes every reserved key; `installed_two_world_law` discharges it from leaf/derivation separation.
- Every other theorem has no proposition premise. In particular, Y2's law and mass bounds do not assume seed or salt injectivity, nor impose any condition on an adversary's input choices.

Seven final modules have exit-0 focused X20 compiles. The accepted axioms outputs contain only `propext`, `Classical.choice` and `Quot.sound`. `RR-SALT-ROUND144-RECEIPTS.json` records all 21 attempts, with exact source hashes/revisions, exit, wall time, peak RSS, swap, cgroup cap, axioms output and the committed path-list hash. The ordered `LEAN_PATH` uses the lane overlay first, the main RR read-only overlay second, then the X20 environment roots. No earlier dependency object was recompiled. No package or unchanged manifest replay was run. Every started job has finished; no round-144 background job remains.

Landing check exits 0.

## Exact theorem statements

The names below are in `AspisRR.RoundSalt144`. The Relabel section additionally has the implicit section parameters `{I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]`; `put_rekey` omits the last two instances. Each module opens the namespaces shown in its source. Definitions used by the statements are in the cited new modules or their unchanged imports.

`AspisRRSalt144Family.lean:16`

```lean
theorem family_derivation_injective (P : PubData) (m : Nat) (s : CallSeeds)
    (k : Nat) (f : Fin 3) : Function.Injective (addrR P m s k f)
```

`AspisRRSalt144Family.lean:22`

```lean
theorem leaf_ne_family_derivation (P : PubData) (m : Nat) (s : CallSeeds)
    (k : Nat) (f : Fin 3) (i : Fin 262144) (l : Leaf) :
    l.address ≠ addrR P m s k f i
```

`AspisRRSalt144Family.lean:31`

```lean
theorem node_ne_family_derivation (P : PubData) (m : Nat) (s : CallSeeds)
    (k : Nat) (f : Fin 3) (i : Fin 262144) (l r : State) :
    nodeC l r ≠ addrR P m s k f i
```

`AspisRRSalt144Family.lean:40`

```lean
theorem tree_eval_congr (H K : Bytes → State) (leaf : Nat → Leaf)
    (hl : ∀ i, K (leaf i).address = H (leaf i).address)
    (hn : ∀ l r, K (nodeC l r) = H (nodeC l r)) :
    ∀ height i, eval K (program nodeC (fun j => (leaf j).address) height i) =
      eval H (program nodeC (fun j => (leaf j).address) height i)
```

`AspisRRSalt144Family.lean:51`

```lean
theorem tree_eval_installed (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (f : Fin 3) (salts : Fin 262144 → State) (H : Bytes → State)
    (leaf : Nat → Leaf) (height i : Nat) :
    eval (complete (Round102.install (addrR P m s k f) salts emptyTable) H)
      (program nodeC (fun j => (leaf j).address) height i) =
      eval H (program nodeC (fun j => (leaf j).address) height i)
```

`AspisRRSalt144Family.lean:68`

```lean
theorem installed_family_history (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (f : Fin 3) (pay : Nat → Bytes) (salts : Fin 262144 → State)
    (H : Bytes → State) :
    let tree := eval H (program nodeC (famAddr f.val pay (familySalt salts)) 18 0)
    eval (complete (Round102.install (addrR P m s k f) salts emptyTable) H)
      (orderedFamily P m s k f pay) =
      (List.ofFn (fun i : Fin 262144 => (addrR P m s k f i, salts i)) ++ tree.1, tree.2)
```

`AspisRRSalt144History.lean:10`

```lean
theorem derivation_prefix_map {N : Nat} (derive : Fin N → Bytes)
    (distinct : Function.Injective derive) (salts : Fin N → State)
    (selected : Fin N) (replacement : State) (rename : Bytes → Bytes)
    (fixed : ∀ i, rename (derive i) = derive i) :
    (List.ofFn (fun i => (derive i, salts i))).map
      (fun av => if av.1 = derive selected then (av.1,replacement)
        else (rename av.1,av.2)) =
      List.ofFn (fun i => (derive i, Function.update salts selected replacement i))
```

`AspisRRSalt144History.lean:29`

```lean
theorem history_join (old fresh tree tree' : View Bytes State State)
    (beforeOld beforeNew : List (Bytes × State))
    (change rename : Bytes × State → Bytes × State)
    (ho : old = (beforeOld ++ tree.1, tree.2))
    (hn : fresh = (beforeNew ++ tree'.1, tree'.2))
    (ht : tree' = (tree.1.map rename, tree.2))
    (hp : beforeOld.map change = beforeNew) (hm : tree.1.map change = tree.1.map rename) :
    fresh = (old.1.map change, old.2)
```

`AspisRRSalt144Honest.lean:20`

```lean
theorem family_leaf_address (f : Fin 3) (pay : Nat → Bytes)
    (salts : Fin 262144 → State) :
    (fun i => (familyLeaf f pay salts i).address) = famAddr f.val pay (familySalt salts) := rfl

/-- The materialised-stage pairing specialises to the actual family grammar. -/
theorem family_leaf_pairing (f : Fin 3) (pay : Nat → Bytes)
    (salts : Fin 262144 → State) (selected : Fin 262144) (replacement : State)
    (oldDistinct : Function.Injective salts)
    (newDistinct : Function.Injective (Function.update salts selected replacement)) :
    ∀ j < 262144, (familyLeaf f pay (Function.update salts selected replacement) j).address =
      Equiv.swap (familyLeaf f pay salts selected.val).address
        (familyLeaf f pay (Function.update salts selected replacement) selected.val).address
        (familyLeaf f pay salts j).address
```

`AspisRRSalt144Honest.lean:25`

```lean
theorem family_leaf_pairing (f : Fin 3) (pay : Nat → Bytes)
    (salts : Fin 262144 → State) (selected : Fin 262144) (replacement : State)
    (oldDistinct : Function.Injective salts)
    (newDistinct : Function.Injective (Function.update salts selected replacement)) :
    ∀ j < 262144, (familyLeaf f pay (Function.update salts selected replacement) j).address =
      Equiv.swap (familyLeaf f pay salts selected.val).address
        (familyLeaf f pay (Function.update salts selected replacement) selected.val).address
        (familyLeaf f pay salts j).address
```

`AspisRRSalt144Honest.lean:41`

```lean
theorem tree_history_map (H : Bytes → State) (leaf : Nat → Leaf)
    (d : Bytes) (replacement : State) (rename : Bytes → Bytes)
    (hl : ∀ i, (leaf i).address ≠ d) (hn : ∀ l r, nodeC l r ≠ d) :
    ∀ height i,
      (eval H (program nodeC (fun j => (leaf j).address) height i)).1.map
        (fun av => if av.1 = d then (av.1,replacement) else (rename av.1,av.2)) =
      (eval H (program nodeC (fun j => (leaf j).address) height i)).1.map
        (fun av => (rename av.1,av.2))
```

`AspisRRSalt144Honest.lean:58`

```lean
theorem honest_stage_swap (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (f : Fin 3) (pay : Nat → Bytes) (salts : Fin 262144 → State)
    (selected : Fin 262144) (replacement : State)
    (oldDistinct : Function.Injective salts)
    (newDistinct : Function.Injective (Function.update salts selected replacement))
    (H : Bytes → State) :
    let derive := fun i : Fin 262144 => addrR P m s k f i
    let fresh := Function.update salts selected replacement
    let a := famAddr f.val pay (familySalt salts) selected.val
    let b := famAddr f.val pay (familySalt fresh) selected.val
    let swap := Equiv.swap a b
    let K := complete (Round102.install derive salts emptyTable) H
    let K' := complete (Round102.install derive fresh emptyTable) (H ∘ swap)
    eval K' (orderedFamily P m s k f pay) =
      ((eval K (orderedFamily P m s k f pay)).1.map (fun av =>
        if av.1 = derive selected then (av.1,replacement) else (swap av.1,av.2)),
       (eval K (orderedFamily P m s k f pay)).2)
```

`AspisRRSalt144Relabel.lean:22`

```lean
theorem put_rekey (e : I ≃ I) (t : Table I A) (i : I) (a : A) :
    put (t ∘ e.symm) (e i) a = (put t i a) ∘ e.symm
```

`AspisRRSalt144Relabel.lean:34`

```lean
theorem lazy_rekey (e : I ≃ I) (p : Program I A O) (t : Table I A)
    (score : View I A O → ℚ) :
    lazyMean (rekey e p) (t ∘ e.symm) score =
      lazyMean p t (fun v => score (rekeyView e v))
```

`AspisRRSalt144Relabel.lean:54`

```lean
theorem lazy_rekey_back (e : I ≃ I) (p : Program I A O) (t : Table I A)
    (score : View I A O → ℚ) :
    lazyMean (rekey e p) (t ∘ e.symm) (fun v => score (rekeyView e.symm v)) =
      lazyMean p t score
```

`AspisRRSalt144Relabel.lean:69`

```lean
theorem install_rekey {N : Nat} (e : I ≃ I) (derive : Fin N → I)
    (values : Fin N → A) (t : Table I A) :
    (Round102.install derive values t) ∘ e.symm =
      Round102.install (e ∘ derive) values (t ∘ e.symm)
```

`AspisRRSalt144Relabel.lean:81`

```lean
theorem installed_table_fixed {N : Nat} (e : I ≃ I) (derive : Fin N → I)
    (values : Fin N → A) (fixed : ∀ i, e (derive i) = derive i) :
    (Round102.install derive values emptyTable) ∘ e.symm =
      Round102.install derive values emptyTable
```

`AspisRRSalt144Resample.lean:19`

```lean
theorem exchange_involutive {A : Type} {N : Nat} (i : Fin N) :
    Function.Involutive (exchange (A := A) i)
```

`AspisRRSalt144Resample.lean:30`

```lean
theorem exchange_law {A : Type} [Fintype A] [Nonempty A] {N : Nat}
    (i : Fin N) (score : (Fin N → A) → A → ℚ) :
    mean (fun v => mean (fun r => score (Function.update v i r) (v i))) =
      mean (fun v => mean (fun r => score v r))
```

`AspisRRSalt144Resample.lean:52`

```lean
theorem coin_collision_bound (n : Nat) :
    mean (fun seeds : Fin (8*n) → NZ => mean (fun values =>
      RoundSalt143.ind (coinCollision seeds values))) ≤ combinedCollisionTerm n
```

`AspisRRSalt144Resample.lean:69`

```lean
theorem two_world_collision_bound (n : Nat)
    (i : Fin (Fintype.card (DerivIndex n))) :
    mean (fun seeds : Fin (8*n) → NZ => mean (fun values => mean (fun r : State =>
      RoundSalt143.ind (coinCollision seeds values ∨
        coinCollision seeds (Function.update values i r))))) ≤
      2 * combinedCollisionTerm n
```

`AspisRRSalt144Resample.lean:94`

```lean
theorem two_world_exclusion_with_entropy (n : Nat)
    (i : Fin (Fintype.card (DerivIndex n))) :
    mean (fun seeds : Fin (8*n) → NZ => mean (fun values => mean (fun r : State =>
      mean (fun coins : RoundSalt143.EntropyCoins n => RoundSalt143.ind
        ((coinCollision seeds values ∨ coinCollision seeds (Function.update values i r)) ∨
          RoundSalt143.entropyFailure n coins))))) ≤
      2 * combinedCollisionTerm n + RoundSalt143.entropyTerm n
```

`AspisRRSalt144Sizes.lean:14`

```lean
theorem exclusion_terms (n : Nat) :
    2 * combinedCollisionTerm n = seedTwo n + saltTwo n
```

`AspisRRSalt144Sizes.lean:20`

```lean
theorem charged_terms_one :
    seedTwo 1 * (2:ℚ)^100 < 1 ∧ saltTwo 1 * (2:ℚ)^100 < 1 ∧
      RoundSalt143.entropyTerm 1 * (2:ℚ)^100 < 1
```

`AspisRRSalt144Sizes.lean:27`

```lean
theorem charged_terms_thousand :
    seedTwo 1000 * (2:ℚ)^100 < 1000 ∧ saltTwo 1000 * (2:ℚ)^100 < 1000 ∧
      RoundSalt143.entropyTerm 1000 * (2:ℚ)^100 < 1000
```

`AspisRRSalt144Sizes.lean:34`

```lean
theorem charged_terms_million :
    seedTwo (2^20) * (2:ℚ)^100 < 2^20 ∧ saltTwo (2^20) * (2:ℚ)^100 < 2^20 ∧
      RoundSalt143.entropyTerm (2^20) * (2:ℚ)^100 < 2^20
```

`AspisRRSalt144Worlds.lean:17`

```lean
theorem lazy_installed_rekey {I A O : Type} [DecidableEq I]
    [Fintype A] [Nonempty A] {N : Nat} (derive : Fin N → I)
    (values : Fin N → A) (e : I ≃ I) (p : Program I A O)
    (score : View I A O → ℚ) (fixed : ∀ i, e (derive i) = derive i) :
    lazyMean (rekey e p) (Round102.install derive values emptyTable)
      (fun v => score (rekeyView e.symm v)) =
      lazyMean p (Round102.install derive values emptyTable) score
```

`AspisRRSalt144Worlds.lean:31`

```lean
theorem installed_two_world_law {O : Type} {n : Nat} (D : R3Data)
    (seeds : Fin (8*n) → NZ) (i : Fin (Fintype.card (DerivIndex n)))
    (a b : (Fin (Fintype.card (DerivIndex n)) → State) → State → Leaf)
    (p : (Fin (Fintype.card (DerivIndex n)) → State) → State → Program Bytes State O)
    (score : (Fin (Fintype.card (DerivIndex n)) → State) → State → View Bytes State O → ℚ) :
    mean (fun values => mean (fun r : State =>
      let fresh := Function.update values i r
      let e := Equiv.swap (a values r).address (b values r).address
      lazyMean (rekey e (p fresh (values i)))
        (Round102.install (derivAddress D seeds) fresh emptyTable)
        (fun v => score fresh (values i) (rekeyView e.symm v)))) =
    mean (fun values => mean (fun r : State =>
      lazyMean (p values r) (Round102.install (derivAddress D seeds) values emptyTable)
        (score values r)))
```

Status: target not yet established.
