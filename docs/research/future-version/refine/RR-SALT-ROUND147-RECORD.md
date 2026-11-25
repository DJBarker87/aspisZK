# RR-SALT round 147

Proved the deterministic M1' equality of the existing published reply of the actual corrected ordered call under the global installed salt/leaf swap. The proof transports all three dependent tree builds, the actual received transcript, every retry decision and the final accepted/error/exhausted exit; it does not stop at a stage context. The final statement requires non-visibility only when the selected attempt is actually published. Proved the deterministic three-input queried-or-invariant split for an arbitrary submission program after that actual call. M2's good-submass law and ask-read salt-guess mass are not proved. M3 D0, full A2/A3, `RR_end_R3`, the complete END size table and M6 remain open. Stopped inside M2 before its probabilistic attachment. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's corrected model execution toward obligations 14 and 13. Every result here is a model theorem. No source-to-model refinement or composed security result is claimed.

## Accepted boundary and contract

Read `RR-SALT-ROUND146-RECORD.md` first. No round-147 record existed. Reused round 146 at `a0be802e8d0` unchanged: enriched ordered execution, exact projection, retained public replay, publication/reply factorisation, the concrete local factor instance and the stage-context swap. The specified RR-SALT reviews, RR-LEAN reviews 152-154 and 159-221, mass targets, both missing-label arms, window/consumer kernels and salt-inventory law were read. Upstream was fetched and merged before compiling; the merge was already up to date. Only new round-147 paths are added. No wallet or account key was created, removed or changed.

Owner ruling, 25 November 2026, relayed by the privacy lead:

> an honest spend the attacker observes counts as one unit of attacker work, alongside each submitted proof and each hash query. So this lane's per-honest-call terms are acceptable only if PROVED and at most one unit of 2^-100 per call: state each per-call term's size against that line. It is an accounting rule, not a credit; the target is unchanged.

## M1': actual corrected-call reply equality

`AspisRRSalt147Installed.lean` names the existing global coordinate carrier as `Coord n` and its salt vector as `Values n`. `coordinate` maps bounded call, attempt, family and leaf indices into that carrier. `coordinate_injective` proves this mapping injective; `coordinate_address` identifies its reserved address with the actual `addrR` read by the corrected call. `installed` is exactly completion of the global installed derivation table by a background oracle.

`global_family` identifies the retained result of an actual family under that global installation with `installedTrace` using the corresponding global salt coordinates. It derives every salt from a populated installed entry. All global derivation inputs are disjoint from every leaf and node input. The proof is symbolic and does not evaluate a concrete tree.

`AspisRRSalt147Attempt.lean` names `builtAt`: evaluate family 0; form family 1's payload from the received first root; execute the actual squeeze plan using both roots; form family 2's payload from those roots and received squeezes. `attemptAt` applies the existing early branch and verdict to that data. `global_transcript` proves global derivation installation does not affect an adaptive squeeze plan. `global_attempt` identifies the actual enriched attempt with `attemptAt`, early terminal/rejection branches included. These are characteristic equations for the existing execution, not a replacement execution.

`salts_update_same` and `salts_update_other` in `AspisRRSalt147Separation.lean` identify the selected local update and preservation of every other stage's salt tape. `salts_injective` derives each stage's injectivity from the global vector. `other_trace_fixed` uses old/new global injectivity and address salt extraction to show every other stage avoids both swapped leaf inputs, regardless of payload. It preserves the complete retained tree trace of those other stages.

`AspisRRSalt147Built.lean` defines `selectedPayload` from the selected field of the actual ordered materialisation. `leafSwap` swaps the old/new leaf addresses formed with that actual payload. `built_swap` transports the complete dependent build: the selected family is evaluated with its updated salts under the swapped background, while the other two actual families and the actual received squeezes are unchanged. Equality of the changed root feeds through all later payloads and transcript choices. The selected family need not be the last family. This discharges the surrounding-data gap recorded in round 146.

`built_family` in `AspisRRSalt147Public.lean` identifies the selected materialisation with the actual retained field. `attempt_replay_swap` applies A1's family replay swap, derives equality of roots, recomputes the selection plan from those roots and received answers, and preserves the selected openings. `other_built` and `other_attempt` in `AspisRRSalt147Other.lean` preserve every other attempt's full retained output, including dependent payloads and squeezes.

`retry_observation_congr` in `AspisRRSalt147Retry.lean` inducts on retry allowance. It retains each executed attempt's replay and its index, and the exact exit. Its per-attempt premise is discharged by the preceding concrete attempt theorems. `actual_call_replay_swap` and `actual_corrected_call_reply_swap` give the actual eight-attempt call results. The latter uses round 146's proved `reply_factorisation`; it assumes only the named structural `PublishFactors`, not invariance of a full-log callback.

The final M1' statement is `observed_corrected_call_reply_swap` (`AspisRRSalt147Observed.lean:92`). The preliminary retry theorem demanded the selected coordinate be absent from the selected attempt's opening plan even when that attempt was rejected or unexecuted. The final theorem removes that unnecessary demand. `actual_call_exit_swap` preserves the exit with no opening-exclusion premise. `observed_call_replay_swap` then uses a proof-only empty opening plan at an unpublished attempt, with equality to the original public replay proved at both actual exits. `PublishFactors` is still taken only for the original plan. Non-visibility is required only if the old actual exit is `accepted k`; exit equality makes the new exit the same. Exhaustion and terminal error still publish bottom. No acceptance, execution or success premise is added.

The theorem's two worlds are explicit: old oracle `installed D s v H`; new oracle `installed D s (update v coordinate r) (H ∘ leafSwap ...)`; the program in both is the existing corrected `call D`. It proves equality of their actual `reply` values for every background `H` under the listed structural/collision-branch conditions. It does not claim equality of the full internal ordered logs, whose selected derivation answer and leaf input change.

Round 144's `installed_two_world_law` is retained unchanged as the exact installed product/rekey law. The present `leafSwap` uses `selectedPayload`, which is obtained from the actual oracle-dependent prefix. Composing that selection with the lazy law, retaining the good-event indicator and the unrestricted campaign, is not proved here. Thus M1's actual deterministic reply equality is established; a claim that the complete corrected END good-view law is salt independent would still be unsupported. That is the M2/M4 probabilistic attachment, not an extra hypothesis of the reply theorem.

## M2: deterministic branches, precise stopping point

`AspisRRSalt147View.lean` defines `executedReply` from the existing actual corrected call and `afterCall` as evaluation of an arbitrary `post : Reply → Program Bytes State Input` after that reply. The adversary receives the reply and its own oracle answers. No seed tape or honest internal log is passed to `post`.

`readsThree` is an event on this submission's own read log. It includes all three inputs: the selected global derivation address, the actual old salted leaf address, and the actual replacement salted leaf address. It includes the replacement address even if that address was never used in the old honest tree.

`after_call_no_read_swap` derives equality of the entire submission view and output when none of those three inputs was read. It combines the new actual reply equality with the existing round-127 fixed-submission coupling and round-121 view invariance. `queried_or_actual_view_equal` removes that branch premise and states the disjunction for every `post`: either one of the three inputs occurs in the actual old submission log, or its complete view and submission agree in the two actual worlds. No proposition constrains an adversary's permitted queries or submitted bytes.

This is a deterministic one-call suffix result. It is not a salt-independent law after normalizing the good branch, and no such normalization is used. It has not been averaged over the actual seed/salt/oracle carrier, nor extended to all prior adversary observations or arbitrary call interleavings. In particular no mass bound on `readsThree`, no `salt_guess_mass <= Z * (24*n*262144) / 2^256`, and no good-submass bound on the corrected `orderedEnd` is claimed. The source of the remaining difficulty is the integrated stopped transport: the actual selected leaf payload is chosen by the honest oracle-dependent prefix, and the program after the call is selected by the actual reply. Round 144's fixed-selector law and round 117's fixed-window estimate alone do not discharge this attachment.

Stopped here, before M2's unnormalised law and quantitative queried-branch estimate. The next deliverable is that stopped law on the corrected experiment, with the two-world collision/entropy indicator retained, followed by its ask-read-only salt-guess mass. Neither the good-branch independence nor a probability inequality is added as a premise. No counterexample to that desired averaged statement is asserted.

## M3-M6 and inherited obligations

M3 remains open: one real-shaped D0 satisfying every current named premise jointly. Round 146's local public-factor example is reused but is not such a satisfier. The accepted round-108 visit-level satisfier covers its earlier premise list only.

Pinned-prover instance obligations still open: the private expander's noninterference; identification of the actual payload/transcript/scanner and acceptance inputs with the corrected interface; publication factorisation through the defined roots, received transcript and shown opening material; opening path/slot correctness and wire serialisation; every retry, rejection, terminal error and exhaustion branch; source seed/salt/entropy draws versus the product carrier; and corrected campaign instrumentation with the stage/cache/marker/inventory and nodeC terminal consumer. These are source/model attachment obligations, not cryptographic assumptions. There is no proof here that the pinned prover satisfies `PublishFactors`.

M4 remains open: full A2 one-call history/law pairing and A3 campaign induction. The actual deterministic reply component of A2 is now available. M5 remains open: `RR_end_R3` with every term and the complete END size table. M6 is not attempted because `RR_end_R3` does not exist; no cone list or format verdict is asserted.

The inherited ten-item list stays at the accepted earlier nodeC scope for items 1-3; corrected indexed ordered-campaign construction/replay for items 4-5 is open; item 6 is partial; item 7 covers the earlier premise list only; item 8's corrected quantitative attachment is open; items 9-10 are open.

## Per-honest-call accounting

The deterministic results introduce no probability term: their additional charged contribution is 0, at most one unit per call. The following accepted round-144/145 exclusion terms and exact comparisons are reused without recompilation. Each listed comparison was proved as `term(n) * 2^100 < n`. They do not estimate M2's good submass and do not form the requested complete END table. The values are independent of Q, hence identical at Q = 1 and Q = 2^40.

| Existing exclusion, units of 2^-100 | n = 1 total / per call | n = 1000 total / per call | n = 2^20 total / per call | Against the one-unit per-call line |
|---|---:|---:|---:|---|
| Doubled seed birthday | 6.131E-46 / 6.131E-46 | 7.006E-40 / 7.006E-43 | 7.704E-34 / 7.347E-40 | Proved < 1 at each listed count |
| Doubled salt birthday | 4.334E-34 / 4.334E-34 | 4.334E-28 / 4.334E-31 | 4.765E-22 / 4.544E-28 | Proved < 1 at each listed count |
| Entropy redraw exhaustion | 2^-3977 / 2^-3977 | 1000*2^-3977 / 2^-3977 | 1048576*2^-3977 / 2^-3977 | Proved < 1 at each listed count |

Exact terms: `2*4*n*(8*n-1)/(2^256-1)`, `2*choose(24*n*262144,2)/2^256`, and `8*n*(2/2^256)^16`. No new numerical terminal or salt-guess term is reported. No per-call comparison for the unbounded good submass is available.

## Reused source inspection

No Rust inspection was repeated. Reused round 146's seed-reader inventory at `c88da9f6fbd`, whose checked spend chain is `crates/aspis-wallet/src/spend.rs:93,107` → `crates/aspis-r1-cost-probe/src/publication_binding.rs:12,22` → `crates/aspis-r1-cost-probe/src/RealR1_publication.rs:139-145,116-125,104-108,51-61` → `crates/aspis-r1-cost-probe/src/prover.rs:916-926,949-966` → `prove_masked_attempt_timed_with_digest` (`:246-258`) → `prove_masked_with_attempt` (`:282-334`, salt setup `:321`) → `derive_private_salts` (`:411-422`, step `:417`) → `derive_private_salt_step` (`:1057-1059`) → `crates/aspis-prover/src/state_only_entropy.rs:791-808`, with the seed in the hash input at `:807`. The accepted inspection identified no additional spend-path seed reader. This is reused inspection evidence, not a new source finding or whole-program refinement.

## Hypotheses and validation

The exact public statements follow below. Their hypotheses are accounted for as follows.

- `coordinate_injective`, `coordinate_address`, `salts_update_same`, `salts_update_other`, `global_transcript` and `built_family` are algebraic/characteristic results. The `ne` in `salts_update_other` selects a different honest stage. `salts_injective` transfers vector injectivity. None assumes adversary behavior.
- `global_family` and `global_attempt` use injective attempt seeds to identify installed derivation entries. This is the event charged by the existing seed birthday term, not an uncharged sampler assumption.
- `other_trace_fixed`, `built_swap`, `other_built`, `other_attempt` and the swap results use old/new global salt injectivity, exactly the two salt-collision complements already charged in round 145. Their index inequalities are bounded coordinate types or selection of a different honest stage/attempt.
- `retry_observation_congr` is a generic induction lemma with per-attempt replay equalities; those premises are discharged inside the concrete call theorems. It is not used as an unproved attachment.
- The initial attempt/call replay versions require selected opening-plan exclusion. The final `observed_call_replay_swap` and `observed_corrected_call_reply_swap` require it only when the selected attempt is actually accepted. This is honest-output non-visibility, not an adversary restriction. `actual_call_exit_swap` has no such exclusion.
- Reply and view theorems take the lead-named `PublishFactors` structural premise unchanged from round 146. Its real instance remains open. `post` is arbitrary. The view theorem's no-read hypothesis is one event branch; `queried_or_actual_view_equal` is the unrestricted disjunction with that premise removed.

Nine final focused X20 module compiles exit 0. All new public theorems print axioms contained in `propext`, `Classical.choice`, `Quot.sound`. Sixteen attempts, including failed source versions and the intermediate successful view version, have short receipts in `RR-SALT-ROUND147-RECEIPTS.json`: target/source hash, source revision, attempt, exit, wall, peak RSS, swap, cgroup cap, axioms output, path-list hash and ordered relative LEAN_PATH. Each current source hash has an exit-0 entry. The lane overlay is first, the main RR overlay is second and read only, followed by X20 roots. Existing dependency objects are reused by reference. No unchanged compile or full regression was repeated.

Installed attempt 1 omitted the explicit empty-table fallback reduction; separation attempt 1 needed explicit coordinate arguments for injectivity. Built attempts 1-2 exhausted default elaboration heartbeats while projecting a concrete replay root. Built attempt 3 reached the kernel memory guard, peak RSS 7,169,968 KiB. It was replaced with an abstract `FamilyTrace` replay-root projection and a generic payload characteristic lemma, then instantiated; built attempt 4 exits 0 in 7.01 s at 4,486,644 KiB. No cap or Lean resource limit was raised. View attempt 1 had a missing input-type namespace; view attempt 2 passed; view attempt 3 follows the substantive change to the accepted-only opening condition. Every failed version is retained in git and its receipt.

All successful compiles peak at most 4,521,404 KiB. Swap is 0. Caps are MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Each launch checked the host HOLD condition and used one capped slot; no simultaneous task compile was started. The lane footprint is below 3 GB. Every started job has completed and no task background job remains. Mac free space was checked before every commit and merge operation.

landing check exits 0.

## Exact public statements

All declarations below are in `AspisRR.RoundSalt147`; namespace opens are those in their source modules. Their meanings and limitations are stated above. Proof bodies are omitted here; committed sources contain the proofs.

`AspisRRSalt147Installed.lean:22`

```lean
theorem coordinate_injective {n : Nat} :
    Function.Injective (fun x : Fin n × (Fin 8 × (Fin 3 × Fin 262144)) =>
      coordinate x.1 x.2.1 x.2.2.1 x.2.2.2)
```

`AspisRRSalt147Installed.lean:42`

```lean
theorem coordinate_address {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144) :
    derivAddress (inventoryData D) s (coordinate m k f i) =
      addrR D.P m.val (tapeOf s m.val) k.val f i
```

`AspisRRSalt147Installed.lean:60`

```lean
theorem global_family {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s) (v : Values n)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (pay : Nat → Bytes) (H : Bytes → State) :
    (eval (installed D s v H) (family D.P m.val (tapeOf s m.val) k.val f pay)).2 =
      installedTrace f pay (saltsAt v m k f) H
```

`AspisRRSalt147Attempt.lean:36`

```lean
theorem global_transcript {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v : Values n) (H : Bytes → State)
    (p : Program State State Unit) :
    eval (installed D s v H) (receivedTranscript p) = eval H (receivedTranscript p)
```

`AspisRRSalt147Attempt.lean:54`

```lean
theorem global_attempt {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s) (v : Values n)
    (m : Fin n) (k : Fin 8) (H : Bytes → State) :
    (eval (installed D s v H) (attempt D m.val (tapeOf s m.val) k.val)).2 =
      attemptAt D v m k H
```

`AspisRRSalt147Separation.lean:15`

```lean
theorem salts_update_same {n : Nat} (v : Values n) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (r : State) :
    saltsAt (Function.update v (coordinate m k f i) r) m k f =
      Function.update (saltsAt v m k f) i r
```

`AspisRRSalt147Separation.lean:33`

```lean
theorem salts_update_other {n : Nat} (v : Values n) (m m' : Fin n) (k k' : Fin 8)
    (f f' : Fin 3) (i : Fin 262144) (r : State)
    (ne : (m',k',f') ≠ (m,k,f)) :
    saltsAt (Function.update v (coordinate m k f i) r) m' k' f' = saltsAt v m' k' f'
```

`AspisRRSalt147Separation.lean:47`

```lean
theorem salts_injective {n : Nat} (v : Values n) (hv : Function.Injective v)
    (m : Fin n) (k : Fin 8) (f : Fin 3) : Function.Injective (saltsAt v m k f)
```

`AspisRRSalt147Separation.lean:79`

```lean
theorem other_trace_fixed {n : Nat} (v : Values n) (m m' : Fin n) (k k' : Fin 8)
    (f f' : Fin 3) (i : Fin 262144) (r : State)
    (oldDistinct : Function.Injective v)
    (newDistinct : Function.Injective (Function.update v (coordinate m k f i) r))
    (ne : (m',k',f') ≠ (m,k,f)) (pay targetPay : Nat → Bytes) (H : Bytes → State) :
    let a := familyLeaf f targetPay (saltsAt v m k f) i.val
    let b := familyLeaf f targetPay (Function.update (saltsAt v m k f) i r) i.val
    installedTrace f' pay (saltsAt v m' k' f') (H ∘ Equiv.swap a.address b.address) =
      installedTrace f' pay (saltsAt v m' k' f') H
```

`AspisRRSalt147Built.lean:54`

```lean
theorem built_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    let b := builtAt D v m k H
    let e := leafSwap D v m k f i r H
    let changed := installedTrace f (selectedPayload D v m k f H)
      (Function.update (saltsAt v m k f) i r) (H ∘ e)
    builtAt D (Function.update v (coordinate m k f i) r) m k (H ∘ e) =
      if f = 0 then ⟨changed,b.second,b.received,b.folded⟩
      else if f = 1 then ⟨b.first,changed,b.received,b.folded⟩
      else ⟨b.first,b.second,b.received,changed⟩
```

`AspisRRSalt147Public.lean:21`

```lean
theorem built_family {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (H : Bytes → State) :
    familyAt (builtAt D v m k H) f =
      installedTrace f (selectedPayload D v m k f H) (saltsAt v m k f) H
```

`AspisRRSalt147Public.lean:80`

```lean
theorem attempt_replay_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3)
    (i : Fin 262144) (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (unshown : ∀ j ∈ shown m.val k.val (rootsOf (builtAt D v m k H)) f, j ≠ i) :
    attemptReplay shown m.val k.val
      (attemptAt D (Function.update v (coordinate m k f i) r) m k
        (H ∘ leafSwap D v m k f i r H)) =
      attemptReplay shown m.val k.val (attemptAt D v m k H)
```

`AspisRRSalt147Other.lean:16`

```lean
theorem other_built {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m m' : Fin n) (k k' : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (ne : (m',k') ≠ (m,k)) :
    builtAt D (Function.update v (coordinate m k f i) r) m' k'
      (H ∘ leafSwap D v m k f i r H) = builtAt D v m' k' H
```

`AspisRRSalt147Other.lean:39`

```lean
theorem other_attempt {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m m' : Fin n) (k k' : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (ne : (m',k') ≠ (m,k)) :
    attemptAt D (Function.update v (coordinate m k f i) r) m' k'
      (H ∘ leafSwap D v m k f i r H) = attemptAt D v m' k' H
```

`AspisRRSalt147Retry.lean:25`

```lean
theorem retry_observation_congr (shown : ShowPlan) (m : Nat)
    (a b : Nat → Program Bytes State AttemptTrace) (H K : Bytes → State)
    (ha : ∀ j, j < 8 → attemptReplay shown m j (eval K (b j)).2 =
      attemptReplay shown m j (eval H (a j)).2) :
    ∀ r k, k+r < 8 → callObservation shown m (eval K (loop b k r)).2 =
      callObservation shown m (eval H (loop a k r)).2
```

`AspisRRSalt147Retry.lean:83`

```lean
theorem actual_call_replay_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (unshown : ∀ j ∈ shown m.val k.val (rootsOf (builtAt D v m k H)) f, j ≠ i) :
    publicCallReplay shown m.val
      (eval (installed D s (Function.update v (coordinate m k f i) r)
        (H ∘ leafSwap D v m k f i r H))
        (enrichedCall D m.val (tapeOf s m.val))).2 =
    publicCallReplay shown m.val
      (eval (installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2
```

`AspisRRSalt147Retry.lean:119`

```lean
theorem actual_corrected_call_reply_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (unshown : ∀ j ∈ shown m.val k.val (rootsOf (builtAt D v m k H)) f, j ≠ i) :
    reply D m.val (tapeOf s m.val)
      (eval (installed D s (Function.update v (coordinate m k f i) r)
        (H ∘ leafSwap D v m k f i r H)) (call D m.val (tapeOf s m.val))) =
    reply D m.val (tapeOf s m.val)
      (eval (installed D s v H) (call D m.val (tapeOf s m.val)))
```

`AspisRRSalt147Observed.lean:15`

```lean
theorem actual_call_exit_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    (eval (installed D s (Function.update v (coordinate m k f i) r)
      (H ∘ leafSwap D v m k f i r H)) (enrichedCall D m.val (tapeOf s m.val))).2.exit =
    (eval (installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2.exit
```

`AspisRRSalt147Observed.lean:55`

```lean
theorem observed_call_replay_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (unshown : (eval (installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2.exit =
      .accepted k.val →
      ∀ j ∈ shown m.val k.val (rootsOf (builtAt D v m k H)) f, j ≠ i) :
    publicCallReplay shown m.val
      (eval (installed D s (Function.update v (coordinate m k f i) r)
        (H ∘ leafSwap D v m k f i r H)) (enrichedCall D m.val (tapeOf s m.val))).2 =
    publicCallReplay shown m.val
      (eval (installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2
```

`AspisRRSalt147Observed.lean:92`

```lean
theorem observed_corrected_call_reply_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (unshown : (eval (installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2.exit =
      .accepted k.val →
      ∀ j ∈ shown m.val k.val (rootsOf (builtAt D v m k H)) f, j ≠ i) :
    reply D m.val (tapeOf s m.val)
      (eval (installed D s (Function.update v (coordinate m k f i) r)
        (H ∘ leafSwap D v m k f i r H)) (call D m.val (tapeOf s m.val))) =
    reply D m.val (tapeOf s m.val)
      (eval (installed D s v H) (call D m.val (tapeOf s m.val)))
```

`AspisRRSalt147View.lean:49`

```lean
theorem after_call_no_read_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (post : Reply → Program Bytes State Input)
    (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (unshown : (eval (installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2.exit =
      .accepted k.val →
      ∀ j ∈ shown m.val k.val (rootsOf (builtAt D v m k H)) f, j ≠ i)
    (unread : ¬ readsThree D s v m k f i r H (afterCall D s v m H post)) :
    afterCall D s v m H post =
      afterCall D s (Function.update v (coordinate m k f i) r) m
        (H ∘ leafSwap D v m k f i r H) post
```

`AspisRRSalt147View.lean:81`

```lean
theorem queried_or_actual_view_equal {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (post : Reply → Program Bytes State Input)
    (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (unshown : (eval (installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2.exit =
      .accepted k.val →
      ∀ j ∈ shown m.val k.val (rootsOf (builtAt D v m k H)) f, j ≠ i) :
    readsThree D s v m k f i r H (afterCall D s v m H post) ∨
      afterCall D s v m H post =
        afterCall D s (Function.update v (coordinate m k f i) r) m
          (H ∘ leafSwap D v m k f i r H) post
```

Status: target not yet established.
