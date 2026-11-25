# RR-SALT round 146

Proved an enriched ordered family, attempt and retry call with exact projection to round 145's ordered call, preserving its complete ordered read log and exit. Defined public replay from the actual roots, received squeezes and selected opening material, a structural `PublishFactors` obligation on `OrderedData.publish`, and a concrete public serialiser satisfying it on model example data. Proved factorisation of the existing reply, failures included. Derived public-family replay equality and serialised reply equality in an explicit stage context from A1's tree pairing and the unshown-opening condition. M1 is partial at the actual execution connection: the whole corrected call is not proved to transport to that context under the global installed salt swap. The good submass remains unbounded. M2, the full M3 D0 satisfier, M4, `RR_end_R3`, the complete END size table and M6 remain open. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model execution/publication interface toward obligations 14 and 13. These are model theorems, not source refinement or a composed security result.

## Accepted boundary and contract

Read `RR-SALT-ROUND145-RECORD.md` first; no round-146 record existed. Round 145 at `d46f1390d2c` is reused unchanged, including its ordered END accounting with doubled seed and salt collision charges and explicit entropy term. Its good submass is not estimated by this round. The specified RR-SALT reviews, RR-LEAN reviews 152-154 and 159-221, and the named mass, event, window, consumer and salt-inventory modules were read. Upstream was fetched and merged before compiling; the merge was already up to date. Authored files are new round-146 files only. No wallet key was created, removed or changed.

Owner ruling, 25 November 2026, relayed by the privacy lead:

> an honest spend the attacker observes counts as one unit of attacker work, alongside each submitted proof and each hash query. So this lane's per-honest-call terms are acceptable only if PROVED and at most one unit of 2^-100 per call: state each per-call term's size against that line. It is an accounting rule, not a credit; the target is unchanged.

## M1: retained execution, replay and structural factorisation

`AspisRRSalt146Family.lean:15` defines internal `FamilyTrace`: the received salt tape, payload function, and captured actual tree view. `family` executes the derivation reads immediately before the tree, as `orderedFamily` does. `family_projection` (`:45`) preserves the complete ordered history and root. `family_retains_actual` (`:88`) identifies the retained result with `installedTrace` under the installed family oracle. It proves the retained tree is the actual evaluation, without evaluating a concrete height-18 term.

`openingSlots` selects the leaf slot and bottom-up sibling-root slots in the retained postorder tree log. `Opening` retains the position, salted leaf input, label and siblings. `familyReplay` contains only the actual root and selected openings. The full salt tape and input log remain internal. This is a defined model extraction of opening material. Identification of these fields and their slot ordering with the pinned opening/wire implementation, including a complete authentication-path correctness theorem, remains an instance obligation. No pinned-wire equivalence is asserted.

`AspisRRSalt146Attempt.lean:12` retains all three families and the actually received squeeze transcript. `attemptCore` forms the verdict after these executions. `attempt_projection` (`:77`) is exact log-and-verdict projection to round 143's unchanged ordered attempt, including both early failure branches. `ShowPlan` selects positions using call/attempt indices and public roots/received answers, without a salt-tape or full-log argument. `attemptReplay` retains all three roots, the received answers and the selected openings.

`AspisRRSalt146Call.lean:13` retains each executed attempt with its attempt number, including rejected attempts. `loop` preserves the eight-attempt mechanism: only rejection retries; terminal error stops. `call_projection` (`:70`) projects the full enriched execution to round 145's existing `call`, with exactly the same ordered reads and exit. Public replay selects only the accepted attempt; failures give bottom. Rejected-attempt material is retained internally and is not included in that replay.

`AspisRRSalt146Factor.lean:14` defines `replayFromView` on the existing publication callback's domain. It recovers the enriched execution using the oracle reconstructed from that view's ordered log, then projects its public replay. This is a pure mathematical replay, not extra oracle work. `replay_from_view_actual` (`:33`) proves it equals the public data actually retained by the enriched execution. The recovery proof handles repeated reads through consistency of an evaluated oracle log.

The new structural premise is exactly (`:45`):

```lean
def PublishFactors {Private : Type} (D : OrderedData Private) (shown : ShowPlan) : Prop :=
  ∃ g : Nat → Option AttemptReplay → Input,
    ∀ m s v, D.publish m s v = g m (replayFromView D shown m s v)
```

It is factorisation through defined public data. It contains no invariance-under-swap clause, event-mass inequality, or restriction on adversary queries/submissions. The same `g` handles all seed tapes and full callback views. `publication_factorisation` (`:62`) transports it to the actually retained replay. The condition is added to the pinned-prover instance obligations; it is not assumed to follow from the old callback type.

Payload scope is explicit: `payloadReplay` (`:52`) factors formation through the separately supplied private input and the preceding roots/received squeeze answers. `payload_factorisation` (`:56`) is a definitional fact about the current executable type. It does not prove the pinned expander or payload code has that type's noninterference. In particular, it is not an independence theorem for arbitrary private data, nor a factorisation solely through public data when the payload uses the witness.

`AspisRRSalt146Reply.lean:15` defines `publicCallReplay`: an outer success/bottom indicator and the accepted attempt replay. Its inner option makes the interface total on malformed internal trace data; no trace-wellformedness premise is needed to state it. `serialiseCall` has no seed/log argument. `reply_factorisation` (`:26`) proves the old `reply` equals this serialisation on the actual enriched execution, under `PublishFactors`. Both failure exits still publish bottom. This equality is derived from publication factorisation and `call_projection`; it is not a new premise.

## The proved swap and its boundary

`family_replay_swap` (`AspisRRSalt146Replay.lean:41`) uses the accepted bounded tree pairing and leaf/derivation grammar facts behind A1. Its explicit hypotheses are old/new salt-vector injectivity and absence of the selected coordinate from the shown positions. Under the leaf-address swap, the root and every tree answer are unchanged; at each shown position the salt is unchanged. Thus the extracted leaf inputs, labels and siblings are unchanged. `installed_family_replay_swap` (`:69`) places that equality on the actual enriched family evaluation using `family_retains_actual`.

`serialised_context_reply_swap` (`AspisRRSalt146Context.lean:66`) then proves reply equality for every public serialiser `g`. `contextBuilt` inserts the changed family at any of the three positions, keeping the other two retained families and the received transcript as explicit surrounding data. Equality of the changed root gives equality of the selection plan. The accepted attempt may occur amid arbitrary retained prefix/suffix attempt data; selection of its replay preserves equality. No full-view callback invariance is assumed. The theorem is obtained from `family_replay_swap` and the defined replay/serialisation functions.

This is a stage-context theorem. It does not prove that two actual whole-call executions have exactly those surrounding data. The changed root can feed a later family payload or transcript plan, and the execution also contains earlier/later derivation reads and retry decisions. Transporting the global installed swap through those steps is still owed. No equality of the arbitrary complete internal logs is claimed. This is the precise stopping point inside M1, before an actual corrected-call reply swap. The one-call/campaign pairing obligations A2/A3 are not discharged by the context theorem.

## Concrete factor instance; full D0 remains open

`AspisRRSalt146Instance.lean:35` defines `exampleCore` and `:45` defines `exampleData`, parameterised by a fixed publication input `base`. The executable data has three height-18 families, root-dependent squeeze states, folded payloads formed from received data, an acceptance check on the received transcript, and the existing eight-attempt interface. `exampleShown` selects two positions per family. `exampleG` is the concrete public function updating the stored bytes to `replayBytes`, which serialises the retained public roots, transcript and opening material. It has no seed or full-log argument.

`example_publish_factors` (`:65`) proves `PublishFactors` with exactly `exampleG base`, for all callback views and seeds. `example_reply_factorisation` (`AspisRRSalt146Reply.lean:42`) instantiates the actual reply interface. These are local structural-instance results. They do not provide M3's single real-shaped D0 satisfying every named consumer, inventory, stage, cache, acceptance/refinement and terminal premise. The example's payload widths, two-opening plan and byte encoding are not identified with the pinned prover. No accepted terminal forgery, positive terminal mass, or complete D0 satisfier is claimed.

## Remaining work in order

M1 remainder: transport the global installed swap through the actual enriched ordered attempt and retry call, rather than holding the stage's surrounding data fixed. Derive the corresponding actual reply swap using `reply_factorisation` and the compiled context result. Establish the opening extraction's full path correctness when attaching the pinned shown-opening implementation.

M2 is not delivered. Neither the no-read branch's salt-independent adversary-view law on the corrected END nor the queried branch's ask-read salt-guess bound is proved here. Round 144's two-world law and round 117's fixed-window estimate are reused evidence only; they do not by themselves bound the current good submass. No normalized good-branch independence is asserted. No proposition forbids the adversary from reading any of the three inputs.

M3 remains open: one joint D0 satisfying the entire current premise list. The local factor instance above is not that joint satisfier. Pinned-prover instance obligations still include: private expander noninterference; correspondence of the actual transcript plan and acceptance/scanner inputs; payload dependence through the stated private/public inputs; publication factorisation through roots, received transcript and shown openings; opening/path/wire serialisation; every retry/abort/error path; correspondence of salt/seed and entropy draws with the product carrier; and corrected campaign instrumentation, indexed cache/stage/marker/inventory attachment and terminal consumer. These are source/model attachment obligations, not cryptographic assumptions.

M4 remains open: A2 for one actual corrected call and A3 by campaign induction. M5 remains open: `RR_end_R3` and its complete END size table. M6 is not attempted because `RR_end_R3` does not exist. There is no end-theorem cone list or format verdict.

The inherited ten-item list stays at its accepted earlier nodeC scope for items 1-3; items 4-5 do not yet have the corrected indexed ordered-campaign replay; item 6 is partial; item 7 covers the earlier premise list only; item 8 has earlier pointwise terminal inclusion with its corrected quantitative attachment open; items 9-10 remain open.

## Per-honest-call accounting carried forward

No new probability term is introduced by the deterministic replay theorems. Round 145's attached exclusion terms are unchanged. The following are the already proved round-144 pointwise comparisons `term(n)*2^100 < n`, reused without recompilation; they are not the missing full END table. Entries are upward-rounded values already recorded in rounds 144-145, independent of Q and therefore the same at Q = 1 and Q = 2^40.

| Exclusion term, units of 2^-100 | n = 1 total / per call | n = 1000 total / per call | n = 2^20 total / per call | Per-call one-unit comparison |
|---|---:|---:|---:|---|
| Doubled seed birthday | 6.131E-46 / 6.131E-46 | 7.006E-40 / 7.006E-43 | 7.704E-34 / 7.347E-40 | Proved < 1 at each listed count |
| Doubled salt birthday | 4.334E-34 / 4.334E-34 | 4.334E-28 / 4.334E-31 | 4.765E-22 / 4.544E-28 | Proved < 1 at each listed count |
| Entropy redraw exhaustion | 2^-3977 / 2^-3977 | 1000*2^-3977 / 2^-3977 | 1048576*2^-3977 / 2^-3977 | Proved < 1 at each listed count |

The exact terms remain `2*4*n*(8*n-1)/(2^256-1)`, `2*choose(24*n*262144,2)/2^256`, and `8*n*(2/2^256)^16`. No entry or per-call comparison is available for the unbounded good submass.

## Pinned seed-reader inspection

At `c88da9f6fbd`, the checked call chain is `crates/aspis-wallet/src/spend.rs:93,107` → `crates/aspis-r1-cost-probe/src/publication_binding.rs:12,22` → `crates/aspis-r1-cost-probe/src/RealR1_publication.rs:139-145,116-125,104-108,51-61` → `crates/aspis-r1-cost-probe/src/prover.rs:916-926,949-966` → `prove_masked_attempt_timed_with_digest` (`:246-258`) → `prove_masked_with_attempt` (`:282-334`, salt setup at `:321`) → `derive_private_salts` (`:411-422`, step at `:417`) → `derive_private_salt_step` (`:1057-1059`) → `crates/aspis-prover/src/state_only_entropy.rs:791-808`. The seed is used in the salt-hash input at `:807`. The pin-wide seed-name scan over crates/programs again returns only the entropy module; the salt-method call-site scan in the wallet and R1 crate returns `prover.rs:1058`, the method on that chain. No additional spend-path seed reader was identified. This is source inspection only, not whole-program refinement. No exposure finding is claimed.

## Hypotheses and validation

Every new public theorem is a model theorem. `family_projection`, `family_retains_actual`, `attempt_projection`, `call_projection`, `replay_from_view_actual`, `payload_factorisation`, `example_publish_factors` and `example_reply_factorisation` have no proposition premises. Their executable/data arguments are universally quantified. The last example theorem uses its proved factor instance internally.

`family_replay_swap`, `installed_family_replay_swap` and `serialised_context_reply_swap` have the two salt-vector injectivity premises and the honest shown-position exclusion. The injectivity conditions are exactly the two-world collision branches paid in round 145, not assumed properties of sampled salts in an END probability theorem. The shown-position exclusion identifies an unshown honest coordinate and does not restrict attacker inputs. Context data, prefix/suffix attempt lists and `g` are universally quantified data; `g` consumes only the defined public replay.

`publication_factorisation` and `reply_factorisation` take only the named `PublishFactors` structural premise. Its justification is the lead's explicit M1 requirement; its real instance is open and its local model instance is proved. Payload factorisation is only the executable-interface identity described above. No field carries a probability or swap conclusion.

Eight final focused X20 module compiles exit 0. All public theorems have axioms output contained in `propext`, `Classical.choice`, `Quot.sound`. All twenty attempts, including failed source revisions, are recorded in `RR-SALT-ROUND146-RECEIPTS.json` with module/source hash, source revision, attempt, exit, wall, peak RSS, swap, cap, axioms output, path-list hash and ordered relative LEAN_PATH. The committed path list puts this lane's fresh overlay first, the main RR read-only overlay second, followed by the X20 roots. Earlier dependency objects were reused by reference.

Family attempts 1-3 failed on deep recursion while comparing the concrete projection. They were replaced by abstract tree projection lemmas and a named view projection; no limit was raised. Instance attempt 3's concrete execution equality similarly became a generic publisher-erasure lemma. Context attempt 1 exhausted the default heartbeats elaborating the concrete reply expression (38.25 s); it was replaced by a named context reply and generic context congruence, then passed in 4.61 s. Other failures were local syntax/name/proof errors corrected in distinct source revisions. No attempt hit the memory cap. Successful peak RSS is at most 4,455,556 KiB; swap is 0; caps are MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. No unchanged module or manifest replay was run. Every started job has finished; no task background job remains. Disk free space was checked before every commit and the upstream merge operation.

landing check exits 0.

## Exact public theorem statements

All names below are in `AspisRR.RoundSalt146`; source namespace opens are those in the cited module. The definitions and scope limitations above are part of this record.

`AspisRRSalt146Family.lean:45`

```lean
theorem family_projection (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (f : Fin 3) (pay : Nat → Bytes) (H : Bytes → State) :
    projectFamilyView (eval H (family P m s k f pay)) =
      eval H (orderedFamily P m s k f pay)
```

`AspisRRSalt146Family.lean:88`

```lean
theorem family_retains_actual (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (f : Fin 3) (pay : Nat → Bytes) (H : Bytes → State)
    (salts : Fin 262144 → State) :
    (eval (complete (Round102.install (addrR P m s k f) salts emptyTable) H)
      (family P m s k f pay)).2 = installedTrace f pay salts H
```

`AspisRRSalt146Attempt.lean:77`

```lean
theorem attempt_projection {Private : Type} (D : OrderedData Private)
    (m : Nat) (s : CallSeeds) (k : Nat) (H : Bytes → State) :
    projectAttemptView (eval H (attempt D m s k)) =
      eval H (orderedAttempt D.P D.privateInput D.early D.accept D.pay D.transcript m s k)
```

`AspisRRSalt146Call.lean:70`

```lean
theorem call_projection {Private : Type} (D : OrderedData Private)
    (m : Nat) (s : CallSeeds) (H : Bytes → State) :
    projectCallView (eval H (enrichedCall D m s)) = eval H (call D m s)
```

`AspisRRSalt146Replay.lean:41`

```lean
theorem family_replay_swap (f : Fin 3) (pay : Nat → Bytes)
    (salts : Fin 262144 → State) (selected : Fin 262144) (replacement : State)
    (shown : List (Fin 262144)) (unshown : ∀ i ∈ shown, i ≠ selected)
    (oldDistinct : Function.Injective salts)
    (newDistinct : Function.Injective (Function.update salts selected replacement))
    (H : Bytes → State) :
    let fresh := Function.update salts selected replacement
    let e := Equiv.swap (familyLeaf f pay salts selected.val).address
      (familyLeaf f pay fresh selected.val).address
    familyReplay f shown (installedTrace f pay fresh (H ∘ e)) =
      familyReplay f shown (installedTrace f pay salts H)
```

`AspisRRSalt146Replay.lean:69`

```lean
theorem installed_family_replay_swap (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (f : Fin 3) (pay : Nat → Bytes) (salts : Fin 262144 → State)
    (selected : Fin 262144) (replacement : State)
    (shown : List (Fin 262144)) (unshown : ∀ i ∈ shown, i ≠ selected)
    (oldDistinct : Function.Injective salts)
    (newDistinct : Function.Injective (Function.update salts selected replacement))
    (H : Bytes → State) :
    let fresh := Function.update salts selected replacement
    let e := Equiv.swap (familyLeaf f pay salts selected.val).address
      (familyLeaf f pay fresh selected.val).address
    familyReplay f shown ((eval
      (complete (Round102.install (addrR P m s k f) fresh emptyTable) (H ∘ e))
      (family P m s k f pay)).2) =
    familyReplay f shown ((eval
      (complete (Round102.install (addrR P m s k f) salts emptyTable) H)
      (family P m s k f pay)).2)
```

`AspisRRSalt146Factor.lean:33`

```lean
theorem replay_from_view_actual {Private : Type} (D : OrderedData Private) (shown : ShowPlan)
    (m : Nat) (s : CallSeeds) (H : Bytes → State) :
    replayFromView D shown m s (eval H (call D m s)) =
      publicReplay shown m (eval H (enrichedCall D m s)).2
```

`AspisRRSalt146Factor.lean:56`

```lean
theorem payload_factorisation {Private : Type} (D : OrderedData Private)
    (m k f : Nat) (receivedPrefix : List State) :
    D.pay m k (D.privateInput m k) f receivedPrefix = payloadReplay D m k f receivedPrefix := rfl

/-- Conditional factorisation of the executed publication, on its original
callback domain. The structural premise is an instance obligation. -/
theorem publication_factorisation {Private : Type} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown) :
    ∃ g : Nat → Option AttemptReplay → Input, ∀ m s H,
      D.publish m s (eval H (call D m s)) =
        g m (publicReplay shown m (eval H (enrichedCall D m s)).2)
```

`AspisRRSalt146Instance.lean:65`

```lean
theorem example_publish_factors (base : Input) : PublishFactors (exampleData base) exampleShown
```

`AspisRRSalt146Reply.lean:26`

```lean
theorem reply_factorisation {Private : Type} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown) :
    ∃ g : Nat → Option AttemptReplay → Input, ∀ m s H,
      reply D m s (eval H (call D m s)) =
      serialiseCall g m (publicCallReplay shown m (eval H (enrichedCall D m s)).2)
```

`AspisRRSalt146Reply.lean:42`

```lean
theorem example_reply_factorisation (base : Input) :
    ∃ g : Nat → Option AttemptReplay → Input, ∀ m s H,
      reply (exampleData base) m s (eval H (call (exampleData base) m s)) =
      serialiseCall g m (publicCallReplay exampleShown m
        (eval H (enrichedCall (exampleData base) m s)).2)
```

`AspisRRSalt146Context.lean:66`

```lean
theorem serialised_context_reply_swap (f : Fin 3) (a b : FamilyTrace)
    (cs : List State) (shown : ShowPlan) (m k : Nat)
    (before after : List (Nat × AttemptTrace))
    (g : Nat → Option AttemptReplay → Input)
    (pay : Nat → Bytes) (salts : Fin 262144 → State)
    (selected : Fin 262144) (replacement : State) (H : Bytes → State)
    (unshown : ∀ i ∈ shown m k
      (contextRoots f a b cs (installedTrace f pay salts H)) f, i ≠ selected)
    (oldDistinct : Function.Injective salts)
    (newDistinct : Function.Injective (Function.update salts selected replacement)) :
    let fresh := Function.update salts selected replacement
    let e := Equiv.swap (familyLeaf f pay salts selected.val).address
      (familyLeaf f pay fresh selected.val).address
    contextReply g shown m f a b cs k before after (installedTrace f pay fresh (H ∘ e)) =
      contextReply g shown m f a b cs k before after (installedTrace f pay salts H)
```

Status: target not yet established.
