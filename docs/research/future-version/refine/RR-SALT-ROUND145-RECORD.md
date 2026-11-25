# RR-SALT round 145

Proved L1 at the model execution/accounting scope: the empty-table corrected ordered END event is bounded by its unnormalised installed good submass plus the doubled seed birthday, doubled salt birthday and entropy-exhaustion terms, all explicit. Defined the ordered campaign and its nodeC terminal check using round 143's corrected call. No good-branch probability or seed-injectivity premise remains in the final accounting inequality. The good submass is not bounded. Stopped at L2, before public-reply replay factorisation. X2, D0, A2, A3, `RR_end_R3`, the complete END size table and the end-theorem format check remain open. Out of scope: the real program; any bit figure.

Obligation note: this advances RR obligation 15's model experiment transport toward obligations 14 and 13. It is not a source refinement, an estimate of the remaining terminal mass, or a composed security theorem.

## Accepted evidence and accounting contract

Read `RR-SALT-ROUND144-RECORD.md` first; no round-145 record existed. Round 144 at `0c1cf7b6afd` remains accepted as partial. Its installed-family history, A1, installed two-world law, doubled collision charges, entropy union and per-call size proofs were reused without recompilation. The requested RR-SALT reviews, RR-LEAN reviews 152-154 and 159-221, and the named mass, event, window, consumer and inventory modules were read. Upstream was merged before the new compiles. Authored changes are new round-145 files only. No wallet key was created, removed or changed.

Owner ruling, 25 November 2026, relayed by the privacy lead:

> an honest spend the attacker observes counts as one unit of attacker work, alongside each submitted proof and each hash query. So this lane's per-honest-call terms are acceptable only if PROVED and at most one unit of 2^-100 per call: state each per-call term's size against that line. It is an accounting rule, not a credit; the target is unchanged.

## L1: the corrected program and its accounting attachment

`AspisRRSalt145End.lean:18` defines `OrderedData`. It contains executable data only: public derivation data, a per-call public input, private inputs, early and final verdict functions, payload and adaptive squeeze plans, and a publication callback. No probability, factorisation, invariance or desired conclusion is a field.

`call` uses round 143's `orderedCall` unchanged. `reply` publishes bottom on exhaustion and on terminal error; on acceptance it uses the publication callback. `campaign` recurses over the existing `CampN`: arbitrary adversary reads, arbitrary answer/reply-dependent continuations, all honest calls, and the final arbitrary submission program. Each call is captured in its original order. The continuation receives only the reply. The internal reads, including rejected attempts, remain in the common oracle log. A failed call still advances the call index and records the public statement. `orderedEnd` then executes the nodeC terminal verifier on the same oracle. There is no equality with the earlier batched `genR3`.

This program has not installed indexed private events. Its publication callback still has the full internal call view and seeds as arguments. Those are open interfaces, not facts about the pinned publication. In particular, defining this END program does not transfer the older indexed consumer, inventory or terminal-arm theorem to it. `inventoryData` is solely an adapter supplying `D.P` to the existing derivation-address inventory; its other fields are unused by that inventory and do not execute an older campaign.

Write `N(n) = 24*n*262144`. The three extra terms of the final theorem are exactly

- `2 * 4*n*(8*n-1) / (2^256-1)`;
- `2 * choose(N(n),2) / 2^256`;
- `8*n*(2/2^256)^16`.

The first two each include the factor two. No independence conditional on a collision-free branch is asserted, and no division by that branch's mass occurs.

`installed_exclusion` (`AspisRRSalt145End.lean:77`) lifts round 144's product-coin exclusion to the full installed lazy execution. It holds for every adaptive program, even when that program depends on the entropy coins. Lazy execution has total mass one; its reads do not alter the marginal coin exclusion.

`ordered_end_presampling` (`AspisRRSalt145Attach.lean:29`) gives the exact complete-view score law on this corrected END for injective seeds. This is the same distinct-address pre-sampling theorem applied to the new execution, not a claim that equal output permits read reordering.

`original_le_installed_union` (`AspisRRSalt145Attach.lean:41`) removes seed injectivity from the inequality: on injective seeds, pre-sample exactly; on noninjective seeds, the union's exclusion indicator is one and dominates the original event. The replacement and entropy draws are retained in the common product carrier.

`original_good_bound` (`AspisRRSalt145Attach.lean:86`) splits that union into the unnormalised `E AND NOT excluded` score and the exclusion. The three explicit charges bound the latter. This is valid for arbitrary programs and arbitrary complete-view events; no mass target is assumed.

`ordered_end_terms` (`AspisRRSalt145Attach.lean:118`) instantiates that inequality on `orderedEnd`, for every `OrderedData`, `CampN`, decoder and complete-run event `E`. Thus the charges now occur on the same ordered END as the remaining event submass. It finishes the collision/entropy accounting attachment in K2; it does not bound that submass or identify it with a previously proved terminal target.

Entropy scope: the bounded event is the named product-carrier redraw-exhaustion event of round 143. The generic transport permits entropy-dependent execution. The displayed `orderedEnd` instance does not itself implement OS draws, public-nonce failure or a concrete entropy-error mapping. No equality of those source errors with this model event is asserted. That source instance remains open. Paying this term does not discharge it.

## Per-honest-call contributions against the one-unit line

The terms just attached are exactly round 144's `seedTwo`, `saltTwo` and `entropyTerm`. Its `charged_terms_one`, `charged_terms_thousand` and `charged_terms_million` are reused exact rational proofs, each separately proving `term(n)*2^100 < n`. Consequently each of these per-call contributions is strictly less than the contract's one unit at every listed call count. These are the new exclusions only; they are not the full END bound or the L5 table. They are independent of the query budget, so their entries are unchanged at `Q = 1` and `Q = 2^40`.

| Term, in units of `2^-100` | n = 1 total / per call | n = 1000 total / per call | n = 2^20 total / per call | Per-call contract comparison |
|---|---:|---:|---:|---|
| Doubled seed birthday | 6.131E-46 / 6.131E-46 | 7.006E-40 / 7.006E-43 | 7.704E-34 / 7.347E-40 | Proved `< 1` at each count |
| Doubled salt birthday | 4.334E-34 / 4.334E-34 | 4.334E-28 / 4.334E-31 | 4.765E-22 / 4.544E-28 | Proved `< 1` at each count |
| Entropy redraw exhaustion | `2^-3977` / `2^-3977` | `1000*2^-3977` / `2^-3977` | `1048576*2^-3977` / `2^-3977` | Proved `< 1` at each count |

The decimal bounds are the upward-rounded entries already recorded in round 144. No new size compile was needed. No claim is made for the still-unbounded good submass, or for all call counts from these three pointwise numerical proofs.

## L2 stopping point and remaining deliverables

Stopped before X2. `OrderedData.publish` currently takes the whole internal call view. A public-replay factorisation is not implied by this type. Round 127's compiled `public_callback_distinguishes` and `finC_distinguishes_logs` already establish the obstruction for the earlier arbitrary callback; their work was not repeated. No salt-independent-callback premise or restriction on adversary queries/submissions was added.

The next concrete deliverable is an enriched ordered-attempt output retaining its actual roots, received squeeze transcript and shown opening material, together with the public replay/serialization function and projection back to the existing call. X2 must prove reply factorisation through that public data, prove payload factorisation where needed, then derive swap-invariance. Merely requiring an arbitrary full-log callback to be invariant would leave the requested work assumed.

L3 is not delivered: there is no D0 satisfying every structural premise for this corrected interface. Its pinned-prover instance must meet the named private/received-transcript acceptance-input form, `ChalSeparatedReal` or its adaptive-plan counterpart, reply public-replay factorisation, payload factorisation, and the indexed campaign's cache, stage, marker and inventory requirements jointly. Correspondence of retries/aborts, entropy draws and terminal errors to the product carrier is also open. These are instance/refinement obligations, not cryptographic assumptions.

L4 is not delivered: A1 remains accepted at its family-stage scope, while A2's one-call swap and A3's campaign induction remain open. L5 is not delivered: no `RR_end_R3` is defined and no complete END size table exists. L6 is not attempted before that theorem exists. In particular, this round gives no end-cone format verdict.

The inherited ten-item list remains as in round 144: items 1-3 cover their earlier nodeC visit scope; items 4-5 now additionally have the new plain ordered program but no corrected indexed instrumentation/replay theorem; item 6 remains partial; item 7 covers the earlier premise list only; item 8 has earlier pointwise inclusion but no corrected quantitative terminal attachment; items 9-10 remain open.

## Pinned seed-reader check

At `c88da9f6fbd`, the checked call chain is `crates/aspis-wallet/src/spend.rs:93,107` → `crates/aspis-r1-cost-probe/src/publication_binding.rs:12,22` → `RealR1_publication.rs:139-145,116-125,104-108,51-61` → `prover.rs:916-926,949-966` → `prove_masked_attempt_timed_with_digest` (`prover.rs:246-258`) → `prove_masked_with_attempt` (`:282-334`, salt setup at `:321`) → `derive_private_salts` (`:411-422`, step call at `:417`) → `derive_private_salt_step` (`:1057-1059`) → `crates/aspis-prover/src/state_only_entropy.rs:791-808`. On that chain the seed enters the salt-hash input at `:807`. The pin-wide seed-name scan over `crates` and `programs` returns only the entropy module; the publication-chain call-site scan adds no other seed reader. This agrees with the accepted round-144 inventory. It is source inspection, not a new refinement of the whole call graph or the real program. No exposure finding was identified.

## Hypotheses and validation

Every theorem is a model theorem. `ordered_end_presampling` alone has a proposition premise: `Function.Injective seeds`, exactly the distinct-address pre-sampling condition. It is discharged by an explicit collision case split in the later inequalities. `installed_exclusion`, `original_le_installed_union`, `original_good_bound` and `ordered_end_terms` have no proposition premises. Their executable data and event arguments are universally quantified. The selected coordinate `i` designates the resampled coordinate; it does not constrain any submission or query. The finite-carrier instances express the mathematical means; the nonzero seed carrier is the unchanged `NZ` with cardinality `2^256-1`. No field carries a theorem conclusion.

Two final focused X20 module compiles exit 0. Every public theorem has an axioms audit containing only `propext`, `Classical.choice` and `Quot.sound`. All seven attempts have short receipts in `RR-SALT-ROUND145-RECEIPTS.json`, including failed source revisions. End attempts 1-3 were elaboration failures aligning the two decidable presentations of the same indicator; explicit case analysis replaced them. Attach attempts 1-2 were local proof failures (a monotonicity lemma specialised to the empty table, then a missing nonnegativity case); they were replaced with table-generic monotonicity and an explicit event split. No attempt hit the memory cap, no limit was raised, and no unchanged source was recompiled. Peak RSS of successful jobs is at most 4,454,364 KiB, swap 0, with MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0.

The ordered `LEAN_PATH` is recorded in the committed path-list file and every receipt, lane overlay first and main RR overlay second, followed by the X20 roots. Unchanged dependency objects were reused by reference. No package or manifest replay was run. Every started compile has finished and no task background job remains. Disk free space was checked before every commit, including the upstream merge.

Landing check pending.

## Exact public theorem statements

All names below are in `AspisRR.RoundSalt145`; namespace opens are those of their source modules. Definitions and all executable parameters are as described above. The generic private helper `reorder` only commutes finite means; it has no proposition premises.

`AspisRRSalt145End.lean:81`

```lean
theorem installed_exclusion {O : Type} {n : Nat} (D : R3Data)
    (p : (Fin (8*n) → NZ) → EntropyCoins n → Program Bytes State O)
    (i : Fin (Fintype.card (DerivIndex n))) :
    installedMean D p (fun s v r c _ => ind (excluded s v i r c)) ≤
      2 * (((4*n*(8*n-1) : Nat) : ℚ) / ((2:ℚ)^256-1)) +
      2 * (((24*n*262144).choose 2 : ℚ) / (2:ℚ)^256) +
      (8*n : Nat) * (2/(2:ℚ)^256)^16
```

`AspisRRSalt145Attach.lean:29`

```lean
theorem ordered_end_presampling {Private : Type} {n : Nat} (D : OrderedData Private)
    (seeds : Fin (8*n) → NZ) (C : CampN n) (dec : LiteralByteProtocol.Decoder)
    (distinct : Function.Injective seeds) (score : Run → ℚ) :
    lazyMean (orderedEnd D seeds C dec) emptyTable score =
      mean (fun values => lazyMean (orderedEnd D seeds C dec)
        (Round102.install (derivAddress (inventoryData D) seeds) values emptyTable) score)
```

`AspisRRSalt145Attach.lean:41`

```lean
theorem original_le_installed_union {O : Type} {n : Nat} (D : R3Data)
    (p : (Fin (8*n) → NZ) → EntropyCoins n → Program Bytes State O)
    (i : Fin (Fintype.card (DerivIndex n)))
    (E : (Fin (8*n) → NZ) → EntropyCoins n → View Bytes State O → Prop) :
    mean (fun s => mean (fun c => lazyMean (p s c) emptyTable (fun z => ind (E s c z)))) ≤
      installedMean D p (fun s v r c z => ind (E s c z ∨ excluded s v i r c))
```

`AspisRRSalt145Attach.lean:86`

```lean
theorem original_good_bound {O : Type} {n : Nat} (D : R3Data)
    (p : (Fin (8*n) → NZ) → EntropyCoins n → Program Bytes State O)
    (i : Fin (Fintype.card (DerivIndex n)))
    (E : (Fin (8*n) → NZ) → EntropyCoins n → View Bytes State O → Prop) :
    mean (fun s => mean (fun c => lazyMean (p s c) emptyTable (fun z => ind (E s c z)))) ≤
      installedMean D p (fun s v r c z => ind (E s c z ∧ ¬ excluded s v i r c)) +
      2 * (((4*n*(8*n-1) : Nat) : ℚ) / ((2:ℚ)^256-1)) +
      2 * (((24*n*262144).choose 2 : ℚ) / (2:ℚ)^256) +
      (8*n : Nat) * (2/(2:ℚ)^256)^16
```

`AspisRRSalt145Attach.lean:118`

```lean
theorem ordered_end_terms {Private : Type} {n : Nat} (D : OrderedData Private)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder)
    (i : Fin (Fintype.card (DerivIndex n))) (E : Run → Prop) :
    mean (fun s : Fin (8*n) → NZ => lazyMean (orderedEnd D s C dec) emptyTable
      (fun z => ind (E z))) ≤
      installedMean (inventoryData D) (fun s _ => orderedEnd D s C dec)
        (fun s v r c z => ind (E z ∧ ¬ excluded s v i r c)) +
      2 * (((4*n*(8*n-1) : Nat) : ℚ) / ((2:ℚ)^256-1)) +
      2 * (((24*n*262144).choose 2 : ℚ) / (2:ℚ)^256) +
      (8*n : Nat) * (2/(2:ℚ)^256)^16
```

Status: target not yet established.
