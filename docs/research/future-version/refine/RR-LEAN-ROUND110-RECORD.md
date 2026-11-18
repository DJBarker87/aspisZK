# Round 110 — prefix-restricted overlap and chosen-chain coverage

Status: target not yet established.

The requested deterministic deliverable is established in the conditional
AUTHORED operational model. `Round110.earliest_chosen_coverage` removes the
wrong-block alternative: the actual prefix-only selector's block equals d,
its root equals the candidate's committed root at the SELECTED kind, all 22
positions are Available', and rawChoice is contained in the selected owner's
opened set. Its terminal inventory is equal to its prefix inventory, and the
opened-set cap is 264*k. No chain receipt, selection, block agreement, root
agreement, inventory equality or coverage premise is added.

This is not an emitted-source refinement, a composed security theorem, an
E_i inclusion, a campaign mass bound or source attachment at the client pin.
The chosen tree kind is not asserted equal to the originally quantified kind.
The paid-family count remains Q_H+Q_S+1. No Q_H+1 or epsilonCoverage conclusion
is inferred from that count.

## Inputs and authorized changes

Read /Users/dominic/ZK/AGENTS.md completely (including security sections1–8),
Round55's complete thirteen obligations, and the Round109 lead review in
RR-LEAN-ROUND21.md:7571. Initial git fetch and merge exited0, fast-forwarding
67f2bac5352 to 0312bca0d5c before source changes. Branch
aspis/rr-lean-20261116. Client pin remains
aee17fea8c4c1a015fe04de70cef1a283be2519e.

Seven new Lean files only; no old model definition, event, Rust, emitted Lean,
Aeneas/library, key or wallet changed. The expressly requested master-record
append is the sole existing-file change. No emission is imported anew or read
for this local model proof; emitted-source digest verification is inapplicable.

## Premise removal and prefix boundary

Before: Round103.chain_overlap requires sa/sb for every n<7.
After: Round110.chain_overlap_prefix keeps the same consistency, budget,
existing Coll exclusion, frame/non-advance, absorb-read, offset<8 and equal
squeeze-input premises and the SAME conclusion a=b ∧ i=j. sa ranges over n<i;
sb ranges over n<j. The descent invariant is m<=i and n<=j. No future advance
is used, including at d=0. The old theorem remains unchanged.

Before: Round107.earliest_chosen_coverage_residual selects with Round105.selector
and concludes chosen.block != d OR chosen-chain coverage.
After: Round110.earliest_chosen_coverage uses a NEW selector with Eligible'
and concludes chosen.block = d AND Eligible' AND the full coverage conjunction.
All accepted-game premises and their quantifiers are retained. The selector
change is the express Round108/109 lead instruction, not a change to a protocol
model or event. The old selector and residual remain unchanged.

Eligible' is exactly Round105.Eligible plus PrefixChain. PrefixChain contains
only a non-advance frame, a logged absorb-answer pair, logged advance-answer
pairs for n<d, and equality of the cut address to the last squeeze input.
It has no oracle/current-answer/future-suffix parameter or coverage field.
The state sequence is an existential witness checked solely against prefix
pairs. prefixChain_states derives its equality with chainState for ANY oracle
consistent with those pairs. prefixChain_unique applies chain_overlap_prefix
inside the containing clean log and proves equality of offsets.

The accepted prefix receipt is derived, never hypothesized by the final
coverage theorem. recorded_prefix supplies producers through phase64+d;
recorded_le restricts that inventory. Accepted parser alignment at row31
supplies framed(slice p.wire 8007 2048), and parsedSummed_length supplies the
2048-byte width. The resulting Round84.opening frame is non-advance.
Only the four-byte equality le32 2048 = lengthBytes 2048 is kernel-reduced;
no concrete oracle recurrence is reduced. Candidate replay then transports
the receipt to its actual chronological cut, including cached definitions.

Round105 prefixProgram/prefixProgram_eval are reused without changing the
stop point or revealing any current answer. The new selectProgram_eval
identifies the selected result with the stopped strict-prefix data at j.
Round104.indexedPrefixDisintegration and trace_indexed_law are reused as
unchanged interpreter identities for arbitrary Programs/scores; selectProgram
is a Program in that same interface. They add no new independence assumption.
No probability specialization or campaign sum is asserted in this round.

Round105's earliest attachment and Round106's chosen-owner inventory are
re-established for Eligible'. Round107's all-kind cut decoder is reused at the
now PROVED matching block, and selected_prior supplies all22 coverage for the
actual selected owner/kind. PrefixChain uniqueness discharges the only
wrong-block branch. No needed prefix fact remains unavailable.

## Hypotheses and their justification

All new results are model/local interpreter lemmas, not source refinements.
Full theorem statements and file:line references appear below. The following
inventory covers EVERY proof-valued parameter (ordinary data/type parameters
are universally quantified, not trust assumptions):

- chain_overlap_prefix: consistent is a deterministic containing-log interface;
  budget is the named TOTAL-first-read precondition; noColl is the brief's
  existing off-Coll case; fa/fb, na/nb, ra/rb, sa/sb and hi/hj describe the two
  local framed chains through compared offsets; same is the comparison being
  analyzed. These local interfaces are derived when used in the top theorem.
- selector_spec: selected is the defining selection equation; selector_exists:
  h is local nonemptiness, derived by earliest_prefix_attachment.
- selectProgram_eval: no proof premise; only H, trace and deterministic index.
- prefixChain_states: consistent and logged start/steps are the local replay
  interface; the conclusion is proved by induction, not supplied in a field.
- prefixChain_unique: sub and consistent attach prefix pairs to the containing
  log; budget/noColl are the same named preconditions; left/right are local
  logged producer predicates, both derived at the final accepted cut.
- recorded_le: le and rec are the local producer-inventory restriction interface.
- accepted_prefix_chain: accepted, parsed, query are the existing accepted
  proof/parser/query receipts; budget/noCollision are the brief's case;
  hd bounds the compared offset; cut is the local log decomposition. Its p/q,
  parse and cut interfaces are discharged by candidate_cut_chain.
- candidate_cut_chain: accepted and Candidate are the existing accepted
  game/candidate interfaces; budget and noCollision are unchanged;
  atCut/address are a local chronological-cut interface, derived by earliest
  attachment. It takes no extra frame or chain assumption.
- earliest_prefix_attachment, earliest_chosen_inventory and
  earliest_chosen_coverage retain precisely Round105/Round107's premises:
  provider (existing ChronologicalProviderFixed), law (existing
  ConditionalTableLawFixed for Round47.simulator), sourceBudget (existing
  SourceOpeningBudget), honest (existing HonestRunsClassified for completed
  calls), budget (TOTAL firstReads for every K), accepted (existing ReusedAccept
  with coins), exclusions of MissingLabelSHA2/Collision/DuplicateHonestLeaf/
  Outside2/Reuse, hashBudget, samplerTotal, and Candidate for p/q/kind/k/v.
  These are the named conditional authored-operational-model preconditions
  inherited from the accepted brief/rounds, not newly discharged Rust facts.
  The conclusions themselves contain the chosen selection equation, eligibility,
  block/root equalities, inventory equality and coverage; none is a premise.

No new contract hypothesis, PlatformWord64, external axiom or cryptographic
independence law. Every final #print axioms is either [propext, Quot.sound] or
[propext, Classical.choice, Quot.sound]. No emitted external appears.

## Validation

Smallest changed module first, then its dependent selector, accepted receipt,
chronological bridge, earliest attachment, final coverage and inventory.
Every compile used the required FV_CAP_G=8 fv_slot scope, checked HOLD before
launch, ran lean -j1 -M7000 -DElab.async=false, and used ONLY the rr/objs-x20
overlay followed by rebuild-x20/final/lean_path_verifier_bind.txt. Dependencies
were referenced from the pinned cache, never copied. One scope at a time.
No full manifest, package rebuild, Aeneas, Rust, SBF, arithmetic release gate or
unchanged full regression ran. No memory kill or resource-limit increase.
Exact commands, source revisions/hashes, paths, limits/admission, stdout,
#print axioms, exit, wall, RSS, swap and cgroup peaks for ALL attempts are in
RR-LEAN-ROUND110-RECEIPTS.json. Failed elaborations are preserved and superseded
by exact-source successful attempts; they are not proof evidence. One accepted
attempt failed immediately because the selector dependency had not yet built;
it was retried only after that dependency was fixed and compiled.

| Target | Final attempt | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---:|---|---:|---:|
| AspisRR110AcceptedPrefix | rr-r110-accepted-4 | 0 | 0:02.41 | 4440708 | 0 |
| AspisRR110CandidateChain | rr-r110-candidate-1 | 0 | 0:02.23 | 4435448 | 0 |
| AspisRR110ChosenCoverage | rr-r110-coverage-1 | 0 | 0:02.43 | 4442028 | 0 |
| AspisRR110ChosenInventory | rr-r110-inventory-1 | 0 | 0:02.46 | 4437168 | 0 |
| AspisRR110EarliestPrefix | rr-r110-earliest-1 | 0 | 0:02.32 | 4440464 | 0 |
| AspisRR110PrefixOverlap | rr-r110-overlap-1 | 0 | 0:02.16 | 4433072 | 0 |
| AspisRR110PrefixSelector | rr-r110-selector-3 | 0 | 0:02.32 | 4436128 | 0 |

The reported /usr/bin/time RSS is retained verbatim; actual cgroup memory peaks
and admission reservations are also in the receipts. All final audits are
clean; failed elaborator placeholder audits are labelled failed attempts.
review_landing.py is recorded separately; its hygiene result is not a semantic
proof. No unchanged focused successful target was rerun.

## Exact new theorem statements

The statements below are copied from the committed sources before their proof
bodies. Names resolve in namespace AspisRR.Round110 and each source's imports/
open declarations. Definitions of the prefix predicates are included first.

AspisRR110PrefixSelector.lean:15

```lean
def PrefixChain (log : List (Bytes × State)) (address : Bytes) (d : Nat) : Prop :=
  ∃ (x : Public) (a : Bytes) (k : Round84.Kind) (s : Nat → State),
    Round84.Frame x k a ∧ k ≠ .advance ∧ (a,s 0) ∈ log ∧
    (∀ n, n < d → (Fixed.advanceInput (s n),s (n+1)) ∈ log) ∧
    address = Fixed.challengeInput (s d)
```

AspisRR110PrefixSelector.lean:22

```lean
def Eligible' (f : Round105.Prefix) (s : Round105.Selection) : Prop :=
  Round105.Eligible f s ∧ PrefixChain f.log f.address s.block.val
```

### recorded_le — AspisRR110AcceptedPrefix.lean:15

```lean
theorem recorded_le (H : Bytes → State) (log : List (Bytes × State))
    (x : Public) (c : State) (p : Nat → Bytes) (m n : Nat) (le : m ≤ n)
    (rec : BuildRecorded H log x c p n) : BuildRecorded H log x c p m
```

### accepted_prefix_chain — AspisRR110AcceptedPrefix.lean:30

```lean
theorem accepted_prefix_chain (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (AspisR33.Run.run40 D P H).2.2 = true)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : AspisOneTx.parseReachedS (AspisR33.Run.input P H).stored
      (AspisR33.Run.reached40 D P H) = some p)
    (query : queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P H)) = some q)
    (budget : firstReads emptyTable (AspisR33.Run.run40 D P H).1 ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q ((AspisR33.Run.run40 D P H).1,()))
    (d : Nat) (hd : d < 8)
    (pre tail : List (Bytes × State)) (value : State)
    (cut : (AspisR33.Run.run40 D P H).1 = pre ++
      (actualQueryInput D H (AspisR33.Run.input P H) d,value)::tail) :
    PrefixChain pre (actualQueryInput D H (AspisR33.Run.input P H) d) d
```

### candidate_cut_chain — AspisRR110CandidateChain.lean:19

```lean
theorem candidate_cut_chain (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun) :
    let T
```

### earliest_chosen_coverage — AspisRR110ChosenCoverage.lean:19

```lean
theorem earliest_chosen_coverage (H : Bytes → State) (x0 : Public) (iv : State)
    (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G
```

### earliest_chosen_inventory — AspisRR110ChosenInventory.lean:21

```lean
theorem earliest_chosen_inventory (H : Bytes → State) (x0 : Public) (iv : State)
    (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G
```

### earliest_prefix_attachment — AspisRR110EarliestPrefix.lean:21

```lean
theorem earliest_prefix_attachment (H : Bytes → State) (x0 : Public) (iv : State)
    (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G
```

### chain_overlap_prefix — AspisRR110PrefixOverlap.lean:21

```lean
theorem chain_overlap_prefix {O : Type} (H : Bytes → State)
    (iv : State) (Q : Nat) (v : View Bytes State O)
    (consistent : ∀ av ∈ v.1, av.2 = H av.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (x y : AspisRR.Public) (a b : Bytes) (ka kb : Round84.Kind)
    (fa : Round84.Frame x ka a) (fb : Round84.Frame y kb b)
    (na : ka ≠ .advance) (nb : kb ≠ .advance)
    (ra : Read v.1 a) (rb : Read v.1 b)
    (i j : Nat) (hi : i < 8) (hj : j < 8)
    (sa : ∀ n, n < i → Read v.1 (Fixed.advanceInput (chainState H a n)))
    (sb : ∀ n, n < j → Read v.1 (Fixed.advanceInput (chainState H b n)))
    (same : Fixed.challengeInput (chainState H a i) =
      Fixed.challengeInput (chainState H b j)) : a = b ∧ i = j
```

### selector_spec — AspisRR110PrefixSelector.lean:28

```lean
theorem selector_spec (f : Round105.Prefix) (s : Round105.Selection)
    (selected : selector f = some s) : Eligible' f s
```

### selector_exists — AspisRR110PrefixSelector.lean:37

```lean
theorem selector_exists (f : Round105.Prefix) (h : ∃ s, Eligible' f s) :
    ∃ s, selector f = some s ∧ Eligible' f s
```

### selectProgram_eval — AspisRR110PrefixSelector.lean:45

```lean
theorem selectProgram_eval {O : Type} (H : Bytes → State)
    (T : VisitTrace.Trace SRun O) (i : Nat) :
    (eval H (selectProgram i T)).2 =
      (((Round72.cuts H T [] [])[i]?).map Round105.prefixOfCut).bind selector
```

### prefixChain_states — AspisRR110PrefixSelector.lean:55

```lean
theorem prefixChain_states (H : Bytes → State) (log : List (Bytes × State))
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (a : Bytes) (s : Nat → State) (d : Nat)
    (start : (a,s 0) ∈ log)
    (steps : ∀ n, n < d → (Fixed.advanceInput (s n),s (n+1)) ∈ log) :
    ∀ n, n ≤ d → s n = chainState H a n
```

### prefixChain_unique — AspisRR110PrefixSelector.lean:73

```lean
theorem prefixChain_unique {O : Type} (H : Bytes → State) (iv : State) (Q : Nat)
    (v : View Bytes State O) (log : List (Bytes × State))
    (sub : ∀ av ∈ log, av ∈ v.1)
    (consistent : ∀ av ∈ v.1, av.2 = H av.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (address : Bytes) (i j : Fin 8)
    (left : PrefixChain log address i.val) (right : PrefixChain log address j.val) : i = j
```

## Remaining work

Obligation4 remains DONE at its Round90 lead-accepted conditional authored
operational-model scope. The round's four requested deterministic steps are
done, including unconditional chosen-chain coverage under the unchanged
accepted premises. Obligation9 as a whole remains OPEN: E_i inclusion and the
campaign sum/epsilonCoverage attachment are not this round's deliverable.
Next: attach the prefix-only selection and proved coverage to the existing
indexed law for the precise E_i event, then prove the campaign sum with its
actual counting terms. Client/provider/sampler/budget source attachment
remains separate. Out of scope: obligations10–13; joins(2)/(3); the endpoint;
Rust conformance. Status: target not yet established.

Landing review exit0, wall0.409s, headeb90881b5b9, target0312bca0d5c; seven of seven clean exact-source X20 compiles. X21 Pool-dependent-credit notice is outside this X20 lane brief. Host rr footprint86M, environment path sha256 f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2. Final merge already up to date, exit0. Subsequent changes are records only.
