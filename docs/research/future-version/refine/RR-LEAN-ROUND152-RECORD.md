# RR-LEAN Round 152 — compiled consumer mismatches

**The final obligation-12 statement does not directly plug into the existing
consumer chain.** This round delivers (1), (2), (4), and the statement comparison
in (5). It does not supply a composed endpoint or claim a false full-game bound.
There is no existing theorem with a hidden-address mass premise named epsilon12.
The missing interface is mathematical/model composition, before source attachment.

Initial HEAD: f0bf961e56169e1b8d451cef5d05e601d2741e85.
Fetched origin/future-version and merged first: already up to date, exit 0;
target e13300ab1163b852ca50935240acef0a44f8e118. No merge commit was needed.
Read the complete root operating/security rules, the complete round-151 lead
review, ROUND151-STATEMENTS, the final thirteen obligations, and the Lean
statements of rounds119/120/123/124/133/134. Also read the last accepted
inclusion/mass chain (round116/117/119), the explicit root-split endpoint
(AspisRRRootSplit), and the corrected KSDomain root split. All old statements
remain unchanged. No round139–151 file is edited.

## 1. Actual consumers, exact premises, and the missing mass interface

All Lean paths below are relative to docs/research/future-version/lean/refine.

### The residual consumer

AspisRR116Inclusion.lean:120, Round116.accepted_E_inclusion, has exactly:

```lean
    RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
    ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
```

Here z is `run H T`, and T is the SAME VisitTrace.experiment of VisitTrace.game,
including its terminal verifier. These are pointwise event exclusions, not
probability estimates. The remaining premises are the unchanged provider,
conditional-table law, source-opening budget, run classification and operational
query budgets in that declaration. The conclusion is `∃ j, E_j iv Q H T j`.

AspisRR117AcceptedSum.lean:15, Round117.acceptedResidual, packages the event as:

```lean
  RootSplit.ReusedAccept (Round47.own T) (z.1,z.2.1) coins ∧
  ¬ Round64.MissingLabelSHA2 D z ∧ ¬ Round56.Collision iv Q z ∧
  ¬ Round67.DuplicateHonestLeaf z ∧ ¬ Round80.Outside2 D z ∧ ¬ Round56.Reuse D z
```

AspisRR119AcceptedBound.lean:15, Round119.accepted_residual_bound, bounds the
lazyMean indicator of precisely that residual by
`(Q_H+Q_S+1111)*choose(264*K,22)/choose(262144,22)`. It takes no hidden-address
mass hypothesis. Its random oracle is the shared lazy Bytes-to-State oracle;
its `nc pc` sampler/prover tapes are parameters. Integrating honest coins into
that same campaign requires an outer tape average and the retained law/count
attachments. A standalone finite oracle average is not that attachment.

Round90.accepted_first_definer_cases (AspisRR90FirstDefinerCases.lean:23) and
Round64.residual_included retain MissingLabelSHA2 as an output arm, not a
numerical premise. Round133.semantic_preimage_included
(AspisRR133HiddenLabelQuery.lean:61) consumes exactly:

```lean
    (arm : Round56.Semantic D z (fun p _ kind v id t =>
      Round64.PreimageAt D z p kind v id t))
```

and concludes an existential instance's verifier-inclusive HiddenLabelQuery on
terminalReads. This direction goes FROM the semantic preimage arm TO a window
event; it is not a reverse bridge from an address mass to MissingLabelSHA2.

### The window kernel is conditional on a different experiment certificate

AspisRR133StoppedKernel.lean:79, Round133.stopped_compression_kernel, takes:

```lean
    (coverage : ∀ labels, Round132.StoppedCoverage D (p labels) q (t labels) u)
    (paid : ∀ H reads, (eval (complete u H) q).2 = some reads → Round132.C_H reads ≤ C_H)
    (verifier : ∀ H reads, (eval (complete u H) q).2 = some reads →
      verifierCompressions reads ≤ k * C_V)
```

Its conclusion is the `mean labels` of a `lazyMean (p labels) (t labels)`
window-hit indicator, bounded by `64*(C_H+k*C_V)*B/2^256`. The reference q is
label blind. Neither PathCertificate nor Addressing is the StoppedCoverage
premise. Round134.stopped_event_cover (AspisRR134StoppedExecution.lean:249)
has NO numerical or coverage premise and retains the stopped hidden-OR-cached
mass. It does not turn it into a hidden-address bound.

### Endpoint: there is no installed hidden epsilon to fill

AspisRRRootSplit.lean:80, RootSplit.RR_honest_round7_split, retains the actual
reused-accept mass in its conclusion, under this exact density premise:

```lean
    (S : PublicHybridDensity Q_P sample entry sim nc pc D d adv δ εSim εErase εAlias)
```

The definition in AspisRRHonestChain.lean:20 requires:

```lean
  ∀ j < cap, ∀ f : PublicRecord → ℚ, Bounded f →
    mean (fun t => lazyMean (H j sample entry sim (nc t) (pc t) D d adv)
      (fun _ => none) (fun r => f (publicRecord r))) ≤
    poleFactor δ ^ 8 *
      (mean (fun t => lazyMean (H (j+1) sample entry sim (nc t) (pc t) D d adv)
        (fun _ => none) (fun r => f (publicRecord r))) +
        εSim j + εErase j + εAlias j)
```

εAlias here is an adjacent-hybrid loss for ALL bounded public tests, not the
HiddenEvent mass or round149 Bad mass. The corrected
KSDomain.rr_failure_root_mass likewise retains the reused-accept lazy mass.
There is no hidden-address numerical premise in either endpoint. Obligation13
still needs the same-experiment union/integration of residual and charged events.

Round124.epsilon12 is only a definition in AspisRR124IdealMass.lean:16:

```lean
def epsilon12 (S_h Q_H Q_S : Nat) (seedGuess : ℚ) : ℚ :=
  (Nat.choose (honestLeaves S_h) 2 : ℚ)/(2:ℚ)^256 +
  ((Q_H+Q_S : Nat) : ℚ)*honestLeaves S_h/(2:ℚ)^256 + seedGuess
```

Round138.epsilon12 is also a definition, not a consumer theorem. No theorem
in the audited RR chain takes either definition as a hidden mass premise.
Round124's label-window diagnostic and round133/134's open certificate explain
why substituting a new expression into that definition would prove nothing.

## 2. Compiled direct attempt, with every producer premise retained

New source: AspisRR152Interfaces.lean:22, producer_under_own_premises. It applies
Round151.composed_hidden_two_kind_bound with exactly its existing arguments,
PathCertificate, inventory caps, alphabet ranges and Addressing. No premise is
removed or added. Its full statement appears in the inventory below.

The checked expression at :67 carries that ENTIRE premise list and attempts:

```lean
(show ResidualExclusion D z from
  producer_under_own_premises S default n P B₁ B₂ W₁ W₂ pre p post det e H g actual ext
    coins slots windows cert cap₁ cap₂ range₁ range₂ aa ap ka kp addressing)
```

ResidualExclusion is exactly `¬ Round64.MissingLabelSHA2 D z`, the consumer's
premise. The checked diagnostic reproduces the full producer inequality and
reports that the expected type is ResidualExclusion. The final module compiles
because #guard_msgs CHECKS that diagnostic; it declares no failed theorem.
All eight declared theorems have accepted axiom sets. This is a failed direct
composition, not a proof that no stronger composition can ever exist.

The intended z is the campaign observation above. No transport identifies that
observation with the producer's finite complete view. Introducing an unproved
mass equality, event inclusion, or the desired conclusion as a hypothesis would
not complete this round, and none is introduced.

## 4. Compiled mismatches and smallest explicit meeting points

### A. A mass bound is not a pointwise exclusion or an endpoint density law

Two sides: producer_under_own_premises versus the residual and density premises
quoted above. The guarded full-premise attempt is the compiled type mismatch.
The producer gives a generally POSITIVE average error, so it cannot erase the
charged arm pointwise. No false/unsatisfiable premise in the existing consumer
has been established by this audit.

Smallest change: a NEW same-experiment mass-composition theorem at obligation13,
partitioning reused acceptance into the existing residual plus ALL charged
events and substituting their mass bounds. It must retain MissingLabelSHA2's
two arms. This is new transport/union work, with no weakening of the existing
consumer. The hidden estimate alone also does not prove PublicHybridDensity;
that requires the separate hybrid coupling for every bounded public test.

### B. Hidden addresses and unseen label windows are different events

Producer: Round147.HiddenEvent, AspisRR147Actual.lean:14:

```lean
  ∃ i a, (i,a) ∈ v.2.2.1 ∧ Hidden S det v.2.1.2 (freshCache S v.2.1.1) i
```

Round139.Hidden requires non-shared i, a logged honest answer at i, and
`det pi i = none`. Consumer-side HiddenLabelQuery,
AspisRR133HiddenLabelQuery.lean:20, is exactly:

```lean
  ∃ k origin input label, reads[k]? = some (origin,input) ∧
    QueryOrigin origin ∧ label ∈ honest k ∧ label ∉ shown k ∧
    Round56.SuppliedLabel input label
```

The label may occur at ANY in-bounds offset, and the inventory/visibility is
cut-indexed and same-instance. Round64.MissingLabelSHA2 is a union of the stored
label-window arm and the terminal preimage arm. Unpublished/determined addresses
are not definitions of these label predicates.

Compiled witness: :102 leaf_not_label and :114 label_window_not_address use the
SAME actual salted-leaf address and label and the SAME suffix input `bytes l.label`.
The verifier-origin window event holds while HiddenEvent is false. No honest
leaf address is queried by this suffix. This refutes the unrestricted event
identification even when the suffix includes the verifier. It is an interface
witness, not an accepted Candidate/Instance counterexample. The existing
round124 guessed_label_body witness independently retains the original
MissingAt body without requiring a salt guess.

Smallest change: on the NEW transport/producer side, separately bound the stored
label-window arm on the same campaign, and transport the semantic terminal
preimage arm to the appropriate address event with its owning inventory and
visibility. Alternatively generalize the producer event to cover the literal
label-window event and prove its bound under suitable structural certificates.
Neither is a consequence of the current address event inclusion: the universal
inclusion is false by the witness. Dropping the window arm from the consumer
would weaken it and is NOT proposed. No consumer is repaired here.

### C. Finite full-oracle mean versus lazy byte-oracle experiment

Producer: independent uniform `c : C → K` and `h : I → A`; I is Fintype.
The auxiliary product Space is `(C→K) × ((I→A) × (Fin n→A))`, with one independent
tape sampled once. The actual LHS has NO tape average: actual uses h for prefix,
honest and suffix; tape enters the proved cached/fresh comparison. The public
view includes failure. PathCertificate supplies a product equivalence, a
baseline fixed by rest, stable class extensions and window accounting.

Consumer: lazyMean over Bytes-to-State queries of the chronological campaign,
possibly with an outer finite tape average; no Fintype Bytes assumption.
The second checked diagnostic, :98, reproduces `failed to synthesize Fintype Bytes`.
It is not legitimate to instantiate I with Bytes and continue using full-table
mean. Nor does fixing honest coins in round119 supply their required joint law.

Smallest change: a NEW finite-support/lazy sampling and execution transport,
including the complete pre/honest/post query behavior and all adaptive branches,
or a proved lazy-oracle version of the producer. A mere finite address set for
one realized trace does not cover counterfactual adaptive traces. This changes
no consumer and weakens nothing. It is an open MODEL interface even before any
real-program certificate attachment.

### D. One selected honest block is not automatically a campaign union

Producer contains one p invocation and its publication, but p MAY itself encode
several attempts/calls. There is no theorem-level assertion that it represents
one attempt or that it already represents the whole session. Consumer inventories
range over historical invocations and candidate instances sharing one oracle.

Compiled :144 final_call_loses_target retains one oracle/suffix trace and two
honest logs: the first call's address is hit, the final call's address is not.
Thus replacing a session inventory by the last call loses a target. :151
proves one-target masses 1/4 and 1/4 and joint mass 7/16 on the same two-coin
sample space; 7/16 exceeds either individual mass. No independence of repeated
campaign oracle samples is postulated. The two-coin illustration uses independent
coins; the general need for a union does not rely on that independence.

Smallest change: a NEW session transport either (a) instantiates one JOINT p,
publication and selected inventory for all relevant calls/attempts, re-proving
its PathCertificate and Addressing, or (b) proves each relevant per-call event's
transport on the SAME campaign measure and takes their finite union. In (a),
B1/B2 are JOINT actual-inventory maxima, W1/W2 count windows in the joint suffix
per coordinate, and P counts joint reachable classes per rest; a per-call P is
not automatically a joint P. In (b), the safe generic cost is the SUM of the
per-call expressions, including each union charge, unless overlap is proved.
Neither route is proved here and neither weakens the endpoint.

Eight attempts can be internal to p and its n budget. The attachment must say
which grouping it uses. Use at most `8*C_h` attempts for C_h honest calls; do
not import the older `16*S_h` unless the extra two-call session cap is a premise.
The round146 lead correction says that cap is not enforced. The non-zero seed
alphabet also remains the required K for attachment; round151 permits it.

### Prefix, verifier, and memoisation checks that are NOT new mismatches

The suffix may be any Program I A Z, adaptive in its answers and in publication
and retained prefix output. It may contain the terminal verifier. Excluding it
would lose a real arm: :126 verifier_only proves the widened event while the
old adversary/sampler-only event is false. Thus W must include those issued
verifier windows; round133.window_budget charges `k*C_V` with C_V=2276439.
Round151 supplies no automatic conversion from Q_H/Q_S/compression work to W.

Prefix-only queries are not in HiddenEvent (:165 prefix_not_suffix). The new
comparison already pays PreAny for non-shared honest renewals at prefix cache
addresses. Reused round146.memo_prefix_point/memo_prefix_masses show a first-touch
MEMO at a real prefix address has PreAny mass1, Alias0 and interpreter-difference
mass1/2. This charge must survive any chronological transport; it cannot be set
to zero by describing the adversary as a suffix. No new prefix omission in the
round151 theorem itself is alleged.

Actual is the ordinary memoised same-oracle evaluation; RENEW/CACHE/MEMO govern
the comparison, and repeated MEMO asks are own-cache hits. Reused round146
event_direction shows RENEW-then-MEMO is not Alias, MEMO-then-RENEW is Alias.
Thus simply counting all repeated issued queries as independent renewing draws
would be wrong. No such replacement is made in this round.

## 5. Obligation10: different objects, with partial generic progress only

**Round149 Addressing and round151's union term are NOT the outstanding
same-experiment census/hop/alias composition.** They discharge a generic
cached-to-fresh address-graph loss on a different, explicitly finite product
experiment. They are useful ingredients for a future joint construction.

| Old declaration / required interface | New declaration / proved object | What is still missing |
| --- | --- | --- |
| Round120.reuseAt_owner_duplicate, AspisRR120AliasDesign.lean:79: actual owning LeafRead plus ReuseAt gives DuplicateHonestLeaf | Round149.Addressing and bad_bound: erased coordinate equations cover non-shared renewing Alias or prefix PreAny | Candidate/instance/coordinate census relating actual historical leaf reuse to these renewal/prefix equations |
| Round123.ledger_salt_inputs_distinct, AspisRR123LedgerBridge.lean:62: InstancePerCall, NonceAttachment, CoordinateInventory, OtherHonestFramesAny yield SaltInputsDistinct | Addressing aa/ap/ka/kp lists erased answer/coin equations; no nonce ids, leaf coordinates, frame classification or visits | Same executed reads, source tag classification, unique logical coordinate identities and exclusions |
| Round123.actual_bad_eq_ideal_bad, AspisRR123SeedHop.lean:252: HasAlias physical ↔ SeedGuessTrace under injective address; same mappedMean/lazyMean bad mass | Round146.Bad is Alias S H u p OR PreAny of the baseline prefix; Round151 uses ONE unscaled fresh union | Proved identification or domination of events AND their joint seed/oracle laws; names Alias/Bad do not give it |
| Round123.ledger_seedGuess_bound: CandidateBudget, session caps, ledger/source attachments, product seed mean and shared byte lazy oracle | Round151 bound: P times two inventory/window fractions plus four erased-equation counts over A/K | Same campaign, corrected attempt count/non-zero seed law, same work census; no double-counting or dropped prefix/verifier term |
| Round124.duplicateHonestLeaf_bound: EVERY salt vector observation satisfies SaveInventory; uniform Fin B→State; exact leaf-address duplicates | Addressing bounds coordinate equations in uniform coins/baseline/query-position tape | SaveInventory and the hop identifying logical salts/saves with the same actual campaign coordinates; B is not automatically B1 or B2 |

For precision, the two relevant old premises are:

```lean
-- Round123.actual_bad_eq_ideal_bad
    (distinct : Function.Injective address)
-- Round123.ledger_salt_inputs_distinct
    (ledger : Round95.InstancePerCall calls)
    (attach : NonceAttachment calls nonce nonceId callIndex inv id)
    (inventory : CoordinateInventory owner tag index)
    (otherReads : List Bytes) (frames : OtherHonestFramesAny otherReads)
-- Round124.duplicateHonestLeaf_bound
    (inventory : ∀ salt, SaveInventory (z salt) tree
      (fun i => {template salt i with salt := salt i}))
```

The new Addressing clauses are instead exactly the erased-target conditions and
covers in AspisRR149Addressing.lean:33–46; its mass is defined at :51. The full
new union statement is bad_bound there and its four counts are PA/QA/PK/QK,
not the chronological SaveInventory census.

Compiled :177 addressing_not_old_alias places these definitions side by side:
two shared renewing asks satisfy empty-list Addressing, while two distinct
logical cells mapped to that physical address satisfy Round123.HasAlias.
Thus the new certificate alone cannot be renamed into the old logical alias
exclusion. This does not refute a transport AFTER frame/origin/coordinate
attachments; precisely those attachments are absent. Smallest change belongs
to a NEW transport, keeping the old census and law premises. No weakening is
needed or performed. A general HasAlias-to-new-Alias identification would need
extra classification and is false without it.

Round121's conditional-entropy STOP remains in force. Nothing here proves the
chronological Outside2 law or replaces it with a graph-cover probability.

## New theorem inventory and assumptions

Every new result is MODEL only, not source-helper refinement or an attached
security result. The producer's ONLY logical hypotheses are the round151
preconditions explicitly named in the brief: PathCertificate, caps/ranges and
Addressing. Expanding PathCertificate gives Bounded/Valid/Coverage, fixed-rest
baseline, class count, stable extensions and agreement, SameRest, within-class
off-Alias observation invariance and actual carrier consumption, Hidden window
cover, suffix window budgets and alphabet ranges. Addressing gives erased
targets and Alias/PreAny covers, not assumed mass bounds. The rest are data and
finite/equality instances. All diagnostic theorems have NO security hypotheses;
l or label is arbitrary data. The checked failed expression has the same
producer premises and D,z as data; it assumes no desired transport fact.

Ambient producer binders (exact):

```lean
variable {I A O R Z C K X L : Type} [DecidableEq I]
variable [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
variable [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K] [DecidableEq K]
variable [Fintype X] [Nonempty X]
```

### producer_under_own_premises — AspisRR152Interfaces.lean:22

```lean
theorem producer_under_own_premises
    {PA QA PK QK : Type} [Fintype PA] [Fintype QA] [Fintype PK] [Fintype QK]
    {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] [DecidableEq J₁] [DecidableEq J₂]
    (S : I → Prop) (default : A) (n P B₁ B₂ W₁ W₂ : Nat)
    (pre : Program I A R) (p : (C → K) → Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (e : (X × ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j)) ≃ Round149.Space I A C K n)
    (H : X → I → A) (g : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → L)
    (actual : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (ext : X → L → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Finset (J₁ ⊕ J₂))
    (coins : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set C)
    (slots : X → ((j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) → Set Nat)
    (windows : (j : J₁ ⊕ J₂) → I → List (Alphabet A K J₁ J₂ j))
    (cert : PathCertificate S default n P pre p post det e H g actual ext coins slots windows (widths W₁ W₂))
    (cap₁ : ∀ x u, leftCount (actual x u) ≤ B₁)
    (cap₂ : ∀ x u, rightCount (actual x u) ≤ B₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K)
    (aa : PA → Round149.AnswerGraph I A C K n) (ap : QA → Round149.AnswerGraph I A C K n)
    (ka : PK → Round149.CoinGraph I A C K n) (kp : QK → Round149.CoinGraph I A C K n)
    (addressing : Round149.Addressing S default pre p aa ap ka kp) :
    mean (fun c : C → K => mean (fun h : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual h pre (p c) post))) ≤
      (P:ℚ)*((W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ))) +
      ((Fintype.card PA:ℚ)+(Fintype.card QA:ℚ))/Fintype.card A +
      ((Fintype.card PK:ℚ)+(Fintype.card QK:ℚ))/Fintype.card K
```

### leaf_not_label — AspisRR152Interfaces.lean:102

```lean
theorem leaf_not_label (l : Leaf) : l.address ≠ bytes l.label
```

### label_window_not_address — AspisRR152Interfaces.lean:114

```lean
theorem label_window_not_address (l : Leaf) :
    Round133.HiddenLabelQuery [(.verifier,bytes l.label)]
      (fun _ => [l.label]) (fun _ => []) ∧
    ¬ HiddenEvent (fun _ => False) (fun (_ : Option Unit) (_ : Bytes) => none)
      (labelView l)
```

### verifier_only — AspisRR152Interfaces.lean:126

```lean
theorem verifier_only (label : State) :
    Round133.HiddenLabelQuery [(.verifier,bytes label)]
      (fun _ => [label]) (fun _ => []) ∧
    ¬ Round131.HiddenLabelQuery [(.verifier,bytes label)]
      (fun _ => [label]) (fun _ => [])
```

### final_call_loses_target — AspisRR152Interfaces.lean:144

```lean
theorem final_call_loses_target :
    HiddenEvent (fun _ => False) (fun (_ : Option Unit) (_ : Bool) => none) (callView false) ∧
    ¬ HiddenEvent (fun _ => False) (fun (_ : Option Unit) (_ : Bool) => none) (callView true)
```

### two_target_masses — AspisRR152Interfaces.lean:151

```lean
theorem two_target_masses :
    mean (fun v : Fin 2 → Fin 4 => if v 0 = 0 then (1:ℚ) else 0) = 1/4 ∧
    mean (fun v : Fin 2 → Fin 4 => if v 1 = 0 then (1:ℚ) else 0) = 1/4 ∧
    mean (fun v : Fin 2 → Fin 4 => if v 0 = 0 ∨ v 1 = 0 then (1:ℚ) else 0) = 7/16 ∧
    (7/16:ℚ) > 1/4
```

### prefix_not_suffix — AspisRR152Interfaces.lean:165

```lean
theorem prefix_not_suffix :
    ¬ HiddenEvent (fun _ => False) (fun (_ : Option Unit) (_ : Unit) => none) prefixView
```

### addressing_not_old_alias — AspisRR152Interfaces.lean:177

```lean
theorem addressing_not_old_alias :
    Round149.Addressing (fun _ => True) false (.done ()) sharedRepeat
      noAnswer noAnswer noCoin noCoin ∧
    Round123.HasAlias (fun _ : Bool => ()) [false,true]
```

## Validation and receipts

Fresh evidence: RR-LEAN-ROUND152-RECEIPTS.json, with the ordered relative
LEAN_PATH in every entry and its committed path-list hash. The final target is
AspisRR152Interfaces.lean, source SHA256
32e30e11f8ec18fcbc4cb811cb65968837f7b95dda5447f8296ed892d15a2f22,
revision beaeff632913dadb4422f412d520156afaf4c87a,
attempt rr-r152-interfaces-3, exit0, wall0:02.00, peak RSS4455284KiB, swap0.
All eight final axiom outputs are subsets of propext, Classical.choice,
Quot.sound. No emission externals or new trust facts occur.

Two preceding changed-source attempts failed elaboration: initial missing
guard expectations and small proof goals, then guard filtering and a tiny
finite cardinality simplification. Their short receipts remain failures.
Attempt2's launcher revision label was incorrect; its source SHA identifies
committed revision5e75f05b688, which the public receipt records explicitly.
The final attempt has the exact correct revision and source SHA.
No unchanged compile was rerun. No dependency object was missing. Existing
read-only X20 dependencies and the lane's X20 overlay were reused by reference.
No cold dependency, package-wide, frozen-manifest, Rust, SBF, or Aeneas build.
Each launch checked HOLD and used one scope, MemoryHigh6GiB, MemoryMax8GiB,
MemorySwapMax0. No resource failure or raised cap. The only finite numerical
reduction is two coins with four values each, not a large recurrence.

Reused evidence, NOT rerun: ROUND151-RECEIPTS rr-r151-bounds-4
(source977f8e1b6f9bfed06f71edd9a24bfc9ec77fe024d5ac283ee27d7f89e7cd783b);
ROUND149-RECEIPTS rr-r149-addressing-9
(sourcea367f913c73d7e79d9ba0e6572371782d9e03e73e1bef6d384d796bd59723b0d);
ROUND146-RECEIPTS rr-r146-diagnostics-1
(sourcea3c8f6b22a7ae54099c1936c4c6b88ba2c8db8eba8c97c6e5d3f41cc478edccb).
Historical accepted results of119/120/123/124/133/134 retain their own receipts;
this round reads their statements, not new compile/release credit for them.

Free space was checked before EVERY commit; every check exceeded5GiB. Initial
merge needed no commit. Public additions contain no machine/account identifiers,
home-directory paths, command transcripts, raw output dumps, or collectors.

## Scope and next deliverable

Established: the full-premise producer application, checked consumer type
mismatch and finite-address instance mismatch, literal event non-identifications,
verifier-origin distinction, session/multi-target loss, and the difference
between the new graph cover and old logical alias. No accepted-campaign bound
is refuted; no original consumer is silently restricted. No joint satisfier of
a composed endpoint is claimed, because that composed theorem was not obtained.
Items(1),(2),(4),(5) are delivered; item(3) does not apply.

Next MODEL deliverable: construct the common chronological experiment and its
finite/lazy sampling transport, retain both MissingLabelSHA2 arms and all
relevant calls/attempts/verifier queries, then integrate the residual plus
charged-event masses without changing the consumer. Obligation10 still needs
the same-experiment census/hop/alias join. No long proof of10/11/13 was started.

Out of scope: the real program and its certificates (attachment, including the
privacy lead's model repair); the chronological Outside2 law (obligation11);
any bit figure. Obligations10,11,12,13 stay OPEN. The round151 abstract theorem
is unchanged, but “OPEN until attachment” must additionally name these MODEL
consumer-transport obligations; attachment alone is not the remaining task.
Status: target not yet established. Redirect resistance: not established.

Round152 landing review: review_landing.py on HEAD against origin/future-version
exits0 on eeccf108b28; one of one exact-source clean X20 modules, no missing
hashes, successful disallowed axioms, identifiers, raised limits or conflicts.
Short public result: RR-LEAN-ROUND152-LANDING.json. Final fetch finds the same
integration target e13300ab116; no additional merge or compile is needed.
Subsequent changes are records only. Status: target not yet established.
