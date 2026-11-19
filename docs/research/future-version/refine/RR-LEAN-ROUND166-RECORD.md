Consumer: **Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse**.
**The terminal-arm target is not proved for general END campaigns.** This is
a partial round. The adaptive two-stage equality of complete observation laws
is proved, including an instance on round163's actual salted addresses. It
is not a proof that those labels are independent of the adversary's view.
The terminal target and its END substitution are proved on round163's
satisfier, using its existing probe gate. No general epsilon is substituted.

All new results are MODEL results. No earlier theorem or premise changes.
No proposition restricts adversary submissions or queries. Full statements
and repository-relative file:line locations for all28 new theorems are in
RR-LEAN-ROUND166-STATEMENTS.md.

## Adaptive law: what is established

AspisRR166AdaptiveLaw.lean proves `adaptive_presampling` for an arbitrary
memoized program, arbitrary initial table and arbitrary complete-view score.
First install the N derivation answers. For each resulting salt vector s,
the B second-stage addresses may depend on ALL of s. On good s, if these
addresses are injective, initially fresh and disjoint from the first-stage
addresses, install B independent uniform answers there. On other s retain
the original first-stage experiment. This is an exact equality, with no
conditional normalization, omitted branch or replacement oracle.

`adaptive_event_log_law` specializes this equality to the unchanged END
materialization and EVERY event of its complete observation. Its right side
retains chronological reads, cache hits, rejected paths, publication, calls
and terminal verification. `staged_answers` proves both sets of installed
answers, including preservation of the original derivation answers after
the adaptive installation.

AspisRR166SaltedAddresses.lean supplies a concrete instance:

- `leafAddress` is the round163 leaf frame with its installed salt. Its
  length is514; derivation frames have length138, proving disjointness.
- `leafAddress_injective` derives address injectivity from salt-vector
  injectivity, by the existing exact-address salt projection.
- `actual_leaf_address` proves that the round163 honest code, evaluated
  under the staged complete oracle, uses exactly this second-stage address
  at every one of its524288 coordinates. The proof uses the original sampler
  and sampled_salt; the code is not replaced by a preselected leaf program.
- `satisfier_adaptive_law` is the complete-event equality on Round163.T D.
  Its good branch is Function.Injective salt. Its other branch is retained.
- `noninjective_salt_bound` bounds that exceptional vector branch by
  C(N,2)/|State|, using the existing birthday kernel.

The salt-vector exceptional branch is NOT identified with
DuplicateHonestLeaf for general campaigns. Equality of salts need not imply
identical leaf inputs with arbitrary payloads. The new birthday lemma is not
silently added to, or substituted for, an already charged END event. This
round proves neither the general saved-leaf answer census nor the general
campaign transport from its source premises.

## Why the sampling equality is insufficient for the requested hiding claim

AspisRR166Publication.lean separates a derived oracle law from visibility.
`Publication.classified`, `provider`, `sourceBudget` and `law` prove that the
existing production-height source-shaped construction permits ANY function
of its private run to be returned as an honest reply, while retaining all
four named code properties. No publication-blindness hypothesis is used.
`copied_commit` exhibits a function copying a structured saved label into
reply bytes without adding an opening event.

Two compiled diagnostics delimit the finding:

1. `copied_hidden_unshown` has reply bytes equal to the label while the exact
   KnownLabel predicate remains false. This is a small invocation, NOT a
   production-height END counterexample.
2. `installed_copy_probability` runs two actual lazy-oracle reads at disjoint
   derivation and adaptively salted leaf inputs after the two installations.
   Publication equals the installed label with probability1. The associated
   `staged_publication_counterexample` has a bare-label suffix input differing
   from every leaf address, and window mass1 exceeding64/2^256.

These refute the inference from pre-sampling to publication blindness. They
are NOT a counterexample to TerminalMissingTarget on the full END premise
class, and no such refutation is claimed. In particular, the code-property
preservation theorem is not itself a joint full-campaign counterexample.
A source/publication argument is still needed before the fresh product
coordinates can be treated as hidden from a campaign continuation.

AspisRR166SaltHit.lean proves the requested pointwise salt linkage:
`leaf_touch_salt_window` places the salt at offset482 of the exact leaf input.
It does not infer a probability law for adaptive window inputs.
`fixed_derivation_hit_mass` is on the actual END experiment, for arbitrary
sample, code and adversary continuation: prefix the adversary by a query at a
fixed derivation input, and the event that the first input hits that address
has mass1. No submission/query condition occurs. Thus fixed-address
pre-sampling alone does not bound the derivation-hit part of the proposed
salt charge. This theorem asserts neither acceptance nor TerminalArm.
No bound for the campaign's derivation-hit event is supplied here.

## The stopped-certificate interface also needs care

AspisRR166StoppedObstruction.lean proves `fresh_cached_right` and
`stopped_cached_right`: if the left program starts with a cached read of
answer a, either certificate forces the same right cached entry.
`installed_read_no_stopped_reference` consequently refutes a single
label-independent reference table/program for ALL installed answers even
for one honest read whose answer is immediately discarded.
`discarded_read_public_law` proves that example's public output is constant.

This is a counterexample to a universal certificate construction, NOT a
failure of statistical hiding and NOT a proof that TerminalTransport is
impossible for the complete campaign. The current terminalProgram includes
the entire materialized honest run. A distributional two-stage equality
cannot simply be turned into its per-installed-vector StoppedCoverage
certificate. A suffix construction or a direct bound remains to be proved.

## Teeth and END substitution on the existing satisfier

AspisRR166TerminalTeeth.lean proves `satisfier_terminal_target`:

```text
0 <= mass (Round163.T D) (TerminalArm D)
mass (Round163.T D) (TerminalArm D) <= 6 * 1574126^2 / 256^32
TerminalMissingTarget (Round163.T D) D (missingEps 524288 0 1)
```

`satisfier_terminal_eps_lt_one` proves this missingEps is below1.
`satisfier_END` consumes the exact round165 terminal-only theorem:

```text
OutsideTarget (Round163.T D) D eps_outside ->
weakMass(erase (Round163.T D)) <= mass(FreshKS)
  + 525402 * C(264,22)/C(262144,22)
  + missingEps 524288 0 1
  + 6 * 1574126^2 / 256^32 + C(524288,2)/256^32 + eps_outside.
```

Only OutsideTarget is a Prop hypothesis of this instantiated END theorem.
The existing provider, simulator table law, opening budget, classified
campaign, first-read budget, hashCalls bound, exact sampler count and
FreshSaltInventory are discharged by the unchanged round163 proofs. Its
positive acceptance and reused acceptance are the original round163
satisfier evidence. The terminal estimate uses round164's probe-gate
inclusion in Collision; it is NOT an adaptive hiding proof. Collision and
duplicate remain charged once in the consumer, with the separate terminal
epsilon displayed above.

## Hypothesis audit and exact stopping point

The generic presampling lemmas require only finite uniform answer types,
decidable address equality, the displayed first/second injectivity,
freshness and disjointness conditions, and an arbitrary good-vector
predicate. These are explicit address-structure preconditions. The concrete
round163 law discharges them on its injective-salt branch. actual_leaf_address
retains that branch premise; staged_answers retains the displayed two-map
injectivity/separation premises. No hidden conditional entropy is assumed.

The publication code-property theorems have no Prop hypotheses. copied_commit
has its exact local event lookup. The cached-right lemmas analyze the
existing certificate constructors under a cached-entry equation; no such
certificate is assumed in a new terminal target. The salt-window lemma has
an exact input-equality premise inside an implication, not a restriction on
which inputs the adversary may choose. The remaining diagnostics and the
fixture terminal target have no Prop hypotheses. The fixture END theorem's
sole target premise is the existing OutsideTarget. All other binders and
local hypotheses are displayed in the statements artifact.

Exact stopping point: the two-stage equality part of item(1), its concrete
round163 address instance, and the fixture terminal arm and END substitution
are proved. Item(1)'s adversary/terminal-view blindness UNTIL an external
leaf touch is not proved. Item(2)'s general campaign terminal bound and
bounded salt-derivation-hit charge are not proved. Item(3) is supplied only
on the round163 satisfier, not as a general campaign theorem. This is less
than the brief's requested fallback; no complete discharge is claimed.

Next deliverable: construct the campaign's stopped suffix after the honest
history, with actual publication and full retained caches; connect the
adaptive saved-label census to it; bound the salt-derivation hit under the
honest seed construction. Required publication/seed facts must be derived
from the existing premises, or their insufficiency shown by a full END
counterexample before any corrected structural premise is proposed. No
condition on adversary submissions or queries is an admissible substitute.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Honest-source, wallet and simulator-to-real attachments remain open.

## Evidence

RR-LEAN-ROUND166-RECEIPTS.json contains17 distinct capped X20 attempts:
eight clean exact-source module compiles and nine failed changed-source
elaboration attempts. The final combined audit rr-r166-audit-1 at
dc4f2b1fc53 exits0 in1.39s, peak RSS4463052KiB, swap0. All28 new theorem
axiom outputs are subsets of propext, Classical.choice and Quot.sound.

The failed attempts are law-1; addresses-1 through addresses-6;
publication-1; salt-hit-1, all prefixed rr-r166-. They concern namespace
resolution, broad simplification of finite terms, definitional comparison
of indicators, record-update syntax, replay rewriting and literal list
projections. Replacements use symbolic shape lemmas and pointwise indicator
congruences. No cap increase, memory kill or wall-time timeout occurred.
Every launch checked HOLD and used one scope with MemoryHigh6GiB,
MemoryMax8GiB and MemorySwapMax0. Maximum measured RSS4484912KiB; all swaps0.
No unchanged compile, package replay, Rust gate, Aeneas replay or SBF build ran.

Reused evidence: rounds133/153 for the window kernels and both event arms;
round160 for presampling and the salt inventory; round163 for the complete
fresh-salt accepting satisfier; round164 for the probe-gate missing bound;
round165 for the terminal-only consumer. The new audit reuses these compiled
dependencies by reference. RR-LEAN-ROUND166-LEAN-PATH.txt has sha256
`d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`.

The initial merge of origin/future-version was already up to date at
1f6e8ab7f4f. Source was committed before every compile. Mac free space was
checked before every commit and remained above5GiB.

landing check exits 0

Status: target not yet established.
