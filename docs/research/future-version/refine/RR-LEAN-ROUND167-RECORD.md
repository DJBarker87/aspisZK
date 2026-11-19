Consumer: **Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse**.
**The terminal-arm target is NOT proved for general END campaigns.**
This partial round proves a corrected honest-boundary blindness theorem and
its direct first-bad bound. It does not identify the END campaign with that
boundary experiment. The explicit terminal epsilon and END substitution
are proved on round163's satisfier through its existing probe gate.

The requested leaf-or-derivation-only stopping rule fails in a compiled
Merkle-parent test. This is a local model counterexample, not a full END
counterexample on round163 and not a finding about the real program.
The distinction matters: a parent query supplies a child-label window even
when it is neither a leaf input nor a salt-derivation input.

All new claims are MODEL results. No earlier theorem, definition or premise
is changed. No proposition restricts what the adversary submits or queries.
The full statements and repository-relative file:line locations of all 29
new theorems are in [RR-LEAN-ROUND167-STATEMENTS.md](RR-LEAN-ROUND167-STATEMENTS.md).

## The stopping rule has a counterexample

AspisRR167BlindnessObstruction.lean defines parentTest using the existing
Fixed.nodeAddress constructor. Honest execution hashes a parent whose left
child is an unopened label and whose right child is fixed. The root is
published. The suffix queries the parent input for one fixed guess and
compares the answer with that root. Neither child is opened.

parent_test_same and parent_test_different give the exact lazy probabilities:

```text
Pr[root = answer to parent(guess,0) | label = guess] = 1
Pr[root = answer to parent(guess,0) | label != guess] = 1/|State|.
```

parent_blindness_counterexample specializes these to two distinct labels,
with probabilities 1 and 1/256^32. parent_not_leaf_or_derivation proves that
the suffix input, length 65, differs from every round166 salted leaf input
(length 514) and every round163 derivation input (length 138).
parent_supplies_guess proves the same parent input supplies its guessed
label at offset 1. Thus the corrected stopping set must also cover
label-bearing retained-cache addresses, or directly stop at the first
label-window test. Stopping only at leaf and derivation addresses misses
this dependence. This example uses the actual parent frame; it is not a
campaign satisfying the full END premise conjunction.

fixed_satisfier_derivation_not_guessing strengthens round166's fixed-address
diagnostic with an explicit numerical comparison. For arbitrary sample,
code and continuation, prefix an otherwise unrestricted END adversary by a
query at Round163.address 0. The first-derivation-hit mass is 1, and it is
strictly greater than 524288/256^32. This also permits the actual round163
sampler and honest code as parameters. It is not the original round163
adversary and no full END premise conjunction is asserted for this modified
campaign. It refutes a universal small derivation-hit charge from a fixed
address inventory alone, not TerminalMissingTarget.

## Corrected blindness: every stopped observable

AspisRR167Suffix.lean and AspisRR167Observed.lean replace the unconstructed
whole-honest-run StoppedCoverage with direct suffix induction.

The boundary is an ordinary public continuation p, a base oracle table u,
and a finite list of extra HONEST cache writes. The raw structural condition
is that every extra write's ADDRESS belongs to a declared danger set. Its
answer can depend arbitrarily on the private values. cacheWrites is the
actual fold of put operations, with repeated addresses allowed.
cacheWrites_safe derives table equality at every other address.

stopBefore runs p until the first danger input, stopping BEFORE answering
it. If p terminates first, it retains p's output. It retains the safe query
log, order, repeated reads and all returned answers. stopBefore_eval_eq and
stopBefore_lazyMean_eq prove equality of the complete stopped execution and
of EVERY stopped score for two tables agreeing away from danger.
boundary_observation_blindness discharges that agreement from the explicit
honest-write address condition. The suffix p is universally quantified.

The publication requirement is precise at this boundary: first fix the
opened labels and the public randomness. Publication and the base table
may depend on all of those fixed values. The public continuation p may
read that publication and contain an arbitrary adversary and terminal
verifier. Hidden labels can affect the additional certified cache writes;
they are not parameters of p or u. A source proof must construct this
factorization, including any randomness used to mask published roots.
These theorems do NOT establish it for the current honest campaign.

Opened labels are not hidden. For the consumer's value-based visibility,
an unopened leaf whose value already belongs to its same-instance
KnownLabel union is also excluded from the eligible hidden inventory.
Nothing here changes KnownLabel or assumes that all saved labels are hidden.

firstUnsafe additionally returns the first danger INPUT. firstUnsafe_hit
proves that its detection event is exactly the existence of a danger input
in the original unrestricted suffix log. firstUnsafe_detect_law proves
equality of their lazy masses. cache_first_bad_law then gives exact equality
of the first-bad mass with and without the extra honest writes. This is a
proved first-bad law, not a condition that the adversary avoid those writes.

## Direct window and secret guessing kernel

AspisRR167Kernel.lean declares the concrete danger predicate:

```text
some hidden label occurs at any 32-byte input window
OR
some independently sampled secret equals the decoded candidate in the input.
```

labelInput uses SuppliedLabel unchanged. secretInput uses one explicit
candidate decoder per issued input, followed by seedSuffix. A source proof
must show that its salt-derivation or salted-leaf address exposes the
appropriate secret candidate through that decoder. A fixed public derivation
address is not such a hidden uniform secret.

inputReads counts EVERY suffix input, including cached reads and verifier
queries. fixed_input_windows transfers the existing round133 fixed-window
kernel to that complete input list. reference_window_bound and
reference_secret_bound derive, by commuting product means with the lazy
oracle and applying the fixed kernels:

```text
Pr[label window] <= W*B/2^256
Pr[decoded secret guess] <= Q*N/2^256.
```

The latter has N independent secret coordinates and at most Q issued input
candidates; it is not a conditional entropy assertion. The original
Round123.campaign_seed_guess is reused. boundary_first_bad_bound combines
these two bounds with cache_first_bad_law, charging each once. Its honest
shape condition constrains only the finite honest cache writes. W and Q are
explicit work budgets. No condition is placed on submitted bytes or on
which query addresses the suffix chooses.

AspisRR167Staged.lean retains an outer salt vector of size S. On injective
salt vectors, p, u and the honest writes may depend on those salts. It
applies the direct boundary kernel there; the noninjective branch is
retained with score 1. Round166.noninjective_salt_bound bounds that branch.
staged_boundary_bound proves the resulting scalar estimate with

```text
terminalEps(B,C_H,k,Q,N,S)
  = 64*(C_H + k*C_V)*B/2^256
    + Q*N/256^32 + C(S,2)/256^32.
```

C_V is the existing 2276439. The three terms occur once each. S counts salts;
N counts secret decoder coordinates, and they are separate parameters.
The exceptional-salt charge is not identified with DuplicateHonestLeaf.
This is a theorem of the explicitly displayed product boundary experiment,
not an equality of its law with END. In particular it supplies no END
publication/cache transport, saved-label census or uniform secret-address
attachment.

## Teeth and the END substitution

AspisRR167Teeth.lean proves parent_cache_shape: the exact Merkle-parent
write from the diagnostic satisfies the CORRECTED label-window address
condition. This exhibits the reason the new boundary rule handles that
example; the weaker leaf-or-derivation rule does not.

On the unchanged accepting round163 satisfier, satisfier_terminal_target
proves TerminalMissingTarget with terminalEps524288,0,1,1574126,524288,524288.
satisfier_terminal_eps_lt_one proves that epsilon below 1. C_H = 0 is a scalar
comparison using the existing probe gate; it is not a claim that adversary
or sampler work vanishes. This target is inherited from round166's actual
fixture estimate and enlarged by nonnegative terms. It is NOT a proof of
a small derivation-hit mass or a blindness certificate on that fixture.

satisfier_END gives, on the exact original END experiment:

```text
OutsideTarget (Round163.T D) D eps_outside ->
weakMass(erase (Round163.T D)) <= mass(FreshKS)
  + 525402*C(264,22)/C(262144,22)
  + terminalEps(524288,0,1,1574126,524288,524288)
  + 6*1574126^2/256^32 + C(524288,2)/256^32 + eps_outside.
```

There is one epsilon hypothesis left, OutsideTarget. Collision and the
consumer duplicate charge each occur once. The salt-vector exceptional
term inside terminalEps is a distinct additional charge, as required by
round166. The operational premises, FreshSaltInventory and the accepting
fixture evidence are the unchanged round163 results. No new general END
corollary is claimed.

## Premise audit and exact stopping point

The generic deterministic lemmas use decidable address equality, oracle
equality away from danger, or the displayed finite honest-write address
condition. The lazy-law lemmas additionally use a finite nonempty answer
carrier. These are helper hypotheses for arbitrary programs and raw honest
cache writes; none asserts a suffix probability or the desired terminal
conclusion. The work kernels use fixed public p and u, uniformly averaged
hidden vectors, and the displayed W/Q budgets. The staged form requires
the same honest shape and work budgets only on injective salt vectors.
The parent diagnostics use an unequal guessed label where stated. Their
final concrete counterexample has no Prop hypotheses. The fixture END
has only the existing OutsideTarget hypothesis; D, coins and eps_outside
are parameters. Full quantifiers appear in the statements artifact.

The reader must not identify the normal-form honest-write condition with
an established source attachment. In particular the condition that public
p and u be fixed before hidden coordinates vary has NOT been discharged
for the root publication or retained cache of the actual campaign.

Exact stopping point:

1. The leaf-or-derivation-only blindness formulation has a compiled local
   Merkle-parent counterexample. Corrected full-observable boundary blindness
   and its first-bad law are proved for explicitly certified honest writes.
   Membership of the END campaign, including round163, in this boundary
   class is NOT proved.
2. The corrected boundary experiment has the explicit window, secret-guess
   and exceptional-salt bound. The general END terminal-arm target is NOT
   proved. The fixed round163 derivation map does not by itself provide
   the secret-guess charge, and no adversary restriction is an admissible fix.
3. The requested one-epsilon END substitution and teeth are proved ONLY
   on round163 through its existing probe gate. Raw MissingTarget and
   AverageMissingTarget remain open and are not needed by the terminal-only
   consumer. No general terminal target or average target is established.

Thus this round does not meet the requested general fallback. The next
concrete deliverable is the honest execution's publication/cache
factorization and saved-label census on the staged END law, with a valid
secret-address law for the derivation charge or a direct route avoiding that
charge. A new class premise cannot silently exclude the required satisfier.
No full END counterexample to TerminalMissingTarget is supplied.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Honest-source, wallet and simulator-to-real attachments remain open.

## Evidence

[RR-LEAN-ROUND167-RECEIPTS.json](RR-LEAN-ROUND167-RECEIPTS.json) contains 14
capped X20 attempts: six clean exact-source modules, one clean combined
axioms audit and seven failed changed-source attempts. The audit
rr-r167-audit-1 at 4eed85eb4d3 exits 0 in 1.46s, peak RSS 4463780 KiB, swap 0.
All29 final theorem axiom sets are subsets of propext, Classical.choice and
Quot.sound. All receipts include the exact source hash, source revision,
measured resources and ordered relative LEAN_PATH.

The failed attempts are obstruction-1/2, suffix-1/2, kernel-1, staged-1
and teeth-1, all prefixed rr-r167-. Replacements correct namespace scope,
small-list projections, a reserved identifier, explicit event witnesses,
indicator cases and inequality composition. teeth-1 also reached the
recursion limit while reducing a large pair-count expression; its
replacement uses Nat.choose_two_right before numeral arithmetic. No limit
was raised. No attempt was killed for memory, swap or timeout.
Maximum measured RSS 4489308 KiB; all swaps 0. Every launch checked HOLD and
used one scope with MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0.
No unchanged compile or package-wide replay was run.

Reused receipts: round133 for the window kernel and budget; round153 for
the consumer event/visibility and both old arms; round160 for the honest
salt inventory and exact salt law; round163 for the accepting fresh-salt
campaign; round164 for its probe gate; round165 for the terminal-only
consumer; round166 for staged law, exceptional-salt bound and fixture END.
The new combined audit imports the new modules and reuses dependency objects
by reference. The path-list file
[RR-LEAN-ROUND167-LEAN-PATH.txt](RR-LEAN-ROUND167-LEAN-PATH.txt) has sha256
`d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`.

origin/future-version was merged first, at c9a9567946a. Sources were committed
before each compile. Mac free space was checked before every commit,
including the merge, and remained above 5 GiB.

landing check exits 0

Status: target not yet established.
