# Round 87 — one joint real-build satisfier

The deliverable is `AspisRR.Round87.joint_real_build`,
`AspisRR87JointWitness.lean:70`. It packages the whole corrected
`Round86.HonestRunsClassified' (code base)` with ONE positive evaluated call,
its exact replay-log equality, a source-width binary C1 build of height 1,
structured saves, one full completion, transcript chain and two openings,
unequal left-leaf/root answers and absence of the existing
`BinCombinedMerkleCollision.Coll iv 78` event. All facts concern that same
program and its returned private run. There is no per-clause substitution.

This is an authored operational-model satisfiability result. It is not an
emitted-code refinement, a full fixed-height-18 prover execution, an accepted
proof, a provider/joint-law instance, or client conformance. The miniature
call has exactly 78 reads: two source C1 leaves (tag 0x71, payload480, salt32),
one binary parent, the 72 producing reads through phase71 (semantic rows,
reseed, opening rows27–31 and the Q22 advances), one phase71 challenge read,
and two leaf openings. It retains the received parent as C1 initialization
operand, received predecessors on every chain edge, and the original leaf
labels at the openings. The semantic/opening payloads have the exact round84
widths and framing; they are symbolic model inputs, not claimed outputs of
the client's witness computation. This guard does not assert that all other
source challenge reads or all22 production openings were executed.

## Quantifiers and hypotheses

`joint_satisfier base` (`AspisRR87JointSatisfier.lean:201`) proves the WHOLE
corrected predicate, universally over `Unit` seed, **every Public, every
History and every oracle**. No consistency, empty-history, no-collision,
leaf/root inequality, completed-root ownership or classifier conclusion is
assumed. Cache hits are covered by `complete_cached` and the history-aware
build receipts. `h2_corrected_iff` supplies the corrected completed-root clause
from proved full tree validity; the old all-query-answer RootsBuilt is unused.

A positive source-format initialization requires **SourcePublic x**. The
unrestricted Public quantifier does not ensure this. The code therefore checks
that byte-shape predicate, returning an empty rejected call when it fails.
`start_classification_requires_public` (`AspisRR87JointSatisfier.lean:16`)
proves precisely that any classified start-address read forces this condition.
It is not silently assumed for arbitrary public inputs. The positive witness's
only proposition-valued hypothesis is SourcePublic x (length0 mod4 and first
byte0/1); `base`, `x`, `iv` are data parameters. The domain is nonempty: for
any Public, replacing pubBytes by four zero bytes meets SourcePublic directly.
No restriction on history/oracle is needed for the whole-conjunction theorem.

The displayed off-Coll witness uses empty history and an **existential oracle**.
It does not claim that every oracle is collision-free. `exists_off_coll` uses
the existing finite lazy-sampling mass theorem with the proved total first-read
budget≤78, and the strict inequality `6*78^2/256^32 < 1`. This is a symbolic
existence argument, not an evaluation of a large oracle or recurrence. The
existing recorded-equality-or-Coll theorem then forces unequal leaf/root
answers because leaf and parent inputs differ. No new bad event, probabilistic
assumption, injectivity axiom or oracle-output field is introduced.

All52 theorem headers, file:line and hypotheses: **RR-LEAN-ROUND87-STATEMENTS.md**
and **RR-LEAN-ROUND87-CLAIMS.json**. Helpers with cache/shape/validity premises
are mathematical transport lemmas, discharged by the concrete code; none is
used as an assumed whole honest-code clause. Every new theorem has a
`#print axioms` audit. Final sets are subsets of propext, Classical.choice,
Quot.sound; there are no emitted external axioms or additional contracts.

## Validation and receipts

First fetch/merge: 652ca1d7db5 → fd3d92c6fa2, exit0, before source inspection.
Final refresh merge89e00e353fa adds only unrelated Vault modules and records;
no RR87 source/import dependency changed. Exact client pin remains
**aee17fea8c4c1a015fe04de70cef1a283be2519e**. Fresh `git show` hashes and reused
numbered source excerpts are in **RR-LEAN-ROUND87-INPUTS.json**. The pinned
Rust and emitted Lean were not edited; emission was not imported for this
model-only guard. No emitted/Rust runtime validation is claimed.

Every compile was the smallest changed module, through the required
`FV_CAP_G=8 .../fv_slot.sh <unique-attempt> 180 bash .../rr50-compile.sh ...`,
with HOLD checked absent before launch and again in the wrapper. One scope
at a time; MemoryHigh6GiB, MemoryMax8GiB, MemorySwapMax0; Lean4.36.0-rc2
`-j1 -M7000 -DElab.async=false`. X20 uses only the fresh rr/objs-x20 overlay
followed by rebuild-x20/final/lean_path_verifier_bind.txt. Dependency objects
were reused by reference. No retired overlay or object-tree copy was used.

| Final target | Attempt | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---:|---:|---:|---:|
| AspisRR87TreeCall | rr-r87-tree-3 | 0 | 2.36s | 4454748 | 0 |
| AspisRR87SourceChain | rr-r87-chain-4 | 0 | 2.33s | 4458336 | 0 |
| AspisRR87RealCall | rr-r87-call-2 | 0 | 1.96s | 4486208 | 0 |
| AspisRR87JointSatisfier | rr-r87-joint-4 | 0 | 3.05s | 4477684 | 0 |
| AspisRR87ReplayGuard | rr-r87-replay-3 | 0 | 1.90s | 4456816 | 0 |
| AspisRR87JointWitness | rr-r87-witness-4 | 0 | 1.67s | 4441988 | 0 |

**RR-LEAN-ROUND87-COMPILES.json** retains all20 attempts (failed drafts too),
exact committed source revisions/SHA256, commands, X20 LEAN_PATH, scope
admission/reservations, memory limits/events, wall/RSS/swap and full axioms
output. Failures in concrete-width unification and broad simplification were
replaced by symbolic framing/length lemmas and explicit constructors. No
memory-killed job or raised cap/heartbeat/recursion limit. No unchanged full
regression, package replay, certificate build, Rust/Aeneas/SBF job or wallet
operation. Focused successful modules and the final bridge are the validation;
accepted imported modules' X20 objects are reused evidence. Landing review:
**RR-LEAN-ROUND87-LANDING.json**.

## Remaining scope

Obligation4 is **not done**: joint satisfiability does not reconstruct
Round64.accepted_first_definer_cases under the corrected premise. The six
consumers identified in round86 were not reworked; obligations4–7 stay
reopened. The guard closes joint satisfiability within obligation8's model
premises, not client conformance, actual root descent/publication,
unmatched-root inclusion, selector or accepted prior-cut coverage.

Out of scope: **obligations9–13; joins(2)/(3); the endpoint**. Next deliverable:
reconstruct the six corrected root consumers without assuming arbitrary drawn
answers are completed roots. Provider/joint-law, sampler, source-budget and
mass attachments remain explicit.

Status: target not yet established.
