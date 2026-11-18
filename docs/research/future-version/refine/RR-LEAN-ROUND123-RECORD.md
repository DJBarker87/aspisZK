# Round 123 — honest salt-coordinate distinctness and exact SeedGuess hop

Status: target not yet established.

Merged origin/future-version FIRST: fetch/merge exit 0, fast-forward
763b3a31f24 to 15e6d824631. Read the full /Users/dominic/ZK/AGENTS.md,
security sections 1–8, round55's thirteen obligations, and the round122 lead
review in RR-LEAN-ROUND21.md:7750. Client pin unchanged:
aee17fea8c4c1a015fe04de70cef1a283be2519e. The only existing-file edit is the
requested Round123 append to RR-LEAN-20261116.md. No privacy-lane module is
imported; the byte-layout facts mirror CarrierFacts at 4c8cb2045cb.

## Claims, statements and limits

The one deliverable is established at the **conditional authored-model
boundary** below. It is not a Rust/source refinement or an instantiated
client campaign theorem. Every complete statement, definition, binder and
file:line is reproduced in RR-LEAN-ROUND123-STATEMENTS.md. Its four numbered
source listings are authoritative for the exact hypotheses and locations;
this record explains their meaning rather than abbreviating away premises.

1. `AspisRR123SaltInputs.lean`: `salt_fields` recovers binding, nonce, tag,
   u32 index and seed from equality of the complete byte frames.
   `salt_seed_injective` and `salt_index_injective` mirror the requested
   CarrierFacts facts. The little-endian proof uses bounded symbolic division,
   not enumeration of 2^32 indices. `salt_frame`, `salt_other_tag` and round84
   separate private domain6 from every other kind AND private domain.
   `salt_inputs_distinct` proves `SaltInputsDistinct`: an injective finite
   honest-coordinate address inventory, disjoint from all other honest reads.
   `nonce_distinct` derives nonce injectivity from the EXISTING
   `Round95.InstancePerCall` and `NonceAttachment`, with nonce as instance id.
   The latter records occurrence indexing, carried ids and the nonce-to-id
   association; it does not assume address distinctness or an oracle law.
2. `AspisRR123SeedHop.lean`: `alias_lowering_law` proves equality of EVERY
   complete stopped-view test between the physical shared byte oracle and
   the logical ideal oracle. `identical_until_seedGuess` specializes this
   equality. The second matching read stops before receiving a potentially
   different answer, whether the non-honest read is earlier or later.
   `alias_iff_seedGuess` equates the collision predicate to an actually
   executed salt read AND an actually executed shared read at its address.
   `seedGuessTrace_eq_origin` equates it to round122's UNCHANGED SeedGuess
   using the explicit origin census; adversary and sampler both remain
   non-honest origins. `mapped_lower_law` identifies the real interpreter
   retaining logical origins with the original lowered byte-oracle program.
   `actual_bad_eq_ideal_bad` transfers the exact bad mass of FULL original
   runs, not just a stopping-game event. `ideal_independent_salts` is the
   product-uniform salt-vector identity, proved with round102 presampling.
3. `AspisRR123SeedGuessBound.lean`: `salt_suffix` recovers each attempt's
   seed bytes from a matching query; the number of leaves never appears in
   the loss. `mean_coordinate`, `uniform_seed_guess`, `finite_union`,
   `list_seed_guess`, `campaign_seed_guess` give the finite counting argument.
   `mean_lazy_comm` commutes the independent seed mean with any adaptive
   lazy continuation. `guess_implies_seed` charges the unchanged event to
   one candidate suffix/attempt comparison. `seedGuess_bound` proves the
   unconditioned ideal bound; `seedGuess_real_eq_ideal` and
   `real_seedGuess_bound` give the same bound for the full real oracle run:

       SeedGuessReal binding nonce owner tag index p
         <= ((Q_H + Q_S : Nat) : Q) * 16 * S_h / (2:Q)^256.

4. `AspisRR123LedgerBridge.lean`: `OtherHonestFramesAny` and
   `frames_separate_cross` allow different public contexts throughout the
   campaign; no single-public-statement restriction is imposed by the bridge.
   `ledger_salt_inputs_distinct` composes
   nonce recovery with round95; nonce injectivity is DERIVED rather than a
   new premise. `SessionCaps a H S_h` names the HW-SPEC R1 eight-attempt cap
   per request and the wallet two-request cap per honest payment session.
   `attempts_sixteen` derives a<=16*S_h. `ledger_seedGuess_bound` consumes
   these named caps and the existing ledger, with the exact full-run bad
   event and the displayed bound. S_h is a named session budget; H counts
   prover requests. Neither is identified with coverage k or raw entropy
   fills. Rejected/aborted prover attempts count in a.

The address inventory enumerates DISTINCT logical coordinates, not distinct
salts as values. Repeated reads of the SAME logical coordinate retain the
same cached answer in both games. Source R1 stores salt vectors before
opening; opening the saved vector is not another independent derivation.

An initially considered stop at ANY planned salt address was discarded
before validation of the hop: it could charge a coordinate never read on an
aborted branch. The final `SeedGuessTrace` requires both reads to be executed.
No extra bad event, omitted abort suffix, good-event normalization, posterior
uniformity claim or altered ideal output distribution is used. Full-run bad
mass is transported through the proved stopping law. Internal logical keys
are an analysis device; `mapped_lower_law` retains the byte-oracle cache and
input order. They are not a proposal to change the protocol's address space.

## Every retained precondition and remaining source attachment

- `Round95.InstancePerCall calls`: the brief's shared durable reservation
  ledger, used with the public nonce as instance id. Its wallet/source
  implementation remains an attachment obligation, unchanged from round95.
  In particular partially derived aborted attempts need the carried-id/source
  association; successful published roots alone do not supply that inventory.
- `NonceAttachment`: each indexed attempt maps to its chronological invocation
  and carried commitment id; id.attempt equals nonceId(nonce). `nonceId` is
  an explicit encoding parameter, not a claimed implementation function.
  Satisfier: round56/95's nonempty singleton hidden-call ledger. Violator:
  the same call with a mismatched attempt identity.
- `CoordinateInventory owner tag index`: the enumerated derivation coordinates
  identify distinct (attempt, tree tag, bounded u32 index) triples. This is
  the remaining loop/enumeration transport, not input-byte injectivity or
  salt independence. A nonempty injective owner inventory satisfies it;
  two identical coordinate triples violate it. Pin audit below supports its
  intended R1 instance but is not a Lean source-refinement proof.
- `OtherHonestFramesAny` (final bridge), and `OtherHonestFrames` (scoped helper):
  all OTHER honest reads obey round84's width/kind census
  or have a private tag other than6. A squeeze read satisfies it; a salt
  frame mislabeled as an other read violates it. The final census allows
  every read its own public context, using proved cross-context signature
  separation. The byte separation is
  proved, not a field in this attachment.
- `SharedOriginAttachment`: a shared read marked honest must belong to that
  other-honest census. Constant adversary origin satisfies it; marking every
  input honest with an empty census violates it. This is used ONLY for the
  equality to round122's origin event, not to assume a probability bound.
- `CandidateBudget p (Q_H+Q_S)`: for every complete oracle evaluation, the
  number of shared reads with the salt-frame grammar is at most the total
  adversary/sampler budget. All reads, including cached/preprocessing/aborted
  ones, remain in the log. Other honest reads cannot be salt-shaped by the
  census. A done program satisfies it; a single salt-shaped shared read
  violates budget0. Source origin/count transport is open.
- `SessionCaps a H S_h`: a<=8*H and H<=2*S_h, exactly the brief's HW-SPEC R1
  and wallet caps. Saturated budgets satisfy it; one extra attempt violates
  it. Transport of the actual session/request inventory is open.
- `SeedBlindCode`: the remaining PROGRAM source attachment, equality of source
  code to a seed-blind logical program lowered at the audited salt frames.
  The explicit lower construction satisfies it; a code returning the secret
  seed directly violates it. This contains no independence, coupling, bad
  mass or endpoint conclusion. No instance for the pinned client is claimed.
- Seed coins in `SeedGuessReal/Ideal` are the explicit finite product uniform
  law. This is the E3 model experiment, independent of logical salt answers
  and the shared oracle. General finite counting uses nonempty uniform
  carriers; width256 is proved from State = 32 bytes. It is NOT a theorem
  that an accepted nonzero seed returned by the entropy rejection loop is
  uniform over all 2^256 values. Raw-fill/retry/abort law transport remains
  open and is not disguised by SeedBlindCode, budget16, or presampling.

All theorem parameters not listed above are arbitrary data, scores, finite
carriers, or the local table relation in the proved coupling induction.
There is no axiom, admitted declaration, hypothesis carrying SaltInputsDistinct,
the desired hop or campaign mass in the composed ledger theorem. The generic
hop's table relation is discharged at empty tables and maintained by proof.
The standalone helper taking nonce injectivity is composed with its ledger
proof in the final bridge.

## Read-only pinned source audit

`git show aee17fea8c4:crates/aspis-prover/src/state_only_entropy.rs`:
602–619 checks the context and reserves the nonce before the mask build;
644–648 retains reserved nonce/context/secrets; 791–808 computes the attempt
binding then hashes domain, binding, nonce, tree tag, u32 LE index, salt seed.
No Rust or emitted Lean was changed.

`git show aee17fea8c4:crates/aspis-r1-cost-probe/src/prover.rs`:
321 derives C1/C2 salt vectors under their separate tags; 411–423 enumerates
increasing indices below FIBRE_COUNT, with explicit error propagation;
455–456 derives the folded vector with tag0x72; 587–598 opens SAVED salts,
including the folded u/4 index; 1057–1060 appends each derived salt exactly
once to its vector. The retry documentation at 863–875 counts rejected
attempts and nonce reservations. The binding HW-SPEC R1 and wallet session
caps are the lead's RR-LEAN-ROUND21.md:7742–7748 addendum; this round proves
their arithmetic implication, not their client enforcement.

Entropy audit retained: PE:347–370 and 382–406 implement separate raw-fill
rejection loops with limit16 and nonzero checks. They are not prover-attempt
counters. No accepted-seed uniformity, source entropy conformance, or silent
raw-fill/prover-attempt identification is claimed.

## Validation and receipts

RR-LEAN-ROUND123-RECEIPTS.json contains every capped compile attempt, exact
command, source hash/revision, expanded LEAN_PATH, admission/cgroup limits,
exit, wall, peak RSS, swaps and full #print axioms output. The collection
script reads receipts only and never compiles. Two FAILED input attempts
(3/4) were launched with erroneous revision arguments; raw logs/argv are
preserved, and `source_revision` is resolved by exact SHA256 against committed
git blobs (b67ba0d6d2b/d36ccaf2dd9 respectively). Final successful receipts
use correct revisions and exact committed hashes.

Smallest layout module first, then the generic adaptive hop, then the mass
bound, then the ledger bridge. No source changed after its final successful
compile. One lane scope at a time, FV_CAP_G=8, MemoryHigh=6GiB,
MemoryMax=8GiB, MemorySwapMax=0; HOLD checked before every launch and again
by rr50-compile.sh. Per-module Lean flags: -j1 -M7000 -DElab.async=false.
Fresh X20 overlay p0/rr/objs-x20 first, followed by the rebuild-x20 path of
record; unchanged dependencies reused by reference. No retired overlay,
copied object tree, package replay, manifest, Aeneas/Rust/SBF/runtime or
reproducible-build suite. No memory kill or raised elaborator limits.

The tiny ASCII conversion initially hit recursive byte-array normalization;
`byteArray_list_data` replaced it by a symbolic loop invariant and the
library's list/byte-array conversion theorem. Other failed attempts concern
namespace, tactic elaboration, binder names or equality specialization;
failed sorryAx diagnostics are preserved as failures, never clean evidence.

Out of scope: obligations11–13; joins(2)/(3); the endpoint; Rust conformance.
Obligation4 remains DONE at its accepted round90 conditional authored-model
scope. Obligation10 still needs alias mass in the ideal game and source/law
attachments. Obligations11–13 receive no mass or endpoint closure here.
Status: target not yet established.

### Final exact-source X20 evidence

| Attempt / target | Source revision | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | ---: | ---: | ---: | ---: |
| rr-r123-inputs-9 / AspisRR123SaltInputs | cbdf1d8c75f | 0 | 0:03.29 | 4463684 | 0 |
| rr-r123-hop-6 / AspisRR123SeedHop | a1fd8a98e07 | 0 | 0:03.56 | 4455144 | 0 |
| rr-r123-bound-5 / AspisRR123SeedGuessBound | f04a6bf6cd7 | 0 | 0:03.03 | 4459272 | 0 |
| rr-r123-bridge-1 / AspisRR123LedgerBridge | f04a6bf6cd7 | 0 | 0:02.68 | 4430360 | 0 |

Exact final SHA256 values:

- `AspisRR123SaltInputs.lean`: `95c03bee9bcedf40ce20432fd4127ac3fafce7014b114956522f5f12c9535533`.
- `AspisRR123SeedHop.lean`: `43cccdf46167efc0964f0ef0adfc29347abeaa52cc411fa072cb18ae555bbeee`.
- `AspisRR123SeedGuessBound.lean`: `fbab906fc716c342226319707d0cee0852281e90dc734a26047de5243542fa25`.
- `AspisRR123LedgerBridge.lean`: `74b1b5ffaa438f638adf27f0cfd8a89b78856980dbaf39f55dc0bcf2d24bba55`.

All final #print axioms results are subsets of [propext, Classical.choice, Quot.sound]; no sorryAx or external emission axiom occurs in a successful final-source receipt. Every named theorem's actual output is retained in the four final stdout logs in the receipt JSON.

A polymorphic finite-union elaboration also reached the default heartbeat limit in failed bound attempt2. Explicit carrier/predicate specialization and score extensionality replaced that elaboration; no heartbeat limit was raised. The final campaign proof is symbolic.

### Landing review

`review_landing.py HEAD origin/future-version` exited0, reviewing
2bf6c115fea against15e6d824631; complete argv/stdout/stderr/wall are in
RR-LEAN-ROUND123-LANDING.json. All4 exact-source Lean files have clean
exit0 X20 evidence, no final-source sorryAx, missing hash, unsound construct,
raised limit, co-author line or out-of-lane path. X21 is not claimed or
required for these finite authored-model/oracle-helper results; no Pool
source-refinement credit is claimed. The extra existing-file RR-LEAN-ROUND21.md
diff is the inherited lead-authored ceded27ae13 append, not an edit by this
round. Final fetch/merge exit0, already up to date. Subsequent changes are
records only; no final Lean source or compiled dependency changed.
Status: target not yet established.
