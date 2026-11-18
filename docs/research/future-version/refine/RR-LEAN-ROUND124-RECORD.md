# Round 124: obligation 12 partial; not closed

The ONE deliverable is incomplete. No MissingLabelSHA2 mass theorem and no
composed epsilon12 bound is established. Obligation 12 remains OPEN. No false
obligation STOP or full-game counterexample is claimed. Client pin remains
`aee17fea8c4c1a015fe04de70cef1a283be2519e`.

Read /Users/dominic/ZK/AGENTS.md completely, including security sections 1–8;
Round55's thirteen obligations, Round123 record and the full lead review in
RR-LEAN-ROUND21.md:7769–7783. Fetched and merged origin/future-version FIRST:
fast-forward 08771bdf99e to c16fb781150, exit 0. New Lean/record files only,
except the expressly requested Round124 master-record append. No Rust,
emission, model, library, prior proof or prior record edit.

## Exact results and all hypotheses

All results are finite authored-model mathematics or diagnostics. None is a
source-to-model refinement, unconditional instantiated-client result or endpoint.
Full statements, definitions and binders with line numbers are reproduced in
RR-LEAN-ROUND124-STATEMENTS.md; they are not replaced by this summary.
Namespaces below are AspisRR.Round124. Source files are under lean/refine/.

| Theorem | File:line | Establishes; hypotheses and limits |
| --- | --- | --- |
| coordinate | AspisRR124IdealMass.lean:22 | Product-uniform vector marginal equals the uniform mean. Arbitrary finite nonempty answer carrier A; index i and score f are data. No history law assumed. |
| pair_mass | AspisRR124IdealMass.lean:34 | Distinct coordinates collide with mass exactly 1/card A. Fintype/Nonempty A and i != j only; no event attachment. |
| pair_count | AspisRR124IdealMass.lean:65 | Strictly ordered Fin n pairs number C(n,2). n data; no Prop premises. |
| birthday_generic | AspisRR124IdealMass.lean:73 | Product-uniform salt duplicate mass <= C(n,2)/card A. Fintype/Nonempty A only. |
| birthday | AspisRR124IdealMass.lean:103 | State specialization <= C(n,2)/2^256. n data; no Prop premises. |
| address_salt | AspisRR124IdealMass.lean:117 | EXACT Leaf.address equality implies equal salts. Only premise is the given exact byte equality; arbitrary payload lengths. No converse is claimed. |
| exact_address_birthday | AspisRR124IdealMass.lean:132 | Exact salted address duplicate mass <= C(n,2)/2^256 for arbitrary templates, including tags/payloads dependent on the whole vector. Template/n are data; salts are overwritten by the explicit uniform vector. |
| duplicate_inventory | AspisRR124IdealMass.lean:152 | The unchanged Round67.DuplicateHonestLeaf event gives an exact-address duplicate in the census. Premises: SaveInventory and the actual duplicate event. No mass premise. |
| duplicateHonestLeaf_bound | AspisRR124IdealMass.lean:167 | Pr[EXACT DuplicateHonestLeaf] <= C(16*S_h*3*2^18,2)/2^256. Only Prop premise: every salt vector's observation has SaveInventory for the given tree/leaf enumeration. This is the honest-leaf census required by B, retained as a source attachment, NOT discharged for the pinned client. No uniqueness, entropy, event inclusion or probability is stored in it. The probability is explicitly the product-uniform salt-vector mean; observation/templates may depend on all salt coordinates. |
| hidden_salt_guesses | AspisRR124IdealMass.lean:188 | Fixed query-list salt-suffix guessing mass <= (Q_H+Q_S)*B/2^256. Only Prop premise: qs.length <= Q_H+Q_S. The list is independent of the salt vector. This does NOT bound the adaptive MissingLabelSHA2 event. |
| guessed_label_body | AspisRR124LabelWindowDiagnostic.lean:30 | A fixed supplied guess satisfies EXACT MissingAt whenever label=guess, for every salt. Outcome/public/base/guess/salt are data; no Prop premise. No Candidate/Instance or operational reachability claimed. |
| blind_label_body_positive | AspisRR124LabelWindowDiagnostic.lean:37 | With independent uniform salt AND label, the exact MissingAt body has mass >= 1/2^256 for a fixed label guess. Only data arguments. Diagnostic observation, NOT a counterexample to the full semantic event or full game bound. |
| inventory_empty | AspisRR124LabelWindowDiagnostic.lean:60 | Empty-census satisfier for SaveInventory; outcome data only. |
| inventory_violator | AspisRR124LabelWindowDiagnostic.lean:66 | An actual hidden commit is not covered by an empty census. Outcome/public/leaf data only. |

B is exactly `16*S_h*3*2^18` (12,582,912*S_h). S_h counts honest
payment sessions; the 16 factor is eight attempts/request times two requests/session
as in Round123.SessionCaps, including aborted attempts. Three trees and 2^18
leaves/tree are explicit. Q_H is the adversarial shared SHA query budget, Q_S
the sampler shared SHA query budget. The displayed budget must include the
source's full required query census; no concrete budget attachment is proved.

`epsilon12 S_h Q_H Q_S seedGuess` is DEFINED, unclipped, as

    C(16*S_h*3*2^18,2)/2^256
      + (Q_H+Q_S)*(16*S_h*3*2^18)/2^256 + seedGuess.

This is only the requested candidate expression, not a theorem about the union.
Round123's exact SeedGuess hop and bound `(Q_H+Q_S)*16*S_h/2^256` are REUSED
with their unchanged ledger/nonce/code/law/candidate/session attachments. They
are not recompiled or silently asserted for this observation map. No real-game
mass transport theorem is claimed. Obligation10's Round120 reduction remains
available; its mass closure is not promoted without the same-experiment census
and hop composition.

## Remaining issue: audit the event rather than its name

The lead's preimage/salt-guess description does not cover the definition's
retained first arm by itself. Round64.MissingLabelSHA2 is the union of
Round56.MissingLabelSHA and the accepted terminal preimage branch. In the FIRST
arm, Round56.MissingAt (SemanticEvents:122) asks for an honest historical label
in ANY in-bounds 32-byte stored-proof window, absent from visible same-instance
labels. It does not require an equal preimage or salt. The new diagnostic
proves precisely this body's label-only possibility under independent salt
and label draws. It intentionally does not assert Candidate/Instance or an
accepted full experiment; it is NOT a mathematical refutation of the desired
full-game inequality. In particular this record does not infer that Q_S can
be zero in the actual pinned sampler.

The missing next theorem must handle BOTH exact semantic arms in the same
adaptive ideal execution, charging label-only guesses and preimage queries,
with proof-window/output, terminal-verifier, shared-origin and hidden-material
accounting sufficient to justify the advertised Q_H+Q_S coefficient. The
fixed-list kernel is not that theorem. No independence, hidden-salt invariant,
MissingLabelSHA2-to-guess inclusion or desired mass was introduced as a new
hypothesis to bridge this gap. No event definition or release target changed.

## Validation and receipts

RR-LEAN-ROUND124-RECEIPTS.json retains ALL ten attempts, exact committed source
hash/revision and argv, expanded X20 LEAN_PATH, exits, wall time, peak RSS,
swap, admission and scope limits, and unedited #print axioms output. The
collector only reads receipts. Final sources:

| Target / attempt | Revision | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | ---: | ---: | ---: | ---: |
| AspisRR124IdealMass / rr-r124-mass-8 | 9ee065bbfad | 0 | 0:03.08 | 4456892 | 0 |
| AspisRR124LabelWindowDiagnostic / rr-r124-window-2 | 55ae2a9a75e | 0 | 0:02.20 | 4445980 | 0 |

SHA256 IdealMass: 056345c1d0789fe4612cdab352269873aad372cbafc6671721fe450f779cf6ac.
SHA256 LabelWindowDiagnostic: e121011623dc6aa661e6e1a0dc92c5a086749770b320f7b2efcc5ff0820a0d34.
All final #print axioms sets are subsets of propext, Classical.choice,
Quot.sound. No external emission axiom, new axiom or successful-source sorryAx.

Smallest generic module first, then its diagnostic dependent. The generic
finite proof was changed to stay polymorphic before State specialization,
with explicit score extensionality, after default-heartbeat elaboration
failures; no limits were raised and no memory-killed job rerun. Other failed
attempts were simp/namespace elaboration errors; all remain failures in the
receipts. HOLD checked before EVERY launch and again by rr50-compile.sh;
one 8 GiB/no-swap scope at a time, MemoryHigh=6 GiB, MemoryMax=8 GiB,
MemorySwapMax=0. Existing X20 overlay/dependencies reused by reference. No
retired overlay, copied object tree, full package/manifest, runtime, Rust,
SBF, Aeneas, or unchanged regression replay. No emission consumed directly.
The incidental `review_landing.py --help` invocation treated that string as
a revision and exited 1 with `TRIAL MERGE CONFLICTS`; it is not a landing
validation. The actual HEAD/origin/future-version review is recorded separately.

Obligation4 remains DONE at its Round90 lead-accepted conditional scope.
Obligation12 is OPEN, obligation10 mass/composition OPEN. Out of scope:
obligations11–13 beyond this attempted obligation12 deliverable; joins(2)/(3),
the endpoint, Rust conformance. Next deliverable is the adaptive exact
MissingLabelSHA2 mass theorem above, followed by the exact hop/union composition.
Status: target not yet established.

Final landing review: `review_landing.py HEAD origin/future-version`, exit0,
wall0.627547s, reviewed d1b0394fef9 against54e927208ef. Full stdout in
RR-LEAN-ROUND124-LANDING.json. 2/2 exact-source clean X20 compiles, no unsound
constructs, raised limits, missing hashes or successful-source sorryAx. The
RR-LEAN-ROUND21.md diff is inherited lead material, not an edit by this round.
Final merge brought StateRaw round6 only; this finite authored-model dependency
closure/environment did not change. Merge message subsequently relabeled with
the required suffix, and remaining changes are records only; unchanged checks
not repeated. No X21/Pool credit requested.
