# Round 125 — incomplete exact-event mass deliverable

The requested ONE deliverable is **not established**. Obligation 12 remains
OPEN. In particular, there is no theorem in this round bounding both exact
arms of Round64.MissingLabelSHA2 or composing their masses through Round123's
hop. The successful compilation below is not grounds for marking 12 DONE.

Initial fetch and merge exited 0; origin/future-version fast-forwarded
`e621f24c124` to `989b911a686`. Read /Users/dominic/ZK/AGENTS.md completely,
security sections 1–8, Round55's complete thirteen-item list, and the complete
Round124 lead review in RR-LEAN-ROUND21.md (lead commit e621f24c124).
Client pin: `aee17fea8c4c1a015fe04de70cef1a283be2519e`, unchanged.
New files only, except the expressly authorized Round125 master append.
No pinned emission, Rust, Aeneas, library, prior event or proof is edited.
No emitted-code refinement or external-contract use is claimed.

## What compiled, and all hypotheses

All names below are in AspisRR.Round125, in
`lean/refine/AspisRR125WindowAccounting.lean`. Full statements, definitions,
proofs and exact line numbers are reproduced in RR-LEAN-ROUND125-STATEMENTS.md.
These are model-side counting/mathematical helpers only.

| Theorem / line | Claim and every Prop hypothesis |
| --- | --- |
| windows_length / 17 | Number of windows is stored.length - 31. No hypothesis. |
| window_width / 21 | Every listed window is exactly 32 bytes. Hypothesis: membership in windows stored, the counting branch being classified. |
| supplied_iff / 28 | EXACT Round56.SuppliedLabel iff bytes label belongs to windows stored. No hypothesis. Overlapping offsets retained. |
| parsed_windows / 41 | parseSummed success implies stored.length=55815, exactly 55784 windows, and at most L=55815 windows. Only hypothesis: actual parse success. Uses AspisOneTx.parseSummed_header and parsedSummed_length in AspisOneTxSummedLayout. |
| candidate_windows / 50 | The exact Round56.Candidate's stored proof has at most 55815 windows. Only hypothesis: that existing Candidate predicate; the proof consumes its parse-success clause. No acceptance or probability is inferred. |
| campaign_windows / 58 | Flattened windows of proofs have length <= proofs.length*55815. Only hypothesis: each submitted stored proof parses, the named parser precondition. Repeated proofs/windows counted separately. |
| fixed_submissions / 72 | Explicit product-uniform label-vector mass of ANY supplied-label match in a FIXED list of parsed proofs is <= k*55815*B/2^256. Hypotheses: proofs.length<=k and every proof parses. B and k are arbitrary naturals, proofs are outside the label mean. This is not a law for adaptive submitted proofs. |
| label_dependent_body / 118 | The exact Round124.LabelWindowBody (therefore Round56.MissingAt body) with guess chosen equal to label has product-mean mass 1. No Prop hypotheses; arbitrary outcome/public/base leaf/salt parameters. This diagnostic has no Candidate/Instance or actual-game binding and is NOT a counterexample to the complete requested bound. |

No new law, secrecy, entropy, event-inclusion or desired-mass hypothesis is
introduced. No premise-removal or event-redefinition claim is made. The fixed
kernel cannot replace the adaptive statement: its proof-list quantifier is
outside the label mean, whereas actual submissions can depend on execution.

## Exact remaining proof gap

Round102.presample_cell/presample_distinct preserve the mean of arbitrary
complete-view tests when reserved cells are sampled first. They do not assert
that a continuation's submitted bytes are independent of those reserved
answers. Round102's scanner result has a separately proved deterministic
linkage to its received reserved vector and a predicate fixed at the strict
prefix; that protocol-specific argument has not been supplied for these
submitted label windows.

Also, Round56.MissingAt (AspisRR56SemanticEvents.lean:122) excludes a label
from the honest same-instance Visible union. Its body has no condition
excluding a non-honest read of the leaf input. Round122/123 SeedGuess is the
salt-derivation input event. Consequently identifying every MissingAt witness
with an oracle answer at a never-non-honestly-queried salted-leaf input needs
an additional proved event decomposition/transport; it is not obtained by
unfolding MissingAt. This record does not claim the full-game bound false or
invoke a false-obligation STOP. The mass-one diagnostic only prevents using
marginal uniformity alone as the missing proof.

The requested, still UNPROVED expression, with all constants explicit, is

    B = 16*S_h*3*2^18
    epsilon12 = C(B,2)/2^256 + k*55815*B/2^256
                + (Q_H+Q_S)*B/2^256 + Pr[SeedGuess].

Round123's separate SeedGuess charge is
`(Q_H+Q_S)*16*S_h/2^256`, with its existing E3 product coin law, layout,
ledger, source/count attachments retained. Round124's DuplicateHonestLeaf
bound is retained under its explicit SaveInventory census. Neither is rerun
or promoted to a same-experiment epsilon12 composition. The exact adaptive
window law, terminal preimage law and hop/union composition remain unproved.
No assumption that the source has Q_S=0 is used.

## Validation and receipts

Smallest and only changed module compiled on X20. Exact final SHA256:
`8f3cc5a2461ba0e1ff971c9109a315928dd1108a4ba27ed9c10e8c15bba89471`.
Source revision `c07a0631962358d26b02f8047f4110a5f6f8d461`.

| Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | ---: | ---: | ---: | ---: |
| rr-r125-window-1 | 1 | 0:02.46 | 4438224 | 0 |
| rr-r125-window-2 | 1 | 0:02.32 | 4437132 | 0 |
| rr-r125-window-3 | 0 | 0:02.66 | 4439100 | 0 |

RR-LEAN-ROUND125-RECEIPTS.json retains the complete command, exact source
revision/hash, X20 LEAN_PATH, stdout, time log, exit and resource receipt for
EVERY attempt. Final #print axioms outputs for all eight theorems are subsets
of [propext, Classical.choice, Quot.sound]. No emitted external axiom occurs.
Failed attempts have namespace/indicator elaboration errors; their sorryAx
outputs are failure evidence, not accepted proof audits. Repaired namespaces
and indicator case analysis; no limits raised.

Each launch checked HOLD, used FV_CAP_G=8 through fv_slot.sh, and ran
`lean -j1 -M7000 -DElab.async=false`; one capped no-swap scope at a time.
Existing X20 lane dependencies were reused by reference, not copied. No
unchanged successful compile, package/manifest, Aeneas, Rust, SBF, runtime or
arithmetic regression was run. review_landing.py evidence is recorded in
RR-LEAN-ROUND125-LANDING.json after committing these receipts.

Obligation4 remains DONE at its Round90 lead-accepted conditional authored
operational-model scope. Out of scope: obligations11–13 beyond the requested
obligation12 mass work; joins(2)/(3); the endpoint; Rust conformance.
Next deliverable remains the requested exact adaptive two-arm bound and
same-experiment epsilon12 composition, with no added secrecy/mass premise.
Status: target not yet established.
