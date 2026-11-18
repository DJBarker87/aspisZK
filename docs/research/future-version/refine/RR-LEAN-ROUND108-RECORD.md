# Round 108 — STOP: selector framed-chain receipt unavailable

Status: target not yet established.

## Scope and ruling

The ONE deliverable, unconditional chosen-chain coverage by discharging
Round107.earliest_chosen_coverage_residual's chosen.block != d branch using
Round103.chain_overlap, is NOT established. This is the expressly requested
STOP for unavailable chain_overlap hypotheses, not a false-obligation or
accepted-domain counterexample ruling. No new theorem or assumption is added.

Read /Users/dominic/ZK/AGENTS.md completely (including security sections 1–8),
Round55's complete thirteen-obligation list, and the Round107 lead review at
RR-LEAN-ROUND21.md:7546–7553. Initial HEAD d7a839c0606. Fetch origin exit0;
merge origin/future-version exit0, Already up to date, BEFORE inspection.
Branch aspis/rr-lean-20261116. Client pin remains
aee17fea8c4c1a015fe04de70cef1a283be2519e. Environment of record remains X20.
Only this new record, a new landing receipt, and the expressly requested
Round108 append change; no Lean, model, selector, emission, Rust or key changes.

## Exact unavailable hypotheses

Use chain_overlap with a = the accepted candidate's actual Q22 absorb,
b = the selector's putative Q22 absorb, i = d.val, j = chosen.block.val,
and containing view v = the actual full experiment log (with its result).
The needed SELECTOR-side witness is the following mathematical interface
(shown as a statement sketch, NOT added as a hypothesis or theorem):

```lean
∃ (y : AspisRR.Public) (b : Bytes) (kb : Round84.Kind),
  Round84.Frame y kb b ∧
  kb ≠ .advance ∧
  Read v.1 b ∧
  (∀ n, n < 7 → Read v.1 (Fixed.advanceInput (chainState H b n))) ∧
  Fixed.challengeInput (chainState H b chosen.block.val) = f.address
```

Precisely, chain_overlap:27–33 calls these `fb`, `nb`, `rb`, `sb`,
and the selector-side half of `same`. The offset bound hj is available
from chosen.block.isLt. The missing point is identification of an ACTUAL
logged non-advance absorb b and its forward advance chain at that offset.
The final address equality is needed to turn the two meanings of an address
into the `same` premise. Neither a Selection field nor Eligible currently
names b or provides that linkage. Thus equality of the cut address with the
candidate input is not yet equality of two *established* chainState inputs.

Round105.Eligible (AspisRR105PrefixSelector.lean:64–68) gives ONLY:
1. no current-address entry in the strict prefix log;
2. decodeRootAt log address chosen.block.val chosen.kind.val = some chosen.root;
3. selectOwner past chosen.root = some chosen.owner.
selector_spec:73 supplies exactly these facts. Selection:56 contains block,
kind, root and owner data, with no absorb or frame receipt. chosen.kind : Fin3
is a tree-root kind, not the Round84.Kind needed by fb/nb.

The decoder (AspisRR103Decoder.lean:17–22) extracts a leading state and calls
traceBack for 64+block-rootPhase kind steps at guessed phase 64+block, then
inputRoot. traceBack (AspisRR98ChainDecoder.lean:15–26) chooses logged
producers, but predecessor only projects the leading state bytes, except at
phase55 where it projects trailing bytes. It does NOT check that a traversed
producer equals Fixed.advanceInput of the projected state. inputRoot
(AspisRR98RootParser.lean:14–21) checks root markers at the endpoint; it does
not validate the intervening Q22 absorb/advance chain. A logged producer is
therefore not already rb/sb for a particular forward chain. This is an
interface audit, not a proof that no accepted-run derivation is possible.

On the candidate side, actualQueryInput explicitly names the accepted Q22
query state (AspisRR77QueryReceipts.lean:12–15,90–92); accepted_prefix,
query_state_build and the accepted query receipts give actual transcript
linkage. Round107.candidate_cut_all_roots proves decoding at the ACTUAL d.
It does not supply the selector-side witness above at chosen.block. Reusing
that theorem at chosen.block would require identifying that coordinate first.

If the displayed witness were proved from the existing accepted premises,
chain_overlap would give a = b and d.val = chosen.block.val, and Fin.ext
would eliminate the mismatch branch of the unchanged Round107 residual.
This implication explains the exact next missing interface; it is not a new
conditional wrapper offered as the deliverable. No receipt hypothesis,
selector change, alternate event or branch-count bound is introduced.

## Validation run and reused evidence

No new Lean source or theorem: no compile launched, hence no new target,
command, source revision/hash, wall/RSS/swap or #print axioms result exists.
No host job, HOLD bypass, retired overlay, emitted-source read, package replay,
manifest replay, arithmetic/Rust/SBF gate or unchanged regression occurred.
No new external contract or trust axiom occurs.

Reused, NOT rerun: RR-LEAN-ROUND107-RECEIPTS.json's exact-source X20 receipts:
- W/receipts/rr-r107-cut-roots-1, revision4e40a04988f, exit0, wall2.21s,
  peak4435556KiB RSS,swap0, SHA256
  15cbc28dfc106fe4686b0547fa3bb43252816a59fa3ee5166c5fc5360a6e5edc.
- W/receipts/rr-r107-chosen-residual-1, revision88726e685a2, exit0,wall2.27s,
  peak4438996KiB RSS,swap0, SHA256
  836b7ea7b784595d8da374aeba90e0e95548d77750c44f288e6799e681fc5b9a.
Both prior #print axioms results: [propext, Classical.choice, Quot.sound].
Their full commands, expanded X20 path and caps remain in that receipt file.
These validate the prior residual, not unconditional coverage.

Audited unchanged source SHA256 values:
- AspisRR103ChainInjection.lean:
  00108e804d00c33b55ef7f1ebe0be929dff68169e84777385d7737e009fab148
- AspisRR105PrefixSelector.lean:
  6c2e1c9fa328270d79b4cfb20e21953b965f1375f76854b9280efd26df01dc23
- AspisRR103Decoder.lean:
  dfe91e41cc52465c6c4798e7533fef193475825171fb0afc1614316d36e5ddd7
- AspisRR98ChainDecoder.lean:
  8bbc686d67b7161a103ab9f57b4904c2f5d20101b5a541455637d2edc5fbd277

review_landing.py HEAD origin/future-version is recorded separately in
RR-LEAN-ROUND108-LANDING.json. An earlier --help probe exited1 because this
script treats its first argument as a revision; it provided no landing result
and changed no tracked file. Landing hygiene cannot discharge the missing
receipt. No new theorem full statement/axioms inventory is applicable.

## Handoff

Exact new claim: the required selector-side fb/nb/rb/sb and chainState-address
linkage are not supplied by the current selector interface; no unconditional
coverage is established. All Round107 premises and conclusions remain unchanged.
Obligation4 remains DONE at its Round90 lead-accepted conditional authored
operational-model scope; obligation9 remains OPEN. E_i inclusion and the sum
are later rounds. Out of scope: obligations10–13; joins(2)/(3); the endpoint;
Rust conformance. Next deliverable: derive the displayed actual framed-chain
witness from existing premises, before invoking chain_overlap.
Status: target not yet established.

Final integration: origin/future-version advanced to 720d9690b34f during
this record-only run; merge exit0 at fa5ba61dd3b1027181a05ce0de453806048e7f45.
The merge changed no source tree relative to its lane parent. Landing review
exit0, wall0.169s, reviewed557b99b07dc against720d9690b34f; no out-of-lane
change, unsound construct, raised limit or new Lean file. The sole non-additive
change is the authorized master append. No compilation is required for records.
