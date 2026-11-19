Consumer: **Round162.RR_end_one_collision_duplicate_reuse**. Answer to (1):
acceptance does **not** force issuance of the whole stored proof, even inside
a larger query input; `Routing.accepted_no_whole_stored` is an accepted-run
counterexample. The stronger question about EACH individual hidden 32-byte
stored window is **not decided here**. This is a partial round: the requested
accepted hidden-label-without-issued-window counterexample is not supplied.

The consumer result goes further than that diagnostic: the stored arm is
unnecessary for the reused-accept decomposition. New terminal-only variants
carry the verifier's checked-opening recovery through the scanner, residual
bound, and fixed and averaged END theorems. No routing proposition or condition
on adversary submissions or queries occurs in those variants. All results
are MODEL theorems; the real target remains unestablished.

Full statements, binders and file:line locations for all 44 public theorems
and six private proof helpers are in RR-LEAN-ROUND165-STATEMENTS.md.
Source paths below are relative to lean/refine/.

## Routing finding and its precise limit

AspisRR165Routing.lean:269, `accepted_no_whole_stored`, uses the existing
Round158.acceptedInput on its existing HonestCausalSchedule.H. It proves:

```text
ModelAccepts D H (acceptedInput D), and
for every (input,value) in that verifier's actual evaluated log,
there are no pre,post with input = pre ++ (acceptedInput D).stored ++ post.
```

It has no Prop hypotheses. Parsing proves the stored wire has length 55815.
The new shape lemmas prove every issued verifier input is at most 4096 bytes
when 75 + public-byte length <= 4096; this witness has public-byte length 1524.
The bound covers invalid message constructors, ordinary rows, reseeding,
query-chain reads, merged-leaf and node reads, short circuits and rejection
prefixes. The witness's acceptance is reused, not assumed.

This refutes whole-wire routing, including Round164.StoredRouting for this
terminal projection. It does NOT infer that a particular 32-byte window is
absent from every query. That inference would be invalid: different windows
could occur in different inputs. No such label-level counterexample is claimed.

`ReadBound`, `Short` and their helpers establish address lengths, not a label
law. Their explicit local hypotheses are: the current subprogram bounds for
bind/ask/short; the public length bound for sampler/rows/verifier; and the
usual membership or constructor data in the displayed statements. Each is
either proved structurally at its use or, for public length, discharged by
1524 on the accepted witness. None is an attachment on the adversary in END.
The private chain helpers are proved by induction, with no concrete oracle
or recurrence normalization.

## Acceptance intersection with the original missing event

AspisRR165Accepted.lean:21 defines
`AcceptedMissing D z := z.2.1.2 = true and MissingLabelSHA2 D z`, and defines
its fixed and averaged mass targets on the unchanged lazy END observation.

- `accepted_missing_arms` at34 proves that this is the union of accepted
  stored recovery and the existing TerminalArm. The latter already includes
  acceptance through PreimageAt; no terminal witness is discarded.
- `residual_eq` at55 proves exact equality of the residual excluding
  AcceptedMissing and the original Round117.acceptedResidual. ReusedAccept
  supplies acceptance. No other event or exclusion changes.
- `reused_inclusion` at68 proves the pointwise union with AcceptedMissing,
  collision, duplicate, outside and AcceptedReuse, before integration.
- `terminal_included` at87 retains the actual verifier-origin HiddenLabelQuery,
  same-instance honestFor inventory and shownFor visibility.

AspisRR165End.lean proves mass composition and
`Round165.RR_end_one_collision_duplicate_reuse`, replacing only the original
MissingTarget hypothesis by AcceptedMissingTarget. AspisRR165Average.lean
proves the corresponding averaged result. Collision and duplicate are still
charged once each, via the unchanged Round162 binding argument. These results
are conditional consumer statements, not proofs of AcceptedMissingTarget.

## Removing the stored arm from what the consumer needs

AspisRR165Terminal.lean:22, `information_or_terminal`, proves the stronger
local checked-opening consequence of Round64: an owning leaf at an accepted
parsed opening is known in the same-instance historical union, or satisfies
TerminalArm. The proof constructs the terminal leaf read from accepted_paths
and oracle consistency. It never uses the stored-window disjunct.

`accepted_first_definer_terminal_cases` at63 retains one candidate, completed
instance, build and every opening, with all first-definer cases; its recovery
alternative is TerminalArm alone. Its hypotheses are exactly the original
Round64 operational premises, acceptance and the first-read budget. This is
not a source refinement.

The consumer chain is rebuilt in new namespaces, with earlier declarations
unchanged:

| New source | Result and scope |
| --- | --- |
| AspisRR165Positions.lean | candidate_positions: position coverage from checked paths and known labels, excluding only terminal recovery, collision and duplicate |
| AspisRR165Prior.lean | selected_prior: the same coverage at the actual prior-call cut |
| AspisRR165Earliest.lean | earliest_attachment: actual earliest decoder cut, origin, inventory and cap |
| AspisRR165Prefix.lean | earliest_prefix_attachment: prefix selector and all-eight absence |
| AspisRR165Coverage.lean | earliest_chosen_coverage: the chosen owner's inventory and covered choices |
| AspisRR165Scanner.lean | earliest_E_i_inclusion: unchanged scanner event at that cut |
| AspisRR165Receipt.lean | accepted_E_prime_inclusion: observed chain receipt |
| AspisRR165Origin.lean | accepted_E_double_prime_inclusion: unchanged allowed-origin gate |
| AspisRR165Inclusion.lean | accepted_E_inclusion: the existing scanner predicate with terminal-only recovery exclusion; its local E_j definition has the same body as Round116.E_j |
| AspisRR165Sum.lean | terminal-only acceptedResidual and accepted_residual_sum on the same materialization |
| AspisRR165Bound.lean | accepted_residual_bound with the unchanged work coefficient and combinatorial term |

These variants change the missing-event exclusion from MissingLabelSHA2 to
TerminalArm. They retain their other original binders, selectors, inventories,
collision events, first-read budget and source opening bounds. The sum uses
the original Round116 scanner event by definitional equality; no new scanner
probability estimate is supplied as a hypothesis.

AspisRR165TerminalEnd.lean:29 proves the pointwise inclusion

```text
ReusedAccept -> terminalResidual or TerminalArm or Collision
               or DuplicateHonestLeaf or Outside2.
```

Here terminalResidual is reused acceptance off TerminalArm and the other four
original exclusions. It can be larger than the old residual. Its mass bound
is proved anew through the chain above, rather than inferred from the old
residual bound. AcceptedReuse off collision is eliminated using the original
verifier-path/Merkle-binding theorem, as in round162.

At166, `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse` proves

```text
weakMass(erase T) <= mass(FreshKS)
  + (Q_H + Q_S + 1111) * C(264,22)/C(262144,22)
  + eps_terminal + collisionEps Q + duplicateEps N + eps_outside.
```

Its missing hypothesis is only
`TerminalMissingTarget T D eps_terminal := mass T (TerminalArm D) <= eps_terminal`.
AspisRR165TerminalAverage.lean proves the averaged form. This establishes that
the consumer does not use the stored-only part, even when that event occurs.
It does not establish the original raw MissingTarget or its averaged version.
Round164.terminal_bound already has exactly this terminal mass as its left
side, conditional on its explicitly unconstructed attachments; its receipts
are reused without recompilation.

## Hypotheses and remaining obligations

Both END forms retain the original experiment parameters and all operational
premises: ChronologicalProviderFixed; ConditionalTableLawFixed for the
simulator family; SourceOpeningBudget; HonestRunsClassified for all evaluated
oracles; first-read budget Q; hashCalls budget Q_H; samplerReads total Q_S;
and FreshSaltInventory with its injective salt addresses and saved-coordinate
census. The one-owner bound is derived exactly as in round162. OutsideTarget
and the appropriate missing-event mass target remain explicit target hypotheses.
The averaged forms retain the one finite external tape and its original
Fintype/Nonempty instances. No submission/query inventory or routing premise
is added. The statements artifact lists every local helper and intermediate
hypothesis in full; the original named hypotheses retain their prior
justifications and real-source attachment obligations.

FreshSaltInventory and salt_log_law concern salts at fixed derivation
addresses. They do not identify the adaptive salted-leaf answer inventory or
prove publication/cache blindness. No independence claim is inferred from
pre-sampling. The exact general missing formula is not proved in this round.

Exact stopping point: a label-level decision for (1)/(3), namely a proof of
accepted stored-window routing or an accepted submission with a hidden stored
label absent from every issued input. Whole-wire non-issuance is not that
counterexample. The consumer no longer needs the stored-only event, as proved
above, but that does not retrospectively prove the wider event's routing or
probability bound.

Out of scope: adaptive label transport for the terminal arm and
TerminalTransport (next round); OutsideTarget (11); FreshKS; the real program;
any bit figure. Honest-source, wallet and simulator-to-real attachments remain
open. No emitted declaration, Rust source, earlier theorem or earlier premise
is changed.

## Evidence

RR-LEAN-ROUND165-RECEIPTS.json records 22 distinct capped X20 attempts:
19 clean exact-source module compiles, including the final audit, and three
failed changed-source elaboration attempts. The final audit rr-r165-audit-1
at 2a40383240b exits0 in1.44s, peak RSS4447160KiB, swap0. All44 public theorem
axiom outputs contain only propext, Classical.choice and Quot.sound; some use
a subset. The six private helper proofs are included in those dependencies.

The failed attempts were rr-r165-end-1 (using an unfolded acceptance event
inside the indicator split), rr-r165-routing-1 (sampler constructor and local
syntax cases), and rr-r165-sum-1 (the local and original scanner definition
names). The replacements use residual equality, complete sampler cases and
explicit scanner definitional equality. No memory failure occurred.

Every attempt checked HOLD and used one scope, MemoryHigh6GiB,
MemoryMax8GiB, MemorySwapMax0. Maximum measured RSS4568208KiB; all swaps0.
The pinned X20 dependencies and overlay were reused by reference. No unchanged
compile, package-wide replay, Rust gate, Aeneas replay or SBF build ran.
RR-LEAN-ROUND165-LEAN-PATH.txt has sha256
`d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`.
Every compile receipt records its committed source hash and revision.

Reused evidence: RR-LEAN-ROUND158-RECEIPTS.json for the accepted witness;
round133 and round153 receipts for the unchanged window kernels and event
transport; RR-LEAN-ROUND160-RECEIPTS.json for fixed-address pre-sampling;
RR-LEAN-ROUND162-RECEIPTS.json for accepted-reuse binding and endpoint;
RR-LEAN-ROUND164-RECEIPTS.json for the conditional terminal bound.
The initial merge of origin/future-version was already up to date at
de13e138583. Final integration merged origin/future-version2f53b11f599;
that merge changes no source or environment, so the exact-source evidence is
retained. Mac free space was checked before every commit and stayed above
5GiB. Source was committed before each compile.

landing check exits 0

Status: target not yet established.
