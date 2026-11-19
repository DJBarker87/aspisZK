Consumer: **Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse**.
**The terminal-arm target for every END adversary is NOT proved.**
Round 170 closes the statement-level collision question, proves terminal-boundary factorization for finite fresh parent frontiers and the private tree-cache component, and compiles an END composition with disjoint collision/terminal/outside charges. The complete campaign publication law and its every-adversary terminal epsilon remain open. This is a partial delivery of (1) and the terminal-boundary components of (2), not completion of (2) or (3).

All claims are MODEL results. No earlier Lean file, event, theorem or premise is edited. [RR-LEAN-ROUND170-STATEMENTS.md](RR-LEAN-ROUND170-STATEMENTS.md) gives every new theorem's full statement and source line. The only changed existing document is the requested appended Round 170 obligation list.

## Collision answer

**Yes for distinct hashed inputs with equal answers.** `BinCombinedMerkleCollision.Coll` abbreviates `BinRawByteCollisionTargets.event`, namely `hitsBad (AllAddressCollision.bad iv pred Q) emptyTable`. Besides the initial-state and five parsed targets, this event includes equality with an earlier distinct input's answer. `AllAddressCollisionTrace.outputs_injective` proves the converse exclusion on every consistent bounded log. `hashed_input_collision_included` applies it to the original END observation, deriving consistency from evaluation and using the existing first-read budget. It covers honest inputs as well as all other origins. No separate honest hashed-input birthday term is needed.

**Equal parent inputs alone are repeated inputs.** Their equality is not itself a distinct-input hash collision. For the round169 phenomenon the relevant witness lies earlier: equal child answers at distinct leaf inputs. `parent_alias_included` proves that inclusion for the original common-right-child construction. `equal_saved_labels_included` handles equal saved leaf labels at distinct logical coordinates in general: unequal leaf inputs give Collision directly; equal leaf inputs give DuplicateHonestLeaf, which is itself included in Collision under FreshSaltInventory and the existing budget. It uses actual honest saves and logged answers, not a constraint on submitted bytes.

`campaign_alias_paid` places round169's actual height-18, good-salt, zero-leaf-vector witness in the original round168 campaign's Collision event, for every private tape, submission parameter and decoder of that fixture. Its proof derives symbolic leaf-read coverage (`indexed_leaf_issued`, `campaign_leaf_issued`) and uses two distinct salted inputs. It does not normalize the height-18 tree.

There is an additional inclusion: `noninjective_answers_included` covers noninjective answers at distinct issued derivation inputs. `campaign_noninjective_salt_paid` instantiates it on the noninjective branch of round168's original staged END law. Thus round166's salt-vector exception is already contained in Collision when used in this END composition. The earlier scalar noninjective-salt bound remains true; no extra scalar is needed here.

`duplicate_included_collision` proves the inclusion for every END trace with FreshSaltInventory. Different logical coordinates receive different derivation coordinates; equal saved leaf inputs imply equal salts at those distinct logged derivation inputs. `duplicate_mass_one_collision` consequently bounds duplicate mass by the existing collision epsilon. This does not invalidate the sharper standalone duplicate estimate from round160, and does not remove the FreshSaltInventory attachment.

## Publication and terminal boundary

`ParentFrontier` is a structural Prop on honest input bytes: each frontier address is the parent encoder applied to its two honest children. It contains no probability law, suffix, submission, or blindness field. `cached_frontier` proves deterministic replay of installed answers. `finite_fresh_roots` then derives the independent product root law for any finite injective frontier from exact pre-sampling on the empty table. It generalizes round169's two-parent calculation without assuming a root law.

`frontier_write_shape` derives the child-window classification of every actual frontier write. `finite_frontier_terminal_boundary` combines that classification with the product root law for ANY suffix program, with all suffix logs and output retained in the score. The actual frontier cache is present on the left; the reference uses fresh product roots and an empty cache. The suffix may contain the terminal verifier. Distinctness is a condition on the sampled honest frontier inputs, not a restriction on the suffix and not a class-wide assumption discharged for the campaign. This is not a conditional uniformity claim after conditioning on the entire Collision complement.

`HonestTreeGrammar` names the existing honest tree program syntax. `tree_write_shape` derives a literal salt-or-child-window guard for EVERY private tree write by induction on height. `tree_guards_length` proves its symbolic census. `tree_terminal_cache` erases that actual private tree cache until the first such window, for ANY suffix, ANY score and ANY base cache. No transport certificate is assumed. `round168_tree_grammar` proves component membership for the actual round168 salt-parametrized tree programs. `round168_reply_factorization` proves that both actual campaign replies are exactly the fixed public-input/root constructor.

These are component facts. The guard list includes salts, internal answers and potentially opened values. It has not been reduced to the eligible unshown leaf coordinates of KnownLabel, and is not asserted to be an independent uniform label vector. The finite-frontier theorem does not replace the earlier tree, sampler and semantic-chain writes of the actual campaign by an independent reference cache. **The full campaign class and membership requested in (2) are not proved.** In particular, the component grammar membership is not promoted to that stronger membership.

## END accounting and hypotheses

`chargedTerminal D iv Q z` is TerminalArm together with the exclusion of Collision. `chargedOutside` is Outside2 together with exclusions of Collision and TerminalArm. `charges_disjoint` proves pairwise disjointness of these three charges. `events_charged_once` proves both event equivalence and exact equality of indicators for the original union of Collision, DuplicateHonestLeaf, TerminalArm and Outside2. `mass_charged_once` integrates that equality on the END experiment.

`RR_end_collision_partition` is a NEW conditional composition, not a modification of the named consumer. On the identical lazy-oracle campaign, with the same unrestricted adversary parameter, it proves

```text
weakMass(erase T) <= mass(FreshKS)
  + (Q_H + Q_S + 1111) * C(264,22)/C(262144,22)
  + eps_terminal + 6*Q^2/256^32 + eps_outside.
```

All current structural premises are retained: ChronologicalProviderFixed, ConditionalTableLawFixed, SourceOpeningBudget, HonestRunsClassified, first-read budget Q, hash-call budget Q_H, sampler total Q_S, and FreshSaltInventory. The residual estimate and accepted-reuse binding are reused from round165. The proof integrates a fresh pointwise inclusion; it does not subtract a collision allowance from an already proved scalar terminal bound. Duplicate, salt-alias and honest-label-alias witnesses are not paid a second time.

The remaining event premises of this new conditional theorem are `mass T (chargedTerminal D iv Q) <= eps_terminal` and the existing OutsideTarget. The first is explicitly **unproved in this round** for the requested every-adversary epsilon. It is not offered as a structural honest-code premise discharging that target. The theorem therefore does not have only outside epsilon left, and no new numerical round168 END instance is claimed. Round168's existing fixture-specific terminal and END bounds are reused unchanged and are not promoted to every adversary.

The generic inclusion lemmas use only actual read membership, address distinctness, honest-save coordinate inequality, answer equality, FreshSaltInventory where stated, and the existing bounded first-read premise. These are structural source-data conditions for the displayed inclusions. The campaign witnesses discharge their read and address conditions; the injective-salt premise of `campaign_alias_paid` names the good branch, while `campaign_noninjective_salt_paid` treats the other branch. The frontier helpers use the honest parent-encoder shape and injectivity of that frontier. The tree cache and reply-factorization theorems add no probability or adversary premise. Program, tape, decoder, oracle, score and public-data parameters are otherwise universally quantified.

## Exact stopping point

1. (1) is proved: the honest equal-answer collision and the round169 witness are already charged. The duplicate and noninjective derivation-salt exceptions are also covered under the displayed END source/budget conditions.
2. Terminal-boundary components of (2) are proved: arbitrary finite fresh parent frontiers, arbitrary terminal suffixes, private-tree cache guards, actual tree-syntax membership and both campaign reply projections. The joint publication/reference-cache law through all interleaved calls remains open.
3. The window/seed bound has not been transported from that joint law to chargedTerminal or raw TerminalMissingTarget/AverageTerminalMissingTarget for every adversary. The required honest eligibility census and secret-independent reference suffix are not supplied. The one-outside-epsilon END theorem and its requested round168 instance remain open.
4. The exact disjoint accounting is compiled for the actual END event union. A claim that the pending window and seed estimates bound its terminal partition is not made.

Next deliverable: prove the joint honest-DAG publication/cache law, with aliases assigned to Collision before integration, and identify the KnownLabel-eligible hidden-coordinate census on that same experiment. Then apply the stopped window and seed kernels and substitute their result into the compiled collision-partition END theorem.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.

## Evidence

[RR-LEAN-ROUND170-RECEIPTS.json](RR-LEAN-ROUND170-RECEIPTS.json) records 16 focused attempts: seven final successful modules, including the combined audit, and nine failed changed-source attempts. Every final source hash has a clean X20 receipt. [RR-LEAN-ROUND170-LEAN-PATH.txt](RR-LEAN-ROUND170-LEAN-PATH.txt) records the ordered path; its sha256 is d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0. Only propext, Classical.choice and Quot.sound appear in the final 24-declaration audit.

The audit attempt rr-r170-audit-1 exits 0, wall 0:01.43, peak RSS 4467056 KiB, swap 0. Maximum peak RSS across all attempts is 4497992 KiB; every swap measurement is zero. Each launch uses HOLD gating and one capped scope with MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0. The six proof modules were compiled independently before the combined import/axiom audit. Earlier compiled dependencies were reused by reference. No unchanged compile or package-wide replay was run.

origin/future-version was merged first at d581e38f70e. Free space was checked before each commit, including the merge, and stayed above 5 GiB. All compiled sources were committed before launch. Failed source versions and their axiom outputs are identified separately in the receipts; no cap was raised.

landing check exits 0

## Collision and birthday accounting

The table distinguishes the new conditional partition END bound from standalone predecessor bounds and the still-pending terminal estimates. Zero additional coefficient means event inclusion, not an omitted exception.

| Term | Event charged | Theorem charging or including it | Already in another row's event? |
|---|---|---|---|
| `6 Q^2 / 256^32` | Original `BinCombinedMerkleCollision.Coll iv Q`, on the complete END run | `Round159.collision_target`; `RR_end_collision_partition` | Primary collision charge, used once |
| `C(N,2) / 256^32` duplicate leaves | `Round67.DuplicateHonestLeaf` | Standalone: `Round160.duplicate_target`; inclusion: `duplicate_included_collision` | Yes, in Collision under FreshSaltInventory and Q; additional coefficient zero in the new END bound |
| `C(N,2) / card State` noninjective salts | Noninjectivity of the staged derivation-answer vector | Standalone: `Round166.noninjective_salt_bound`; actual END inclusion: `campaign_noninjective_salt_paid` | Yes, in Collision at the distinct derivation reads; additional coefficient zero |
| Round169 honest-parent alias, `1/2^256` for its named pair | Equal child labels giving repeated parent input bytes | Pair calculation: `Round169.honest_parent_alias_mass`; inclusions: `parent_alias_included`, `equal_saved_labels_included`, `campaign_alias_paid` | Yes, Collision directly or duplicate leaves already in Collision; additional coefficient zero |
| Seed guessing, `Q*S/2^256`, with `S=2` for round168 | A secret-seed decoder hit in the stopped reference suffix | Reference: `Round168.reference_derivation_bound`; END terminal attachment pending | No general containment asserted; a future terminal charge must be restricted off Collision |
| Window estimate, `64*(C_H+k*C_V)*B/2^256` | Eligible hidden-label window, including terminal verifier inputs | Reference kernels: `Round133.stopped_compression_kernel`, `Round167.reference_window_bound`; END attachment pending | The composed first-bad union must avoid overlapping seed/window charges; not proved for the campaign |
| Initial-state and five parsed-target coincidences | The other branches of `AllAddressCollision.bad iv pred Q` | `BinRawByteCollisionTargets.mass`, `Round159.collision_target` | Already in the primary Collision row; no separate term |

Compiled accounting statement: [AspisRR170Partition.lean](../lean/refine/AspisRR170Partition.lean), `charges_disjoint`, `events_charged_once` and `mass_charged_once`, with the full quantified hypotheses in [RR-LEAN-ROUND170-STATEMENTS.md](RR-LEAN-ROUND170-STATEMENTS.md), proves on each original run and after integration:

```text
C union Duplicate union Terminal union Outside
  = C disjoint-union (Terminal intersect not C)
      disjoint-union (Outside intersect not C intersect not Terminal)

mass(C union Duplicate union Terminal union Outside)
  = mass(C) + mass(chargedTerminal) + mass(chargedOutside).
```
