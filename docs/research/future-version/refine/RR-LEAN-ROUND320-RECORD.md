Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved. Compiled honest-call charge: `c_h = (16365/100000)/2^100 = 0.16365/2^100`.

Round 319, `1866ca8e70d`, is accepted as partial. Its record, scope and statements were read first; no round-320 record existed. `origin/future-version` was fetched and was already merged. Earlier Lean sources are unchanged. This round delivers the node-parameterised execution, its previous-format instances, the unconditional sharp route bound and a numerical bound for the concrete separated KS campaign. It does not establish `RR_end_NK` or the terminal consumer.

Lead reading of round 319: **7424.5 is not a property of the system.** The coefficient arises because that model's honest prover builds its Merkle tree using `Fixed.nodeAddress` while its verifier uses `decision separatedNode`. The 262143 previous-format internal-node reads are not dead for the new decoder. An honest prover at the item-29 format hashes its tree using the new node input. The fallback therefore bounds a mixed model that is not the protocol; it is not a redirect-resistance figure. Under owner decision 34, a charge above one unit fails the required work line. The fallback does not meet that contract, and no figure is claimed from it.

Owner decision 34, 25 November 2026: each observed honest spend counts as one unit alongside each adversary hash query and submitted proof. The count remains `Q_H + k + n`. No existing definition of t is changed.

U1: execution port delivered; classification and observer transport remain open. `AspisRR320Tree.lean` parameterises tree values, issued logs, oracle programs, build witnesses and structured events. `item29Node` is exactly `RoundKS9.nodeC 0xFF`; `item29_node_eq` relates it to `RoundKS23.node`. Injectivity, length 66 and unconditional decoder separation are proved by the existing layout/authentication results. `indexedValue_salt` identifies the recursion with the salt lane's node-parameterised tree value; no privacy adapter was copied or awaited.

`AspisRR320Replay.lean` parameterises frame interpretation, event reads, event steps, structured execution and replay, and also `frameFor` and `queryEvent`. This last pair matters: using the previous frame-recovery helper inside a newly hashed tree would retain a previous-grammar dependency in the private execution. The parameter now reaches that helper as well. `AspisRR320Honest.lean` ports the completed tree run, joint log/run/finish/program/code, published wrappers and `callCodeN`. `joint_eval` (`:81`) proves the program's issued log and returned replay at an arbitrary node function. The published wrapper adds no reads. Explicit `_old` lemmas identify these definitions with their existing instances at `Fixed.nodeAddress`.

`AspisRR320Model.lean` instantiates the existing generic decision-parametric game, counted segments, origin segments and structural ask count with the new code. It defines the ported `genNK`, `prodNK`, `originProdNK` and `AdvBudgetNK`; the old instances and origin erasure are proved. The budget still counts only ASK-constructor and submitted-program reads, at the execution's actual node and decision parameters.

The generic/property distinction and every previous-format dependency in the honest stack are listed in `RR-LEAN-ROUND320-SCOPE.md`. Evaluation, recovery, lengths, replay/cache accounting and campaign telescoping are generic in the node function. The new input's separation is used for zero route weight; injectivity is the authentication property; its length distinguishes it from the leaf input and other widths. The old receipt, observer and honest-classification declarations have not been silently applied to the new execution. Their port is part of the remaining U4 work.

U2: `c_h = (16365/100000)/2^100` compiles.

The literal statement that every tree read is a nodeC input is false because the tree also reads its leaves. `not_all_tree_reads_nodeC` (`AspisRR320Route.lean:55`) compiles that counterexample at height zero. The corrected unconditional statement, `indexedLog_class`, is: every tree read is a salted-leaf address or an input of the chosen node function. This introduces no premise. `indexedLog_dead` (`:64`) proves every item-29 tree read decoder-dead at every table: leaves by the existing leaf shape, internal nodes by nodeC separation and the final decoder's success-domain equality. `indexed_route_zero` (`:76`) is unconditional, with neither NodeInert nor coverage assumed. The direct universal rejection proof is stronger than a covered-table application of `NodeInert_NodeDec`.

`call_route_sharp` (`AspisRR320Route.lean:116`) charges exactly one 72-frame chain per call, at most c_h, with dead challenge and leaf suffixes. `AspisRR320Accounting.lean` ports exact-once telescoping and structural ask accounting to the node-parameterised execution. It reuses the generic occurrence-replay facts, rather than cancelling repeated executions by an assumed equivalence. `routeMass_sharp` (`AspisRR320Campaign.lean:53`) proves, for arbitrary tape, adversary term, decoder and fallback,

    routeMassDec NodeDec D
      (originProdNK item29Node tape C D (decision separatedNode) fallback) k
      <= n * ((16365/100000)/2^100).

U3 partial: the numerical KS campaign bound is delivered; `RR_end_NK` is not. `campaign_bound_NK` (`AspisRR320Bound.lean:66`) bounds the concrete ported `nodeCampaignWin` by

    (0.028321875*Q_H + 0.152*k + 0.16365*n + 0)/2^100
      + 12 * B^2 / 2^256,
    Q = Q_H + 786507*n + (k+1)*1111,
    B = Q + (k+1)*1111.

The collision expression is proved equal to the original two terms, `6*B^2/2^256 + kappa(B)`. `total_reads_le` (`AspisRR320Reads.lean:85`) proves the displayed Q bound from the structural ask budget. `call_read_count` and `call_with_sampler_read_count` prove 524362 call reads and at most 786507 reads including that call's 262145-read sampler. Previous verifier passes are included conservatively in Q. No independent total-read-budget premise remains.

`campaign_work_bound_all` (`AspisRR320Num.lean:59`) proves `nodeCampaignWin <= (Q_H+k+n)/2^100` for all count values, using the same ask budget and injective-tape case. The proof compares the affine and collision expression for positive work at most 2^100, uses the probability cap for larger work, and proves zero for an empty zero-work campaign. The range restriction occurs only in the intermediate arithmetic lemma, not in this campaign corollary. This is a statement about the specified model campaign observable; it is not the missing freshness or terminal-arm theorem and is not a system security claim.

The following table is fully numerical. The probability bound is `(affine units + collision units)/2^100`. The three equalities are compiled as `table_zero_honest`, `table_one_honest`, and `table_large` (`AspisRR320Num.lean:83`, `:87`, `:91`).

| (Q_H, k, n) | Q | B | Affine units | Collision units | Work units |
|---|---:|---:|---:|---|---:|
| (0, 1, 0) | 2222 | 4444 | 0.152 | 12 * 4444^2 / 2^156 | 1 |
| (0, 1, 1) | 788729 | 790951 | 0.31565 | 12 * 790951^2 / 2^156 | 2 |
| (2^40, 2^20, 2^20) | 1925388960855 | 1926553929902 | 31140561865.9328 | 12 * 1926553929902^2 / 2^156 | 1099513724928 |

U4 open. `campaign_marked_boundary_separated` (`AspisRR320Boundaries.lean:96`) supplies the matching ported campaign entry, ordered marked prefix, input and verdict. Per-submission freshness equivalence, the summed comparison with selectedFreshScore, the new-grammar observers/classification and all five terminal-consumer ports remain unproved. No previous-execution result is substituted for these obligations. The older `Round47` observers interpret erased node frames through the previous input; the new replay interpreter does not by itself transport those observers. `RR_end_NK` is not introduced under a different observable.

U5 performed last, compile-free. The scope file audits the proved frontier `campaign_work_bound_all`, since the requested final theorem does not yet exist. The new execution and numerical campaign proof do not use previous-format node inputs or decisions; direct mentions in the new sources are confined to explicit old-instance lemmas that the frontier does not use. Imported historical modules retain old definitions. The scope lists the unused salt-interpreter helper and the unported receipt/observer stack as explicit exceptions to any broader import-cone claim. No format closure is claimed for the missing terminal theorem.

Hypotheses: the endpoint retains only `AdvBudgetNK item29Node C D (decision separatedNode) Q_H`, universally a structural ask-read budget over injective tapes, and the chosen tape's injectivity. Both are the named count-budget/tape case from the brief; neither constrains adversary submissions or query contents. Decoder, fallback, tape, oracle, histories, salts and base leaves are ordinary parameters. Generic helper premises are local sample/call/pass read bounds or route bounds, all discharged for the concrete endpoint. Prefix helper hypotheses identify genuine prior indices, inputs and verdict counts. Instance lemmas have no execution-equivalence hypothesis. No new trust fact or target premise is introduced. Every full theorem statement, with file and line, is in `RR-LEAN-ROUND320-STATEMENTS.md`.

Validation: 32 focused capped X20 attempts; 12 current-source modules have exit-0 receipts, with the accepted axioms propext, Classical.choice and Quot.sound or a subset. All attempts, including elaboration failures, are in `RR-LEAN-ROUND276-RECEIPTS.json`; each records the module and source sha256, source revision, attempt, exit, wall time, peak RSS, swap, cgroup cap, axiom output, and ordered relative LEAN_PATH. The committed path list is `RR-LEAN-ROUND320-LEAN-PATH.txt`. Each scope used MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Peak RSS across attempts was 4506936 KiB; swap was zero. No memory-killed attempt, raised Lean limit, unchanged-source retry, package replay or repeated full regression occurred. The frame-recovery extension changed a dependency and was followed by current-source dependent compiles. Existing unchanged evidence was reused. All started jobs completed; no background job remains.

Stopped after the execution port, U2, the U3 numerical campaign sub-result and U5's frontier audit. Next: parameterise the structured observers and receipt/classification lemmas, prove their honest-execution instances, then establish the per-submission and summed freshness comparison and port `RR_end_NK` and the terminal consumer at the separated decision. The real program and any bit figure are out of scope.

landing check exits 0.

Status: target not yet established.
