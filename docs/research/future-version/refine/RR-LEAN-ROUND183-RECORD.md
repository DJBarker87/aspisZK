Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`.
Terminal-arm target: **not proved**. The round-183 deliverable, the identification of the original interleaved product with the two-root boundary and its uniform inventory, is **not delivered**. A conditional reduction and a marginal-only kernel are proved.

# Round 183 record

## Established scope and stopping point

`terminal_le_view_reference` (`lean/refine/AspisRR183Reference.lean:93`)
integrates round 182's pointwise terminal domination over the honest pair. For
every suffix `post` within the original first-read budget Q and distinct-window
budget W, every injective salt vector, every label vector and every `iv`,

    lazyMean (phaseProgram coins salt (capture ∘ post)) t (cleanSuffixScore labels iv Q)
      ≤ lazyMean (honestPair tape) t (viewReference coins salt labels post Q W).

The left side is exactly the inner term of `Round179.InterleavedKernelTarget`.
Collision stays inside `cleanSuffixScore` and nothing is normalized. The proof
rewrites the phase program to `twoCallProgram` (`staged_phase_law`), splits the
honest pair from the suffix (`lazy_bind`), and applies `suffix_score_at`
(`AspisRR183Reference.lean:58`), which is round 182's
`staged_terminal_capped_reference` read at the honest-pair view of a
completion. `viewReference` scores a view by the reference at a completion that
realizes it; it is a choice, and no claim is made that realizing completions
agree.

`interleaved_kernel_of_view_target` (`AspisRR183Reference.lean:157`) reduces
`InterleavedKernelTarget O iv W Q` to the Prop `ViewReferenceTarget`
(`AspisRR183Reference.lean:143`): the averaged honest-pair lazy law of
`viewReference` is at most `threeTerm W Q`, for every suffix. The Prop is
assumed nowhere in the round.

`abstract_three_term` (`AspisRR183Kernel.lean:159`), its first-read form
`abstract_first_three_term` (`AspisRR183PublicReference.lean:17`), the capped
form `abstract_budget_reference_three_term` (`:128`) and the form after two
roots and the public prefix `abstract_public_reference_three_term` (`:146`)
give the three-term estimate

    W*B/2^256 + Q*S/2^256 + Q*G/2^256

for an arbitrary finite private carrier `X` with an indicator `good`, label,
seed and guard coordinate maps `X -> State`, and any suffix. The only premise
on the coordinates is `SubUniform good ρ` (`AspisRR183Kernel.lean:18`): the
marginal of one coordinate on the points satisfying `good` is dominated by the
uniform law. No joint law, independence, bijection to `Fin M -> State` or
normalization is used; coordinates may repeat or overlap. There is no fourth
term; seed and touch guesses are separate summands, not part of Collision.
`sub_uniform_coordinate` shows the premise is satisfiable and
`abstract_recovers_reference` recovers round 177's `reference_three_term`.

## Remaining obligations for the identification

Stopping point: after `ViewReferenceTarget`. The remaining distance, with what
each needs:

1. Realizer independence of `referenceAt`: equal honest-pair views give equal
   references (roots, `publicBackground`, `fullDanger`). Needs agreement of
   `indexedValue`, `childGuards`, `semanticLog` and `saltAt` under a completion
   that preserves the honest-pair log, and injectivity of the public input
   encoding of a root.
2. Freshness marker through the domination: the original score is zero off the
   clean branch, and `clean_blocks_fresh` gives the markers there; the markers
   are needed on the trees-first form for `PartialTree.two_tree_law`.
3. Trees-first reorder. The lazy oracle law depends only on evaluation at
   completions (`cached_eval_transport`), so moving both tree samplings before
   the semantic phases needs no disjointness premise at the program level;
   disjointness enters only at the sampling step. Then `two_tree_law` at the
   installed table and round 182's public erasure give the boundary form.
4. Marginals: `SubUniform` for the label, seed, salt and left-child guard
   coordinates of the staged carrier. Installed leaves are label values under
   the injective branch. The sample carriers depend on the salt vector, so the
   private means are nested rather than a product; the kernel should be
   restated for a monotone additive functional that commutes with `lazyMean`,
   or the samples replaced by a non-dependent full-cell carrier with a
   forgetting map.
5. `ViewReferenceTarget`, then the numerical `chargedTerminal` bound and the
   one-epsilon END substitution. None of these is assumed here.

No counterexample is claimed and no earlier theorem or premise changed.

## Statements and hypothesis audit

`RR-LEAN-ROUND183-STATEMENTS.md` gives every definition and theorem statement
with file and line. All results are model theorems; none is a source-to-model
refinement or a composed security theorem.

- `capture_lazy`, `sub_uniform_coordinate`, `sub_uniform_restrict` and
  `abstract_recovers_reference` have only the displayed data and type
  parameters.
- `suffix_score_at` and `terminal_le_view_reference` take injectivity of the
  salt vector (the branch retained since round 174) and the original
  first-read and distinct-window budget premises of `InterleavedKernelTarget`,
  as in `staged_terminal_capped_reference`. They add no fresh-salt, freshness,
  blindness or adversary premise.
- `interleaved_kernel_of_view_target` takes `ViewReferenceTarget` for every
  suffix as its single premise; that Prop restates the open obligation and is
  not discharged.
- `sub_uniform_guess`, `abstract_guesses`, `abstract_fixed_windows`,
  `abstract_fixed_touch` and the three-term theorems take `SubUniform` for each
  coordinate map. This premise concerns single-coordinate marginals under an
  indicator and is satisfiable; it does not carry the estimate.
- `abstract_three_term` takes issued-length and window budgets at every
  completion of the base table; the first-read forms take the first-read count
  from the empty table and the distinct-window count, which the capped
  reference meets by construction (`reference_budgets`).

## Validation and receipts

The entry revision was `9c3a4a373b5ca7a41a8b65712e4a1b58219cb01a`, after
merging `origin/future-version`. This run records 20 attempts over four new
modules: 13 failed or superseded changed-source attempts and the final
successful compile of each module, including a 15-declaration axioms audit. No
unchanged compile was repeated. Only propext, Classical.choice and Quot.sound
occur in the final audit. All compiles used an 8 GiB cap and zero swap; the
maximum recorded peak RSS was 4518920 KiB. Source hashes of the final modules,
exact source revision, attempt names, exits, wall times, peak RSS, swap,
cgroup caps, axioms output and ordered relative LEAN_PATH entries are in
`RR-LEAN-ROUND183-RECEIPTS.json`. The committed path list is
`RR-LEAN-ROUND183-LEAN-PATH.txt`; its sha256 is
`d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`.
Existing dependency objects and rounds 177 to 182 evidence were reused. No
emitted-code or package-wide replay was run. Raised limits: none.

| Module | Successful attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| `AspisRR183Reference.lean` | `rr-r183-reference-7` | 0 | 0:01.66 | 4499584 | 0 |
| `AspisRR183Kernel.lean` | `rr-r183-kernel-10` | 0 | 0:02.13 | 4518920 | 0 |
| `AspisRR183PublicReference.lean` | `rr-r183-publicreference-2` | 0 | 0:01.85 | 4510424 | 0 |
| `AspisRR183Audit.lean` | `rr-r183-audit-1` | 0 | 0:01.43 | 4484468 | 0 |

The Mac free-space check exceeded 5 GiB before the commit.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.

landing check exits 0
