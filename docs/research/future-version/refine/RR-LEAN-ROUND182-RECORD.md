Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`.
Terminal-arm target: **not proved**. The full round-182 deliverable is incomplete.

# Round 182 record

## Established scope and stopping point

`joint_tree_public_factorization` (`lean/refine/AspisRR182Joint.lean:66`)
proves an exact joint boundary law: two independently sampled tree roots and
the complete public prefix move outside the private means. The private carrier
may contain the seeds, salts and eligible labels. Both partial-tree logs and
the initially installed table are erased from that public prefix by proved
frame separation. Arbitrary scores retain their private indicators, including
an off-Collision indicator; no good-branch normalization is used. The reference
prefix has only the two roots as parameters and issues the shared empty read
and both semantic transcripts. This is stronger than a marginal-root statement.

This theorem starts with both sampled tree caches installed at a public-prefix
boundary. It does **not** identify that experiment with the original
`Round179.productMean`, where sampler 0, tree 0, semantic 0, opening 0,
sampler 1, tree 1, semantic 1 and opening 1 are interleaved. Consequently the
requested product-score factorization in item (1) is not fully delivered.

`staged_terminal_capped_reference`
(`lean/refine/AspisRR182Stopped.lean:93`) proves, for every suffix,
that its original clean terminal submass at the retained boundary is dominated
by the full-guard event on the capped public-background reference. Its Q and W
are precisely the two original campaign budget parameters. The original
Collision exclusion remains on the full chronological log. Seed and touch
remain separate guards.

`retained_suffix_budgets` (`lean/refine/AspisRR182Stopped.lean:40`) proves both
budgets at **every completion** of the retained honest prefix, rather than
only at the original completion. `retained_prefix_replay` derives the needed
complete honest replay. `reference_budgets`
(`lean/refine/AspisRR182ReferenceBudget.lean:87`) proves the reference's first-read and
distinct-window counts are at most Q and W at every completion of any public
background. `campaign_reference_preserves`
(`lean/refine/AspisRR182TerminalReference.lean:44`) and `capped_hit_law` prove that
introducing the reference caps preserves the original suffix and its first
full-guard event under those same original budgets. A cap changes only the
reference; no adversarial submission or query predicate is assumed.

`public_reference_three_term`
(`lean/refine/AspisRR182TerminalReference.lean:59`) applies round 178's first-read
kernel to that independently sampled public reference:

    W*B/2^256 + Q*S/2^256 + Q*G/2^256.

There is no fourth term. This is a reference theorem; the original campaign
has not been substituted into it. The maps selecting its uniform inventory
coordinates are parameters of the kernel, not an assumed campaign law.

Exact next deliverable: rewrite the original interleaved product score into
the joint boundary form, retaining both chronological PartialFresh indicators,
the complete Collision indicator and the first guarded event. This must
account for both derivation samplers and both opening replays, and identify the
salt/eligible-label/remaining-child coordinates with the uniform reference
inventory. Then compose the proved terminal reference budgets and round 178's
kernel to prove `InterleavedKernelTarget`, use
`terminal_product_domination`, and substitute the terminal epsilon into
`RR_end_collision_partition`. None of these remaining joins is assumed here.
The numerical chargedTerminal estimate and the one-epsilon END theorem remain
open. No counterexample is claimed and no earlier theorem or premise changed.

## Statements and hypothesis audit

`RR-LEAN-ROUND182-STATEMENTS.md` gives every full theorem statement and its
file:line, plus the reference definitions. All results are model theorems;
none is a source-to-model refinement or a complete security theorem.

- `public_reads_bind`, `public_reads_law`, `public_cache_law` and
  `joint_public_factorization` use honest public-read grammar, table agreement,
  empty public cells and private honest-write classification. These are local
  structural helper premises, not transport or probability fields. The
  concrete grammar, staged-table absence and both partial-tree classifications
  are proved in `AspisRR182PublicPhase.lean` and discharged by the concrete
  joint boundary theorem.
- `private_not_public` takes only an honest frame classification, which is
  proved for sampled tree entries and reserved derivation/leaf addresses.
  `build_public_reads` uses the fixed public semantic row bound n <= 71.
- `root_mean`, `root_pack`, `arbitrary_trees_public_cache_law`,
  `two_tree_public_cache_law`, `joint_tree_public_factorization`,
  `semantic_public_reads`, `public_program_reads`, `public_program_eval`,
  `staged_public_empty` and `partial_tree_private` have only the displayed
  data/type parameters. Finite/nonempty carrier instances support uniform
  finite means; they carry no probability or independence conclusion.
- `inputQ_log` and `inputW_log` identify the exact old ledgers.
  `inputQ_mono` and `inputW_mono` take list-support inclusion for a purely
  arithmetic monotonicity lemma. `budget_reference_cap` takes the initial
  accumulated ledger bounds, discharged at the empty input list.
- `budget_reference_preserves`, `reference_preserves_budgeted_suffix`,
  `campaign_suffix_budgets`, `campaign_reference_preserves` and
  `retained_suffix_budgets` use only the named quantitative first-read Q and
  distinct-window W bounds. The counts start at emptyTable and include all
  verifier reads and tests of pre-sampled inputs.
- `eval_agrees_on_log` is a deterministic replay helper; its agreement premise
  is proved from the actual retained log in `retained_prefix_replay`.
  `capped_hit_law` takes the same two quantitative bounds at the current table;
  `retained_suffix_budgets` discharges them at the concrete retained boundary.
- `staged_terminal_capped_reference` additionally takes injectivity of the
  sampled salt vector, exactly the branch retained by rounds 174 to 181.
  It adds no fresh-salt, freshness, cache-blindness or adversary hypothesis.
- `budget_reference_three_term` and `public_reference_three_term` have no
  probability, budget or transport premises. Their private-coordinate maps
  are kernel data. No theorem asserts those maps are the original campaign's
  evaluated inventory.

## Validation and receipts

The resumed entry commit was `a9e898d782974ffac1e09ea735492d7995601c73`.
No round-182 compile receipt existed at entry. This run records 19 attempts:
12 failed changed-source attempts and seven final successful module compiles,
including one 33-declaration axioms audit. No unchanged compile was repeated.
The semantic proof's initial elaboration timeout was replaced by explicit
symbolic unfolding boundaries; no limit was raised.

All seven final modules compile in X20. Only propext, Classical.choice and
Quot.sound occur in the final audit. All compiles used an 8 GiB cap and zero
swap; maximum recorded peak RSS was 4505668 KiB. Source hashes, exact source
revisions, attempt names, exits, wall times, peak RSS, swap, cgroup caps,
axioms output and ordered relative LEAN_PATH entries are recorded per attempt
in `RR-LEAN-ROUND182-RECEIPTS.json`. The committed path list is
`RR-LEAN-ROUND182-LEAN-PATH.txt`; its sha256 is
`d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`.
Existing dependency objects and rounds 178 to 181 evidence were reused.
No emitted-code or package-wide replay was run. Raised limits: none.

| Module | Successful attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| `AspisRR182Audit.lean` | `rr-r182-audit-1` | 0 | 0:01.42 | 4483000 | 0 |
| `AspisRR182Joint.lean` | `rr-r182-joint-3` | 0 | 0:01.51 | 4498596 | 0 |
| `AspisRR182PublicLaw.lean` | `rr-r182-publiclaw-4` | 0 | 0:01.53 | 4499756 | 0 |
| `AspisRR182PublicPhase.lean` | `rr-r182-publicphase-3` | 0 | 0:01.61 | 4505668 | 0 |
| `AspisRR182ReferenceBudget.lean` | `rr-r182-referencebudget-2` | 0 | 0:01.63 | 4503968 | 0 |
| `AspisRR182Stopped.lean` | `rr-r182-stopped-4` | 0 | 0:01.53 | 4496872 | 0 |
| `AspisRR182TerminalReference.lean` | `rr-r182-terminalreference-2` | 0 | 0:01.53 | 4495760 | 0 |

The lead branch was merged before compiling and remains an ancestor. The Mac
free-space check exceeded 5 GiB before every commit. No key cleanup occurred.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.

landing check exits 0
