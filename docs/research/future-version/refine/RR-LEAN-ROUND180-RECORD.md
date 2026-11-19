Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`.
Terminal-arm target: **not proved**. This is a partial deliverable: the exact
`Round179.CleanPhaseJoin` is proved; `Round179.InterleavedKernelTarget` and
the numerical END substitution remain open.

# Round 180

## Established claims

- `Round180.clean_phase_join`, `lean/refine/AspisRR180Join.lean:131`, proves
  `CleanPhaseJoin O iv Q` for every output type, IV and query budget. The
  coin value, injective salt vector, eligible-label vector and suffix are
  universally quantified exactly as in Round179. The only suffix premise
  is the original universal first-read budget. No premise is changed.
- `clean_original_product`, `lean/refine/AspisRR180Product.lean:16`, composes
  that theorem with the existing phase equality and in-place product law.
  It identifies the original two-call program's clean suffix score with
  `Round179.productMean`, for every suffix. Both chronological tree
  indicators, the intervening cache, semantic phases, samplers, public
  empty-cell reads, opening replays and captured suffix are retained.
- `clean_average_product`, `lean/refine/AspisRR180Product.lean:33`, gives the
  same identity after averaging honest coins, salts and eligible labels.
  The noninjective-salt branch is still zero. Nothing is normalized.
- `terminal_product_domination`,
  `lean/refine/AspisRR180Terminal.lean:178`, and
  `average_terminal_product_domination`, :201, connect the original END
  campaign's charged terminal mass to that clean product score. These hold
  for every submitted `f` and decoder in the existing Round168 campaign.
  They do not establish a numerical bound or an arbitrary adaptive suffix
  mass bound. The universal suffix identity is the separate theorem above.

All are model theorems. None establishes refinement of the real program.
The complete statements, source locations and individual scopes of every
new theorem are in `RR-LEAN-ROUND180-STATEMENTS.md`. That file also expands
both original Round179 target definitions and their score definitions.

## Proof and hypotheses

The original Collision exclusion and first-read budget imply local output
injectivity on the two tree logs. Injective salt coordinates distinguish
leaves within and across calls; the symbolic tree lemmas then distinguish
all tree input addresses. Transcript frame separation excludes semantic
reads from both trees. The sampler's tagged derivations and empty public
cell are separate from tree inputs. Both opening inputs belong to their
own first tree. Consequently every uninstalled cell of the second tree is
absent even after the full middle phase. Installed cells keep their
completed-oracle values. These facts discharge both PartialFresh markers.

A five-block capture preserves the complete chronological view. Its bind
law moves the two derived markers from the complete score to their original
positions, giving CleanPhaseJoin. No tree recurrence is evaluated at height
18 during that composition.

| Theorem family | Hypotheses and justification |
| --- | --- |
| `clean_phase_join`, `clean_original_product` | Injective honest salt vector and the original first-read budget, exactly the named CleanPhaseJoin preconditions. Coins, labels, suffix, IV and Q are arbitrary parameters. |
| `clean_average_product` | The same original budget for every coin value. Injectivity is tested inside the salt average rather than assumed globally. |
| `clean_blocks_fresh` | The same injectivity and budget, plus the original clean-event branch. The branch is discharged when the clean suffix score is nonzero. |
| Frame and tree helpers | Exact syntax, membership, coordinate bounds and local output injectivity. Sampler/semantic classifications are proved from the existing grammar; tree injectivity is derived from the original clean branch in `clean_blocks_fresh`. |
| Cache and capture helpers | Consistency, absence, distinctness, table agreement or pointwise score comparison for the generic mathematical implication being proved. Their concrete uses are discharged by evaluation consistency, frame separation and the proved terminal inclusion. |
| Terminal replay helpers | Consistent covering log and equality with the terminal verifier. Both follow from the existing campaign's actual-log theorem and reconstruction of the oracle from that log. |
| `terminal_product_domination`, averaged form | No new hypotheses. `f`, D, IV and the coin parameter are universally quantified; the existing campaign budget is proved, not assumed. |

No new hypothesis constrains submitted bytes or query addresses. No named
transport target is assumed. The new proofs do not use InterleavedKernelTarget
as a premise. No statement or premise in an earlier Lean file is changed.
No counterexample to either requested Prop has been established.

## Exact stopping point

CleanPhaseJoin is closed. After `clean_average_product`, the remaining
InterleavedKernelTarget is the estimate of the averaged `productMean` score
for every suffix satisfying the original first-read Q and distinct-window W
budgets, by

```text
W*524284/2^256 + Q*2/2^256 + Q*1048574/2^256.
```

That estimate is **not proved** here. The product expression still runs the
public and suffix phases on caches depending on the sampled salt, eligible
label and child coordinates. To apply Round178's reference kernel, the
public roots/background and suffix reference must be factored independently
of those coordinates until the full guard stops the execution. The original
first-read and distinct-window budgets must also be transported to that
reference. This round does not supply those steps.

Accordingly the every-adversary terminal-arm inequality and the substitution
into `Round170.RR_end_collision_partition` with only eps_outside left are
not delivered. The terminal product domination above is an inclusion and
transport, not the requested numerical terminal-arm bound. Seed and touch
charges have not been reclassified as Collision. The existing collision
partition and all earlier numerical results are retained unchanged.

Next deliverable: prove the full-guard reference/background factorization
and reference budgets for the averaged product expression, derive
InterleavedKernelTarget, then substitute its terminal consequence into END.

## Validation and receipts

Source merge: `3e01defc6ee2bda951071ab2a6b5faba906a4662` merged
`origin/future-version` before the new proof compiles.

Evidence: `RR-LEAN-ROUND180-RECEIPTS.json` records all 21 focused attempts,
including source hashes and exact revisions. The ordered search path is
`RR-LEAN-ROUND180-LEAN-PATH.txt`; its SHA256 is
`d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`.

| Module | Final attempt | exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| `lean/refine/AspisRR180Fresh.lean` | `rr-r180-fresh-4` | 0 | 0:01.61 | 4499148 | 0 |
| `lean/refine/AspisRR180Collect.lean` | `rr-r180-collect-4` | 0 | 0:01.68 | 4504820 | 0 |
| `lean/refine/AspisRR180TreeClean.lean` | `rr-r180-treeclean-2` | 0 | 0:01.69 | 4505244 | 0 |
| `lean/refine/AspisRR180Join.lean` | `rr-r180-join-5` | 0 | 0:01.58 | 4501332 | 0 |
| `lean/refine/AspisRR180Product.lean` | `rr-r180-product-1` | 0 | 0:01.57 | 4490768 | 0 |
| `lean/refine/AspisRR180Terminal.lean` | `rr-r180-terminal-4` | 0 | 0:26.19 | 6219732 | 0 |
| `lean/refine/AspisRR180Audit.lean` | `rr-r180-audit-1` | 0 | 0:01.41 | 4482012 | 0 |

All attempts used X20, MemoryHigh 6442450944, MemoryMax 8589934592 and
MemorySwapMax 0, with one scope at a time. Raised limits: none. The final
audit prints the axioms of every new theorem; all are subsets of propext,
Classical.choice and Quot.sound. No emitted external contract is added.

The unsuccessful concrete collected-view check (`rr-r180-collect-2`) was
replaced by generic phase composition in `collect_phase_eval`.
The unsuccessful terminal checks (`rr-r180-terminal-1` through -3) reached
the per-process kernel memory limit. They were replaced by separate generic
log projection, replay, clean-score and window-inclusion lemmas in the final
terminal module. No larger cap or declaration limit was used. Ordinary
elaboration failures and their revisions are also retained in the receipts.

Only the changed modules and one final declaration audit were compiled.
Existing X20 dependency objects and earlier accepted evidence were reused.
No unchanged successful compile or package-wide regression was rerun.
Disk space was checked before every commit, including the initial merge;
every check exceeded 5 GiB.

landing check exits 0

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.
