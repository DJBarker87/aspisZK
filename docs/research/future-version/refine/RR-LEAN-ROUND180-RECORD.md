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

Source merge: `7cb7f62f572bfc0c992d5d521c305efea81dd9ad` merged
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

## Source revision correspondence

Receipts retain the exact compile-time revisions. Correcting the initial
merge message recreated its descendants with identical trees. Every source
hash in the receipts has been verified at the corresponding revision below;
no compile was repeated for this message correction.

| Compile-time revision | Corresponding revision |
| --- | --- |
| `bc778d9da63c8ead58b4d7a9a5c4c225d1150064` | `c0b4c493c8fb39504e385725330230b4b54d6c79` |
| `a0b4e5edad4b93772ffe94df206c1c8b1a3f4e80` | `f1cf6f4c40cbd8b981022d8650ee3cc92d95d45a` |
| `c3c2522c24658d6d5a8ad3199ff7e203c784eecc` | `9964b04e8518eef5e6b25eaaf091fe6f3bfee0c5` |
| `c081f10b63d6d30f023c8fcf81e1ec9e201458f7` | `0ab13bc960cff027c90bb6fddefcca35ba0dd20d` |
| `1ebfaffde698526d48768e1e580241649dedb70e` | `18c8672c38f7c0eb76446bcfdd7da9983777516f` |
| `e9a8b88ac6864c182666d9f4e06cd509daca382e` | `50e88f3ad7c50297616dce490b46c77963841b61` |
| `f7b89ae07f507458ff7a2ac9ba98a098cb9fe4a7` | `858356e06d73f43e80221e90b16a7cb9526b12d7` |
| `b227ba42b85330ae6e02f544be8171f53fbb14e7` | `09730ad45dcd3ca0bf9a20794af9783aaf164b9e` |
| `8d4a6a10b442eba93807efca03347eba81625222` | `7450fd9707fff373e9043060b763ea4eb79e57d5` |
| `b11d06e268454010f7a8930da45f94597c25ad6e` | `21a8010ca17383d27f6d184688a6ef662cf02565` |
| `513e1de32fa493bbe58ac09faa6b3f0e073e5515` | `78bede8a859fc0f1832172ba99b57f5605981047` |
| `b53c5e2cce7e476755e93bfd360f1300f0bc85a8` | `140cdbe03c53307b70c87634a3eff186158c4165` |
| `7a4a61380b9ee02aa7f1c75dfe5e2da5d6c9091e` | `88d562e906fa564769001236358cb579b6674584` |
| `24ebd595d1fb17a77e752e51d5c0e6b51092a23c` | `bd54ecfc9ef45c35e1bb1073f98623ce3e788840` |
| `983c3911c613146af19676633d8ef4838c3a671c` | `68214b34e1b8fc6a49943dc7d72459898125edf8` |
| `e99a8f2faab619b19894a4de33ca6cf459fb1cc6` | `c8919f6b45c675f00532a58e403596ddc7be7b0a` |
| `acaf5f80409ba9e575447f7bb5ed2783dd03c846` | `6ad66b5cbf40390f03858d8c8ffc3160110eebd2` |
| `c1b0d46634f62604caa22bc1a79e9d211f88f97a` | `1d9aa3aa7913f3f85a79d327aa386417416a32ce` |
| `bdce0123abd7c6cc52974df93b386b3805aa8755` | `d2aebd51f1f575a06b4bcfb0831fbada379feb10` |
| `e6a2cf13849e02962d25b7ec294204632fb7d77c` | `84859fb2d8c5bff90975a0808ee7494ab860a11b` |

landing check exits 0

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.
