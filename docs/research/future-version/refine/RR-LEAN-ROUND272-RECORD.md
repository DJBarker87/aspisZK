Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. Terminal-arm target: not proved.

Round 272 proves a model-level cut and one direction of reuse-event preservation. It does not prove a source-to-model refinement or the campaign bound. The real program and any bit figure are out of scope.

`AspisRR272Cut.lean` defines `cut : List KBlk → List KBlk` by retaining blocks through the last submission. Its theorems are:

- `cut_nil : cut [] = []` (line 16).
- `cut_filter (bs : List KBlk) : (cut bs).filter KBlk.isSub = bs.filter KBlk.isSub` (line 18), preserving all submission blocks in order.
- `cut_no_sub (bs : List KBlk) (h : bs.filter KBlk.isSub = []) : cut bs = []` (line 30); `h` describes the no-submission case.
- `cut_tail (bs : List KBlk) : ∃ tail, bs = cut bs ++ tail ∧ tail.filter KBlk.isSub = []` (line 39), exhibiting the removed suffix.

`AspisRR272Events.lean:7` proves `cut_ends (bs : List KBlk) (hne : cut bs ≠ []) : ∃ pre b, cut bs = pre ++ [b] ∧ KBlk.isSub b = true`; `hne` selects the nonempty case. Together these establish the requested cut. No premise constrains adversary choices.

`AspisRR272Reuse.lean:8` proves `reusedK_append (bs tail : List KBlk) (i : Nat) : ReusedK bs i → ReusedK (bs ++ tail) i`. Line 16 proves `reusedK_cut_to_full (bs : List KBlk) (i : Nat) : ReusedK (cut bs) i → ReusedK bs i`. The only event hypothesis is the antecedent itself. These do not establish the reverse implication, preservation of the other events, or score equality.

Remaining in order: prove full-to-cut event preservation and the FreshKS sum equality; construct prodNK with submission, answer and cut-read correspondence and its adversary-read bound; define the split campaign premise and state its pointwise step. No split premise has been introduced. The terminal target remains open.

X20 receipts: source revision `d155d3f0d73d668ce18e065079a6ab423405c9de`; path-list sha256 `f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2`. Ordered LEAN_PATH: `p0/rr/objs-x20`, `p0/rr-ks/objs-x20`, `p0/rr-salt/objs-x20`, `p0/rebuild-x20/round8/out`, `p0/rebuild-x20/round7/bound/out`, `p0/rebuild-x20/round6/bound/out`, `x20/joint/out`, `x20/aeneas-objs`, `x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean`, `x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean`, `x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean`, `x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean`, `x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean`, `x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean`, `x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean`, `x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean`.

- `docs/research/future-version/lean/refine/AspisRR272Cut.lean`; source_sha256: `c89160ad0986584bcba9eeb5667b503ecf802ee61b14ec94bc933f48dbf47371`; attempt `rr272-cut-7`; exit: 0; wall 1.97 s; peak RSS 4793336 KiB; swap 0; cgroup cap 8 GiB. #print axioms: `cut_nil depends on axioms: [propext, Classical.choice, Quot.sound]`; `cut_filter depends on axioms: [propext, Classical.choice, Quot.sound]`; `cut_no_sub depends on axioms: [propext, Classical.choice, Quot.sound]`; `cut_tail depends on axioms: [propext, Classical.choice, Quot.sound]`.
- `docs/research/future-version/lean/refine/AspisRR272Events.lean`; source_sha256: `45442c450fbdc5ec3a47347cedfd58402d6aacae9bd121dbbed134b433ab24dd`; attempt `rr272-events-3`; exit: 0; wall 1.75 s; peak RSS 4790784 KiB; swap 0; cgroup cap 8 GiB. #print axioms: `cut_ends depends on axioms: [propext, Classical.choice, Quot.sound]`.
- `docs/research/future-version/lean/refine/AspisRR272Reuse.lean`; source_sha256: `0366e40b8bf588313c4d25c5ca87875e0687aa5d94c13f47a18bd0cd01c23279`; attempt `rr272-reuse-2`; exit: 0; wall 1.82 s; peak RSS 4790364 KiB; swap 0; cgroup cap 8 GiB. #print axioms: `reusedK_append depends on axioms: [propext, Classical.choice, Quot.sound]`; `reusedK_cut_to_full depends on axioms: [propext, Classical.choice, Quot.sound]`.

Earlier attempts did not establish results: `rr272-cut-1` exit 127, `rr272-cut-2` through `rr272-cut-6` exit 1, `rr272-events-1` and `rr272-events-2` exit 1, `rr272-reuse-1` exit 1. The first two exposed launcher/toolchain selection, the next two missing read-only dependencies, and the others proof errors corrected in later sources.

Landing check exits 0.
