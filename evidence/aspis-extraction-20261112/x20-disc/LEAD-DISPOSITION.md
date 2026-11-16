# X20-DISC: lead disposition of the G-inventory result (16 November 2026)

Status: target not yet established. Tool record by the one-transaction lead (zk-73). Nothing proved.

## What failed and why

The lead's brief required G-inventory to compare each program's environment under the patched library with the same
environment under x3's cached library objects. That baseline was mis-specified. x3's objects were built by `lake`.
The patched objects were built with the X7 per-module recipe (`lean -j1 -M7000 -DElab.async=false`). These two
recipes number eight auto-generated auxiliary lemmas differently.

The lane's control isolates the cause. It rebuilt the UNPATCHED library with the same recipe at `W/x20/unpatched-control`,
attempt X20-control-01:
- cached x3 objects compared with the fresh unpatched control (host-record/cached-old_to_fresh-unpatched.tsv) differ in
  exactly 8 removed and 8 added constants. These are `Aeneas.Discriminant.Test.…{Foo,Foo1,Foo2,…}.read_discriminant._proof_3/_proof_4`
  becoming `_proof_1/_proof_2`, with pairwise equal printed types (host-record/library-aux-renumberings.tsv);
- the fresh unpatched control compared with the patched library (host-record/fresh-unpatched_to_patched.tsv) differs in
  exactly the 4 renamed library-test Discriminant instances;
- the program inventories against x3 (host-record/inventory-differences-{verifier,pool}.tsv) differ in 43 and 39
  constants respectively. These are 31 or 27 renamed program instances, plus the 4 renamed library-test instances,
  plus the same 8 auxiliaries. No other constant differs, and no AspisX1 or AspisX2 constant other than a Discriminant
  instance changes.

So, against a baseline built with the same recipe, the patch changes only Discriminant instance names. The 8
auxiliaries are a build-recipe artefact, confined to the library's own test namespace. No landed proof module names
anything in `Aeneas.Discriminant.Test`: `git grep` on future-version `docs/research/future-version/lean` finds 0 hits.

## Disposition

G-inventory is re-baselined to the same-recipe unpatched control. This corrects the brief; it does not waive the gate.
Under that baseline the gate PASSES on the lane's recorded data: the instance-only differences are listed in
renamed-verifier.tsv, renamed-pool.tsv and collision-renames.tsv. Every generated `read_discriminant` constant and the
class projection keep their names and printed types. The other gates passed as recorded: G-diff (one hunk), G-elab,
G-axioms, the raw emission hashes, and G-joint, all with rejected plants.

For the record, the program-level comparison against the control was derived from the three tables above, not computed
by elaborating both programs against the control library. The derivation is exact: the only library-side differences
from x3 to the control are the 8 auxiliaries, and the program-side differences from x3 to patched are those 8
auxiliaries plus instance renames.

## Consequences for the switchover

Every object set used for the joint environment must be built with the same recipe as the patched library. After
switchover, the landed modules compile against `W/x20/aeneas-objs` (LEAN_PATH in host-record/joint-lean-path.txt).
Proof objects built against x3's cached library are not mixed with them. The switchover is coordinated with the
soundness lead (W/p0/HOLD between rounds) and the privacy lead (the client side moves at its own quiet point).
