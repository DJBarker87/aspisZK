# sliceArrayEq namespace candidate

Candidate only. No file under `lean/refine` is changed or adopted.
The candidate declares the same `AspisContracts.CoreArraySliceOps.sliceArrayEq : Prop`;
it does not prove the external's contract or discharge a trust assumption.

From the frozen repository revision recorded in `sliceArrayEq.json`, the source
is reproduced by replacing the single occurrence of
`Slice.Insts.CoreCmpPartialEqArray.eq` with
`AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq`. The complete byte-preserving diff,
source hashes, unchanged trust-comment hashes, and before/after Prop hashes
are in `sliceArrayEq.diff` and `sliceArrayEq.json`. Applying the inverse map to
the candidate Prop must reproduce the original Prop bytes exactly.

Run `python3 -I reproduce.py` in this directory to verify the byte-exact candidate against the frozen Git blob.

The host runner is [`../round5/scratch.py`](../round5/scratch.py). Its candidate
branch is the executed reproduction script, including the expected source hash,
atomic source staging, HOLD check, explicit full LEAN_PATH, new attempt name,
`FV_CAP_G=8` fv_slot admission, and scratch-only output. It refuses to compile
while the committed-tree replay is incomplete. To reproduce independently after
that replay, stage the candidate and runner in `W/p0/rebuild-x20/round5`, then run:

```sh
W=/home/dombarker/project-offloads/future-version-20261111
python3 -I "$W/p0/rebuild-x20/round5/scratch.py" --only candidate
```

This makes a fresh attempt and retains its complete receipt. It uses only
`round5/scratch/out`, X20's packaged program/library objects, and the nine
read-only pinned package roots. It neither installs the contract nor rebuilds
its landed dependants. The normal bound and unbound paths exclude scratch/out.

The evidence checklist is: (i) an explicit bijective one-pair name map;
(ii) this reproduction script and exact capped compile receipt;
(iii) identical raw-template declaration/Source line and equal printed types
modulo the program namespace, citing X19 `packaged/shared-names.tsv`;
(iv) unchanged trust-row text and Prop structure with old/new SHA-256 values,
and exact axiom-set equality after that map, including unchanged standard axioms.

Final scratch attempt `REBUILD-X20-R5-candidate-1794885937406692380` exited 0 (wall 0:02.08, peak RSS 2,705,920 KiB, swaps 0). All four evidence conditions pass; the exact resulting axiom set is `propext`, `Quot.sound`, and `AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq`. Complete receipt, same-external citation and landing-record comparisons are in `sliceArrayEq.json`. This was the final Lean action. STOPPED for review; the candidate is not adopted.
