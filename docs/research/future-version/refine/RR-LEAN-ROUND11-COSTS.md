# Round 11 source digest inventory

This is a source-reading upper-envelope calculation, not a Lean proof of a
whole-client count. **c_P remains symbolic in the KS theorem**: there is no
compiled refinement of the complete costed client/retry/publication path.
c_S remains a named parameter pending privacy conformance. No fixture or
expected refill count is used. The lead's round-11 host note expressly says
to retain symbolic c_P if any site/bound is uncertain.

Client pin: `ea976ef67b6` (client-side prover change, owner-approved).
Verifier emission pin remains `3df10bfced17`; OLD bind-first environment is
unchanged. All citations below are at the CLIENT pin. Paths P, H, R, T, O, V,
M are `crates/aspis-r1-cost-probe/src/{prover,host_semantic,r1_wire,transcript,
one_tx,verifier,multiproof}.rs`. E and S are
`crates/aspis-prover/src/{state_only_entropy,state_only_hiding}.rs`. K is
`crates/aspis-core/src/state_only_private_merkle.rs`. Counts are complete
Digest32 calls (including digest_into), even on repeated addresses.

Let n=262144, Cmask be the number of relation-free cells, b_M and b_D be
actual refill counts. On the selected production path:

| Direct hash site / callers | Maximum reached multiplicity per attempt | Bound status |
|---|---:|---|
| P:256,257 public digest and precommit binding | 2 | Straight line; no cost refinement imported |
| S:717 mask seed | 1 | Straight line |
| S:2963 mask expander block; S:660-679 sampler/refill | b_M <= 2*(Cmask+18432) | 16 words/sample, 8 words/block; source-reading bound, not source-loop theorem here |
| E:636 source mask seed | 1 | Straight line |
| E:1123 private attempt binding, called E:869 for D | 1 | Straight line |
| E:872 D seed | 1 | Straight line |
| E:2492 D expander block; E:1021-1037 sampler/refill | b_D <= 8192 | 4096 M31 samples, at most 16 words each; source-reading bound |
| E:1123 private binding, called E:800; E:801 leaf salt; P:402-418,1042-1045 | 2 per salt, 3n salts = 6n | C1/C2 arrays derived before C1, folded later; source-reading loop bound |
| K:47 leaf digest; host_commitment.rs:390-396 C1/C2; P:561-574 folded | 3n | Privacy entry-history refinements reused for ordering; whole cost count not imported |
| M:50 binary_parent, via binary_parent_level and BinaryTree.new | 3*(n-1) | Eighteen-level tree/history refinements reused; total cost projection still owed |
| R:314 semantic start | 1 | H:323 start after C1 root |
| R:335,336,337 absorb/squeeze/advance | 3*27=81 | Rows 0..26; H semantic and circle schedule; rejected prefixes shorter |
| T:12 opening start | 1 | P:436 |
| T:20,24,25 scalar triple | 3*5=15 | P:437,441,444,453,456; rows27,28,29,30,32 |
| T:41 absorb (T:20), T:43-58 eight squeeze/advance pairs | 17 | P:456 row31; all pairs retained on scan failure; failure omits rho |

The six fixed calls are 2+1+1+1+1. All producer calls in the table sum to

```
6 + b_M+b_D + 6n + 3n + 3(n-1) + 1+81 + 1+15+17
= 12n + 118 + b_M+b_D.
```

Cmask <= 16*1024 follows by counting loop iterations of
`crates/aspis-statement/src/pool_v1/pair_forest_hiding.rs:334-351`, using
`pair_tree_profile.rs:237-238`. No assumption that every cell is sampled is
needed. It gives b_M+b_D <= 2*Cmask+45056 <= 77824. The resulting producer
upper envelope is **3,223,670 digest calls per attempt**. Every allocation,
mask/pole/guard/checker failure is a prefix of these loops or returns before
later work. This prefix-cost claim still needs the complete emitted cost
refinement; the entry-history theorems alone do not prove it.

## Public finish and remaining site families

The raw client core ends at P:461 compact packing (P:493-509 is explicitly
hash-free: stored values, salts and node retrieval). The publication adapter
additionally calls O:1035-1038 pack and O:969 verify_unobserved, from
`RealR1_publication.rs:78,82`. They must be included if Prove_h publishes the
one-transaction proof. A scalar c_P must never count the producer alone.

| Finish sites | Maximum calls per successful publication | Status |
|---|---:|---|
| O:3169 prepare_packed in final_sumcheck_vectors; O:976-987 calls semantic verifier and V:89-102 Prepared.new | 115 = (1+81)+(1+15+17) | Same R/T direct sites above; source-reading schedule |
| O:3206 claims scalar, O:3225 six round scalars | 21 | Same T:20,24,25; 1+6 triples |
| O:935 prepare_packed in verify_hooked | 115 | Repeated reads count again |
| O:947 final_sumcheck_checks, O:624-659 | 21 | One claims scalar and six round scalars; same T sites |
| O:900 -> candidate.rs:192-205 -> K:47, three trees O:920-923 | 66 | 22 leaf hashes per tree BEFORE dedup; duplicate records still hashed |
| O:912 -> M:349-387,398-426; direct digest_into M:408,415,417 | <=1188=3*22*18 | n at most22, each level emits at most n parents; nine level pairs; source-reading bound; all three mutually exclusive sites included |

Thus a source-reading finish envelope is 1526. A conservative per-attempt
allowance charges this finish even to each rejected attempt, despite its
being called at most once after the retry loop. M:74,79,80 and the other
multiproof verifiers (e.g. M:277,283,285 and M:797,804,806) belong to other
verification paths, not this merged verifier. M:586,591 are the direct
reference verifier, not verify_counting_merged. They are not added a second
time. Poseidon2 arithmetic, the pure P_R1 checker (P:754-772), byte packing,
public arithmetic, OS entropy and field inverses contain no Digest32 query.
Test hooks and fixture hash paths are excluded from this production entry.

A durable reservation performs a separate, handwritten SHA-256 at
E:1183-1187,1192-1213,1228-1236 (two compression blocks). It is not a Digest32
call on the selected hash argument. If the oracle game accounts for that
public hash as an ordinary query, add one per entered attempt AND establish
that ROM association; do not silently infer it from the implementation of
SHA-256. Generic store/provider/check callbacks require their own source
costs. No bound is asserted for arbitrary implementations of those traits.

The retry core P:685,943-959 starts at 0, checks k>=8 BEFORE provider entry,
and recurses only on Rejected with k+1. Hence the source schedule enters at
most eight attempts. This is source inspection, not a new Lean proof of the
emitted retry bound. Use the privacy lane's eventual costed retry refinement
before treating the cap as a source theorem.

For the fixed, non-test production entry and durable implementation, the
candidate source envelope, including one reservation hash and conservative
finish at every attempt, is

```
C_P_attempt_candidate = 12*262144 + 118 + 77824 + 1526 + 1 = 3,225,197
c_P_candidate        = 8*C_P_attempt_candidate = 25,801,576.
```

This is analytical source accounting with cited finite loops, not a certified
scalar maximum. Outstanding: source cost projection of the sampler/layout,
retry bound, semantic/opening schedule, digest_into contract and public
finish, plus the exact source entry/store/provider selected by Prove_h.
Accordingly no theorem substitutes this number for c_P. The ordinary combined
algorithm must prove, for every oracle, the bound

```
B = Q_H + Q_P*(c_P+c_S).
```

All materialization reads from AspisRRMaterializedLog belong inside c_S,
including cached/duplicate reads, and any early materialization of otherwise
unopened leaves. The <=66 bound on published opened leaves does not bound
such early reads. All rejected attempts, prior-hit failure prefixes, source
seed reads, final packing/preparation/verification and any extractor reads
included in the algorithm must have a charge. KS's own verifier allowance
(Q+1111 and the other terms in epsilonKS) is retained; it does not license
omitting verifier reads actually performed by the client.
