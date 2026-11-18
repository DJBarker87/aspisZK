# Round 1 — symbolic Pool Poseidon2 success and canonicality

The consumer is BORROW-FIX round 12's deposit satisfier: its closed-goal
hypotheses must be supplied by source-success theorems. This round closes
exactly `PermutationSuccessGoal11`. The permutation's definition reaches
**no opaque declaration**. `hash_fields` and `pool_v1_note_commitment` each
reach exactly three opaque declarations, all belonging to the adopted
CoreSliceIteratorModel row. Their success goals remain open.

18 November 2026. Status: target not yet established.

## Exact result

[`permutation_success`](../lean/refine/AspisPoolHashPermutation1.lean:18)
is a theorem of the unchanged round-11 proposition:

```lean
∀ state : Array aspis_core.field.M31 16#usize,
  CanonicalWords11 state →
  ∃ out : Array aspis_core.field.M31 16#usize,
    aspis_statement.poseidon2.permute_optimized_untraced state = .ok out ∧
    CanonicalWords11 out
```

Here `CanonicalWords11 xs` is exactly
`∀ x ∈ xs.val, x.val < 2147483647`. The theorem has no contract, platform-width,
source-success or round-success hypothesis. Its only input condition is the
canonicality premise already present in the requested proposition. It
establishes success and output range for the installed emitted Pool function;
it does not identify its output with a separate mathematical Poseidon model.

[`zero_state_success`](../lean/refine/AspisPoolHashPermutation1.lean:31)
is the requested instance:

```lean
∃ out : State,
  aspis_statement.poseidon2.permute_optimized_untraced ZeroState1 = .ok out ∧
  CanonicalWords11 out
```

`ZeroState1 = Array.repeat 16#usize (0#u32)`. This corollary applies the
universal theorem to the proved canonical zero state. It selects no numeric
digest and performs no kernel permutation evaluation.

The focused permutation receipt is `PHASH1-permutation-01`: exit 0,
wall 0:01.61, peak RSS 4613436 KiB, swap 0. The final dependent consumer/audit
module is `PHASH1-success-01`: exit 0, wall 0:01.48, peak RSS 4594664 KiB,
swap 0. Both have MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0.
Both top results print exactly:

```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```

See [COMPILES.json](POOL-HASH-ROUND1-20261118-evidence/COMPILES.json) for the
literal per-theorem output, source hashes and revisions. The final audit
imports every new proof layer; it is not a replay of an unchanged module.

## Definition census, first

[CENSUS.json](POOL-HASH-ROUND1-20261118-evidence/CENSUS.json) lists every
reached emitted constant by full name, separately for all three roots.
The compiled traversal follows declaration types and bodies recursively in
the emitted namespaces. Lean, Mathlib and Aeneas library declarations are
standard leaves. It retains generated match helpers and numeric/array proof
helpers rather than dropping them. The `M31` type alias is a body-bearing
declaration. Counts are:

| Root | Body-bearing emitted declarations | Emitted proof helpers | Opaque declarations |
|---|---:|---:|---:|
| `permute_optimized_untraced` | 27 | 191 | 0 |
| `hash_fields` | 38 | 193 | 3 |
| `pool_v1_note_commitment` | 44 | 195 | 3 |

The complete permutation list includes `M31`, `P`, `M31.add`, `M31.mul`,
`M31.reduce_u62`, `field.reduce_u64`, the four constant arrays, `pow5`,
`mat4_lazy_values`, both lazy linear layers and all five phase/inner-loop
functions and bodies. The hash adds its sponge loops, `RATE`, `M31.ZERO`
and generated match helpers. The note adds `spend.note_commitment`,
`append_digest`, `DOMAIN_NOTE`, the Pool wrapper and M31 clone/trait bodies.
All of these have bodies; none adds a behaviour assumption.

The opaque list is identical for hash and note, using the `AspisX2.` prefix:

| Exact declaration after the prefix | Where reached | Adopted row quoted |
|---|---|---|
| `core.slice.iter.Chunks` | Hash-loop iterator carrier and constructor/next result types. Installed `TypesExternal.lean:50`. | CoreSliceIteratorModel: “behave as the pinned Rust core library”; P14:17: “CoreSliceIteratorModel (HM-B) new member: slice Chunks”. |
| `core.slice.Slice.chunks` | `hash_fields`, nonempty-input branch, installed `Funs.lean:1798`; declaration `FunsExternal.lean:182`. | Same quoted row. Positive chunk size is the constructor domain. |
| `core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next` | `hash_fields_loop0.body`, installed `Funs.lean:1740`; declaration `FunsExternal.lean:172`. | Same quoted row. The iterator carries the remaining slice/chunk sequence. |

Row provenance is the adopted D:579 text and P14:17 quoted in
[BORROW-FIX round-11 AXIOMS.md](BORROW-FIX-ROUND11-20261118-evidence/AXIOMS.md).
That audit records R:64's three Chunks members and R:108's nonzero-size clause.
No opaque item here has “no row”. The census's literal `#print axioms`
outputs independently show no external for the permutation, and exactly
these three for the other two definitions. This round uses none of their
behaviour: no new iterator contract is introduced or assumed.

## Bottom-up proof and range discipline

Full statements, explicit binders and file:line references for every new
theorem are in [STATEMENTS.md](POOL-HASH-ROUND1-20261118-evidence/STATEMENTS.md).
The following layers compiled separately before their consumers.

1. **Field operations.** `AspisPoolHashField1` reuses
   `AspisRefine.m31_add_refines`, `m31_mul_refines`, and
   `reduce_u64_refines` from `AspisM31Refine`, `AspisM31MulRefine` and
   `AspisReduceRefine`. The verifier and Pool declarations are distinct names;
   the new proofs establish their symbolic definitional equalities, including
   an explicit equality of the emitted `P` constants. No model arithmetic is
   substituted for the Pool computation. `pow5_spec` composes three emitted
   multiplications. `index_spec` and `update_spec` preserve elementwise range.
   `spec_result` proves that the library's total-correctness triple yields an
   actual `.ok` equation. The final `add_success`, `mul_success`,
   `reduce_u62_success` and `pow5_success` expose those equations explicitly.
2. **Linear layers and constants.** `mat4_spec`, `external_linear_spec` and
   `internal_linear_spec` abstract each read, reduction and update before the
   next source operation. The two long bind spines use recursion depth 2048
   for symbolic traversal. `initial_constants`, `final_constants`,
   `internal_constants` and `shifts_bound` are decisions over the small
   emitted arrays: 64, 64, 14 and 15 entries respectively. No round is unfolded
   by those decisions.
3. **One round.** `external_sboxes` uses the invariant
   `end = 16 ∧ start.val ≤ 16 ∧ CanonicalWords11 state`, with measure
   `16 - start.val`. `external_round` composes that loop with the external
   linear layer. `internal_round` reads/adds/S-boxes position zero, updates it,
   and applies the internal linear layer. Each accepts an arbitrary canonical
   state and canonical constant(s), not a successful-source hypothesis.
   `external_round_success` and `internal_round_success` give the explicit
   result equations.
4. **Permutation.** `initial_phase`, `internal_phase` and `final_phase` use
   the same state invariant and measures for bounds 4, 14 and 4. Constant
   canonicality comes from the arrays' proved facts, not an added premise.
   `permutation_spec` consumes these facts and reuses
   `permutation_round_bounds11`, then `permutation_success` discharges the
   exact named goal. Its zero-state corollary follows without executing it.

### Wrapping sites and the Rust reducer precondition

The existing scalar refinements supply `m31_add_no_wrap`,
`m31_cond_sub_no_wrap`, `u32_wide_product_no_wrap`,
`reduce_first_no_wrap` and `reduce_second_no_wrap`. Thus canonical M31 addition
fits U32, its guarded subtraction cannot underflow, a widened U32 product
fits U64, and both reduction folds fit U64. The same scalar bodies are used
by the Pool definitions proved equal above. `M31.reduce_u62` calls the total
full-width reducer in the emission. The Rust helper additionally names the
input bound `< 2^62`; `reduce_u62_success` states it explicitly.

The lazy arithmetic has 20 matrix, 28 external-linear and 47 internal-linear
wrapping sites. [SCALAR-SITES.json](POOL-HASH-ROUND1-20261118-evidence/SCALAR-SITES.json)
matches every emitted local wrapping binder to a named scalar-expression
certificate, retaining the installed source hash. The site count and binder
order were validated against the installed source before the final audit.
`Wide.interval`, `Wide.correct` and `Wide.bounded` prove the generic checker.
The three concrete certificate modules prove their finite interval tests,
then apply the generic theorem for **arbitrary canonical symbolic leaves**:

```lean
(evalU xs e).val = evalN xs e ∧ (evalU xs e).val < 2^62
```

The leaves are the U32 arguments, canonical array reads and results of
previously proved canonical reducers; their independence makes the bound
stronger than a bound needing equalities between those reads. Each `Expr`
node is one scalar operation, not a recurrence/round computation. `Safe`
checks every intermediate add, multiply, subtract order and shift count.
The internal subtraction uses the lower bound `part_sum + P ≥ P` and the
canonical upper bound on position zero. Shift values come from the actual
15-entry `INTERNAL_SHIFTS` array, with maximum 16. All lazy reduction inputs
are among these checked sites. The certificates are local arithmetic
source-helper results, not a separate execution-trace refinement theorem.
Their closed range facts introduce no additional permutation premise.

All hypotheses are accounted for: canonical words and in-bounds indices are
the named domain/invariant conditions; loop endpoints/start bounds are
internal invariants discharged at entry; round-constant range is proved;
`Safe` and upper bounds in the generic arithmetic theorem are discharged by
the closed finite certificates. No PlatformWord64, external contract,
cryptographic assumption or successful hash/handler observation is retained.
No canonical-input counterexample or Rust overflow-check failure was found.

## Known-answer reference and remaining consumer work

The pinned Rust source has a known-answer test at
`crates/aspis-statement/src/poseidon2.rs:695`,
`tests::upstream_default_width_16_kat`. It starts with words 0 through 15 and
compares both the canonical and optimized permutations to the expected
16-word vector. That is a different input from this round's zero-state
instance. The Rust test was inspected with `git show` at `3df10bfced17`;
it was not rerun. A value comparison with that vector is a separate optional
job, proposed only, not started. No digest comparison was evaluated in Lean.

Optional level (6) is open: success of `hash_fields` on 18 canonical words
requires the total M31 Chunks constructor/next contract from the row above,
and a finite absorption invariant. The existing successful-U8 projection
`poolChunks10` cannot provide it. `CommitmentSuccessGoal11` is consequently
still open. No claim that the emitted deposit load or handler succeeds is
made. The next deliverable is that M31 iterator contract and 18-word hash
success, followed by the commitment goal, for the BORROW-FIX consumer.

Out of scope: tree append and lane encoding; the environment part of the
deposit satisfier owned by the BORROW-FIX lane; collision resistance or any
other security claim about Poseidon2. This is a success and range fact about
emitted code.

## Validation and retained evidence

The ordered [LEAN-PATH.txt](POOL-HASH-ROUND1-20261118-evidence/LEAN-PATH.txt)
has SHA256
`879dbbb09edf93b022701af5636d5da09834f5e615116731f9b7267efd9c40c0`.
Its first root is this lane's fresh `objs-x21`, followed by the read-only
BORROW-FIX overlay and the runner's reference roots. The BORROW-FIX runner
and reference list were reused in the new lane directory, with that directory
substitution and the required read-only BORROW-FIX root. No object tree was
copied. The installed X21 environment is pin `25693841f3e`; Pool Funs/Types
SHA256 values were checked before use:

- `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc`
- `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`

[COMPILES.json](POOL-HASH-ROUND1-20261118-evidence/COMPILES.json) records all
31 attempts. Every final source has a successful exact-source X21 receipt.
All jobs checked HOLD absent and used the capped slot, single-threaded Lean,
8 GiB maximum and no swap; their time intervals do not overlap. Maximum
observed RSS was 4713060 KiB. There was no memory kill or host-reboot loss.
The lane footprint was 5.7 MiB after the last compile. Raw logs remain on the
build host in the lane and slot receipt directories. Git revisions in the
receipts identify the committed source by its recorded SHA256.

Failed attempts were proof-script issues, followed by source changes:

- `census-01`: environment lookup API; corrected in `census-02`.
- `field-01` through `field-03`: explicit opaque constant unfolding, Result
  constructor names and library membership/specification interfaces;
  corrected in `field-04`.
- `mat4-01`: output ListN membership presentation; corrected in `mat4-02`.
- `external-linear-01`: default traversal depth on the long bind spine;
  `external-linear-02`: an unnecessary final tactic after the goal closed;
  corrected in `external-linear-03`.
- `internal-linear-01`: the same traversal depth issue;
  `internal-linear-02`: missing pure U8-to-U32 widening specification;
  corrected in `internal-linear-03`.
- `external-round-01` through `external-round-04`: iterator postcondition
  projections, scalar numeral simplification and branch presentation;
  corrected using explicit iterator specifications in `external-round-05`.
- `wide-01` and `wide-02`: constructive decision instances and scalar/Nat
  interfaces; corrected in `wide-03`.
- `wide-internal-01`: explicit access to the small shift-constant array was
  needed for the finite decision; corrected in `wide-internal-02`.

These failed-attempt axiom outputs are retained as failures, not accepted
proofs. No unchanged compile, full manifest replay or unrelated runtime,
Rust, SBF, Aeneas or reproducible-build suite was run. Existing verifier
refinement proofs and X21 objects were reused. No wallet/key operation was
performed.

Read the repository AGENTS.md in full, round-11 section (2) and its complete
frontier source, the installed emitted permutation/hash/commitment ranges
and called field operations. Merged `origin/future-version` first by
fast-forward to `94fbeb09bd9`. All lane changes are new files. The BORROW-FIX
worktree was not accessed. Mac free space was checked before every commit,
remaining above 161 GiB.

Status: target not yet established.

landing check exits 0.
[LANDING.json](POOL-HASH-ROUND1-20261118-evidence/LANDING.json).
