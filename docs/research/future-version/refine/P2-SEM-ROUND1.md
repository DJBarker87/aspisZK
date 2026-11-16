# P2-SEM round 1

Pin/environment and dependency tree: [P2-SEM-INVENTORY.md](P2-SEM-INVENTORY.md).
No Rust, pinned emission or model source was changed. No wallet keys were created.

## Symbolic Poseidon projection

Source: [AspisSemanticProjection.lean](../lean/refine/AspisSemanticProjection.lean).
Full theorem statements are the declarations `AspisRefine.Semantic.pack_three_residuals`
(line 13) and `AspisRefine.Semantic.poseidon_projection` (line 27).
The former states that `R0P.pack4 B` of four arbitrary three-branch weighted
successor differences equals the same weighted differences of the four packed
inputs. The latter instantiates that identity with the **existing**
`R0P.poseidonScalarResidual` definition, arbitrary `Openings K`, block factor,
local selector vector and group `Fin 4`. Leading/full/internal round definitions
stay symbolic. The quantifiers are over any field K, subfield F and existing
PackBasis F, with no extra proof hypotheses.

Classification: model algebra theorem. It discharges the algebraic distribution
step in oracle projection; it does **not** establish the emitted
`evaluate_state_only_poseidon_oracle_projected` function, raw-limb rounds,
prepared products, array map/from_fn, selector construction or any acceptance
join. No table, recurrence or concrete kernel was reduced. PackBasis independence
is an existing model parameter and is unused in these proofs; no premise contains
the desired equality.

Compile `P2-SEM-projection-1`: exit 0, wall 5.01 s, peak RSS 3,411,540 KiB,
swaps 0; cgroup MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0.
Both `#print axioms` outputs contain exactly propext, Classical.choice,
Quot.sound. No emitted external axiom occurs. Exact command, source hash,
source revision and complete resource/axiom receipts are retained in
[P2-SEM-COMPILES.json](P2-SEM-COMPILES.json). HOLD was absent immediately before
launch. Only this changed module compiled; existing pinned model objects were
reused by reference. No manifest replay was run.

Status: target not yet established.

## Tensor selector row refinement

[AspisSemanticSelectors.lean](../lean/refine/AspisSemanticSelectors.lean) contains
full statements for `selector_shift`, `selector_low`, `selector_row_refines`
and `selector_row_outside`. These are respectively the width-generic shift
identity, low-bit remainder identity, source-to-model selector row equality,
and exact out-of-model-domain abort. `absSelectors` maps both high/low arrays
pointwise with absQM31. `selector_row_refines` quantifies over an arbitrary
emitted selector and Usize row and proves existence of a canonical result z,
the exact emitted `.ok z` result, and
`absQM31 z = R0P.copySelectorRow (absSelectors s) ⟨row.val, hr⟩`.

Hypotheses: row.val < 1024 is precisely the model's Fin 1024 domain;
all 64 high and 16 low entries canonical is the field lane's arithmetic
precondition (plan Canon/O-CANON). Callers must prove both. The complementary
row.val >= 1024 case aborts with `.arrayOutOfBounds` for every selector,
without canonicality hypotheses. Thus the whole emitted row domain is
accounted for. S1 verifier:17851 is discharged: 4 is below either supported
word width 32 or 64. No PlatformWord64, table property, field equality,
other-lane fact or external contract is assumed. The multiplication theorem
is the already proved `qm31_mul_refines`, reused unchanged.

This closes the tensor **row selector helper**, not finish_selector_tensor_basis,
accumulate_endpoint_selector_tensor_basis, windowed patterns, the whole copy
kernel, semantic_packed or item 7 as a whole.

Focused compile history is fully retained in P2-SEM-COMPILES.json. Attempts 1–3
failed on tactic/library interface details (broad simp loop, shift notation,
array getElem exposure); no memory failure or mathematical counterexample.
Attempt 4 compiled the model-domain theorem. Attempt 5 added and compiled the
complementary abort case: exit 0, wall 0:05.33, peak RSS 3918988 KiB, swaps 0. All four final theorem audits contain exactly propext,
Classical.choice, Quot.sound. Failed diagnostics mentioning sorryAx are failed
elaborations, not accepted/committed proof holes. Every launch checked HOLD,
used an 8 GiB no-swap scope and compiled only this module. No full replay.

The ABS cache was reused by reference; the 20 shared branch source files
hash-match W/p0/abs/src (P2-SEM-ABS-CACHE.json). No object tree was copied.
