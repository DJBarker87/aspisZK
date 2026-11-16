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
