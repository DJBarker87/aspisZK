# P2-SEM pinned semantic inventory

Pin: aspis-next `3df10bfced17a0b4a4ef65c638c03291e0d46cc5`; verifier Funs SHA256 `7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3`, Types `83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40`. Environment check passed 2026-11-16. Read-only emission/model unchanged.

## Scope and reading conventions

This is a static emitted definition-reference closure rooted at `aspis_r1_cost_probe.r1_semantic.verify_unobserved`: 545 definitions. It includes loop bodies, callback implementations, trait dictionaries, constants and conservative references in types. Dynamic Digest32 calls and core callback calls are interface edges, not executable bodies. Thus it overapproximates the runtime call tree; mutually recursive loop bodies are listed once. Funs references below are at the checked pin. Model paths are relative to W/x6/ported-src unless stated. `none` means no distinct model counterpart has been identified; it does not assert the helper is unreachable or proved. Lower-level arithmetic, parser and sampler counterparts remain owned by their named lanes.

## Bottom-up order and optimisation freeze

1. Symbolic linear projection of the Poseidon three-branch residual onto the existing R0P pack4/poseidonScalarResidual definition; no round-constant evaluation. This is model algebra only until raw-limb round and prepared-dot refinements are composed.
2. Selectors.row tensor indexing and multiplication against R0P.copySelectorRow; then poseidon_selectors and copy tensor-basis endpoint/finish kernels.
3. Windowed pattern values against copyPatternValuesLiteral; public digest selector tensors and absorption/path/occupancy factorizations against scalar lane definitions; semantic_packed against semanticPackedLane.
4. Poseidon raw-limb leading/full/internal pairs and projected oracle against poseidonPackedFamily; compose composition_parts then terminal_parts and Public.terminal_qm31.
5. semantic_rounds and finish equality/decision; carry claims, extra, before_z1, roots, alpha, z and transcript state through LiteralMatchingData.read; prove EquationEndpoint. Parser, sampler, prepared arithmetic and query facts are separate lane obligations, not assumed conclusions.
6. Public abstraction through emitted Public.public_bytes; prove serialization, length and tag bounds and connect semantic_public under statement validation.

Optimisation obligations are OPEN unless a later P2-SEM record explicitly closes them. Emission has no reachable unoptimised oracle, full scalar semantic kernel, public_digest scalar kernel, copy literal pattern kernel, or non-tensor copy finish kernel. `public_digest_packed` and `pattern_values` are wrappers of the optimised kernels, not independent baselines. Model counterparts are R0P.poseidonPackedFamily, semanticPackedLane/scalarLaneAt, Copy/Path/Occupancy/Absorption/PublicDigest families. Tensor-basis finish/accumulate, windowed pattern and packed-selector-tensor helpers have no same-form model counterparts: equality must be proved directly to the existing model definitions. `path_lanes_factored` and `occupancy_lanes_factored` are emitted but NOT in this root closure; do not silently require their proof for the deployed path.

## Acceptance and handed-on fields

`verify_finish_unobserved` compares running with mask + eta * terminal + row25[28]; then checks circle points and produces Verified. EquationEndpoint addresses equations, not just this final comparison. LiteralMatchingData.read (R1LiteralMatchingData.lean:15) assembles SelectedOpeningData.data from rows25..31 and challenges; equality of all fields remains owed. Existing model equations_of_semantic is not source refinement. Public validation precondition must come from validate_pool_v1_pair_forest_terminal_statement_v1; no caller validation fact is discharged in this inventory.

## Per-node closure (dependency-first)

Each node lists direct emitted dependencies; external/interface references are listed separately. S1 entries use the worklist site id plus its actual bounding precondition; inherited S1 sites occur in the listed dependency nodes. A site id is not a proof. Aeneas library operations are interface dependencies; opaque pinned externals require row contracts before behaviour is used.

### `aspis_r1_cost_probe.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once` — Funs.lean:25070
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error.Public`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError` — Funs.lean:25084
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once` (25070).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.DOMAIN` — Funs.lean:25019
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`; `Array.to_slice`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once` — Funs.lean:24989
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error.Public`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError` — Funs.lean:25003
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once` (24989).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.SemanticTranscript.new` — Funs.lean:25034
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.DOMAIN` (25019); `aspis_r1_cost_probe.r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError` (25003).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`; `Array.to_slice`; `Slice.len`; `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.SemanticTranscript`; `core.convert.FromSame`; `core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from`; `core.num.U32.to_le_bytes`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`; `core.result.Result.map_err`.
- S1 direct: none in worklist.

### `aspis_core.field.P` — Funs.lean:189
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop.body` — Funs.lean:23883
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.to_slice`; `alloc.vec.Vec.extend_from_slice`; `aspis_core.state_only_prefix.r0.Error.Public`; `core.clone.CloneU8`; `core.num.U32.to_le_bytes`; `core.result.Result.Err`; `core.result.Result.Ok`; `core.slice.iter.IteratorSliceIter.next`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop` — Funs.lean:23910
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop.body` (23883).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields` — Funs.lean:23928
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop` (23910).
- Pinned opaque externals: none directly.
- Externals/interfaces: `SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier` — Funs.lean:23945
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields` (23928).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.to_slice`; `aspis_core.state_only_prefix.r0.Error`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public` — Funs.lean:13981
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.PrivateTransfer`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public` — Funs.lean:13953
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.Withdrawal`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic` — Funs.lean:14009
- Model: R1SemanticPublicWire.lean:32 (toPublic).
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public` (13981); `aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public` (13953).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.Transfer`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.Withdrawal`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes` — Funs.lean:24281
- Model: R1SemanticPublicWire.lean:50 (encode is PREFIX ONLY; binding suffix mismatch, see P2-SEM-ROUND1).
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields` (23928); `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier` (23945); `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic` (14009).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`; `Array.to_slice`; `alloc.vec.Vec`; `alloc.vec.Vec.extend_from_slice`; `alloc.vec.Vec.new`; `alloc.vec.Vec.push`; `aspis_core.state_only_prefix.r0.Error`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.PrivateTransfer`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.Withdrawal`; `core.clone.CloneU8`; `core.convert.FromSame`; `core.convert.num.FromU8Bool.from`; `core.num.U64.to_le_bytes`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.option.Option.is_some`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.public_transcript` — Funs.lean:25100
- Model: R1UnifiedSampler.lean:49 (samp row zero).
- Calls: `aspis_r1_cost_probe.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError` (25084); `aspis_r1_cost_probe.r1_wire.SemanticTranscript.new` (25034); `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes` (24281).
- Pinned opaque externals: none directly.
- Externals/interfaces: `alloc.vec.Vec.deref`; `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.SemanticTranscript`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.map_err`.
- S1 direct: none in worklist.

### `aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq` — Funs.lean:97
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq` — Funs.lean:109
- Model: none.
- Calls: `aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq` (97).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq` — Funs.lean:124
- Model: none.
- Calls: `aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq` (109).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq` — Funs.lean:140
- Model: none.
- Calls: `aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq` (124).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.M31.add` — Funs.lean:196
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: verifier:200 [iii]: both < P=2^31-1 => sum < 2^32, no u32 wrap; verifier:202 [iii]: guarded by s >= P.

### `aspis_core.field.CM31.add` — Funs.lean:678
- Model: none.
- Calls: `aspis_core.field.M31.add` (196).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.add` — Funs.lean:691
- Model: none.
- Calls: `aspis_core.field.CM31.add` (678).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.mul.PP` — Funs.lean:578
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.mul.closure.Insts.CoreOpsFunctionFnTupleU64U64.call` — Funs.lean:565
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.num.U64.wrapping_add`.
- S1 direct: verifier:570 [i]: shift amount compile-time constant 31 < 64; verifier:571 [iii]: holds for EVERY u64 x: (x&P) < 2^31 and x>>31 < 2^33, sum < 2^34.

### `aspis_core.field.reduce_u64` — Funs.lean:247
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: verifier:250 [i]: shift amount is the literal 31 < 64; a right shift by a constant in range cannot wrap; verifier:251 [iii]: (x & P) <= 2^31-1 = P (attained at x = P) plus (x >> 31) <= 2^33-1 for any u64 x: sum <= 2^31-1 + 2^33-1 < 2^34, no wrap; holds for every u64 input; verifier:254 [i]: shift amount is the literal 31 < 64; a right shift by a constant in range cannot wrap; verifier:255 [iii]: after the first fold x1 <= 2^34, so (x1 & P) + (x1 >> 31) <= 2^31 + 8: no wrap; holds for every u64 input; verifier:258 [ii]: guarded by `x >= P` (Lean line 257, Rust field.rs:38) in the same function; x was cast from u64 after two folds so x <= P+3 fits u32.

### `aspis_core.field.QM31.mul` — Funs.lean:588
- Model: none.
- Calls: `aspis_core.field.P` (189); `aspis_core.field.QM31.mul.PP` (578); `aspis_core.field.QM31.mul.closure.Insts.CoreOpsFunctionFnTupleU64U64.call` (565); `aspis_core.field.reduce_u64` (247).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.num.U64.wrapping_add`; `core.num.U64.wrapping_sub`.
- S1 direct: verifier:609 [iii]: u-input cg+PP-dh: each product <= (P-1)^2 < 2^62, PP=P^2 > dh so subtraction stays >= 0, sum < 2P^2 < 2^63; verifier:611 [iii]: u-input cg+PP-dh: each product <= (P-1)^2 < 2^62, PP=P^2 > dh so subtraction stays >= 0, sum < 2P^2 < 2^63; verifier:612 [iii]: u-input cg+PP-dh: each product <= (P-1)^2 < 2^62, PP=P^2 > dh so subtraction stays >= 0, sum < 2P^2 < 2^63; verifier:613 [iii]: u-input cg+PP-dh: each product <= (P-1)^2 < 2^62, PP=P^2 > dh so subtraction stays >= 0, sum < 2P^2 < 2^63; verifier:617 [iii]: ch+dg <= 2(P-1)^2 < 2^63; verifier:618 [iii]: ch+dg <= 2(P-1)^2 < 2^63; verifier:619 [iii]: ch+dg <= 2(P-1)^2 < 2^63; verifier:623 [iii]: c0.a accumulation ae+PP-bf+2u+3p-v on canonical limbs: u,v = partial(n) <= 3P for n <= 2P^2 (the u-input contains PP, so it is not bounded by two canonical products); every partial sum is < 2^63 + 2^35 < 2^64 (the maximum reaches 2^63 + 2^31, e.g. at a=e=c=g=P-1, b=f=d=h=0), so no wrap; the final subtraction of v <= 3P from a term containing 3P is >= 0; verifier:624 [iii]: c0.a accumulation ae+PP-bf+2u+3p-v on canonical limbs: u,v = partial(n) <= 3P for n <= 2P^2 (the u-input contains PP, so it is not bounded by two canonical products); every partial sum is < 2^63 + 2^35 < 2^64 (the maximum reaches 2^63 + 2^31, e.g. at a=e=c=g=P-1, b=f=d=h=0), so no wrap; the final subtraction of v <= 3P from a term containing 3P is >= 0; verifier:625 [iii]: c0.a accumulation ae+PP-bf+2u+3p-v on canonical limbs: u,v = partial(n) <= 3P for n <= 2P^2 (the u-input contains PP, so it is not bounded by two canonical products); every partial sum is < 2^63 + 2^35 < 2^64 (the maximum reaches 2^63 + 2^31, e.g. at a=e=c=g=P-1, b=f=d=h=0), so no wrap; the final subtraction of v <= 3P from a term containing 3P is >= 0; verifier:626 [iii]: c0.a accumulation ae+PP-bf+2u+3p-v on canonical limbs: u,v = partial(n) <= 3P for n <= 2P^2 (the u-input contains PP, so it is not bounded by two canonical products); every partial sum is < 2^63 + 2^35 < 2^64 (the maximum reaches 2^63 + 2^31, e.g. at a=e=c=g=P-1, b=f=d=h=0), so no wrap; the final subtraction of v <= 3P from a term containing 3P is >= 0; verifier:627 [iii]: c0.a accumulation ae+PP-bf+2u+3p-v on canonical limbs: u,v = partial(n) <= 3P for n <= 2P^2 (the u-input contains PP, so it is not bounded by two canonical products); every partial sum is < 2^63 + 2^35 < 2^64 (the maximum reaches 2^63 + 2^31, e.g. at a=e=c=g=P-1, b=f=d=h=0), so no wrap; the final subtraction of v <= 3P from a term containing 3P is >= 0; verifier:628 [iii]: c0.a accumulation ae+PP-bf+2u+3p-v on canonical limbs: u,v = partial(n) <= 3P for n <= 2P^2 (the u-input contains PP, so it is not bounded by two canonical products); every partial sum is < 2^63 + 2^35 < 2^64 (the maximum reaches 2^63 + 2^31, e.g. at a=e=c=g=P-1, b=f=d=h=0), so no wrap; the final subtraction of v <= 3P from a term containing 3P is >= 0; verifier:629 [i]: compile-time constant (3*P or 2*P^2 = 2*PP; P=2^31-1); verifier:630 [iii]: c0.a accumulation ae+PP-bf+2u+3p-v on canonical limbs: u,v = partial(n) <= 3P for n <= 2P^2 (the u-input contains PP, so it is not bounded by two canonical products); every partial sum is < 2^63 + 2^35 < 2^64 (the maximum reaches 2^63 + 2^31, e.g. at a=e=c=g=P-1, b=f=d=h=0), so no wrap; the final subtraction of v <= 3P from a term containing 3P is >= 0; verifier:631 [iii]: c0.a accumulation ae+PP-bf+2u+3p-v on canonical limbs: u,v = partial(n) <= 3P for n <= 2P^2 (the u-input contains PP, so it is not bounded by two canonical products); every partial sum is < 2^63 + 2^35 < 2^64 (the maximum reaches 2^63 + 2^31, e.g. at a=e=c=g=P-1, b=f=d=h=0), so no wrap; the final subtraction of v <= 3P from a term containing 3P is >= 0; verifier:633 [iii]: c0.b accumulation af+be+u+2v <= 2(P-1)^2 + 9P < 2^63 + 2^35 < 2^64 (u,v <= 3P); no wrap; verifier:634 [iii]: c0.b accumulation af+be+u+2v <= 2(P-1)^2 + 9P < 2^63 + 2^35 < 2^64 (u,v <= 3P); no wrap; verifier:635 [iii]: c0.b accumulation af+be+u+2v <= 2(P-1)^2 + 9P < 2^63 + 2^35 < 2^64 (u,v <= 3P); no wrap; verifier:636 [iii]: c0.b accumulation af+be+u+2v <= 2(P-1)^2 + 9P < 2^63 + 2^35 < 2^64 (u,v <= 3P); no wrap; verifier:637 [iii]: c0.b accumulation af+be+u+2v <= 2(P-1)^2 + 9P < 2^63 + 2^35 < 2^64 (u,v <= 3P); no wrap; verifier:638 [iii]: c0.b accumulation af+be+u+2v <= 2(P-1)^2 + 9P < 2^63 + 2^35 < 2^64 (u,v <= 3P); no wrap; verifier:640 [iii]: c1.a accumulation ag+ce+2PP-bh-df: <= 2(P-1)^2+2P^2 < 4P^2 < 2^64, subtractions leave >= 2PP-2(P-1)^2 > 0; verifier:641 [iii]: c1.a accumulation ag+ce+2PP-bh-df: <= 2(P-1)^2+2P^2 < 4P^2 < 2^64, subtractions leave >= 2PP-2(P-1)^2 > 0; verifier:642 [iii]: c1.a accumulation ag+ce+2PP-bh-df: <= 2(P-1)^2+2P^2 < 4P^2 < 2^64, subtractions leave >= 2PP-2(P-1)^2 > 0; verifier:643 [i]: compile-time constant (3*P or 2*P^2 = 2*PP; P=2^31-1); verifier:644 [iii]: c1.a accumulation ag+ce+2PP-bh-df: <= 2(P-1)^2+2P^2 < 4P^2 < 2^64, subtractions leave >= 2PP-2(P-1)^2 > 0; verifier:645 [iii]: c1.a accumulation ag+ce+2PP-bh-df: <= 2(P-1)^2+2P^2 < 4P^2 < 2^64, subtractions leave >= 2PP-2(P-1)^2 > 0; verifier:646 [iii]: c1.a accumulation ag+ce+2PP-bh-df: <= 2(P-1)^2+2P^2 < 4P^2 < 2^64, subtractions leave >= 2PP-2(P-1)^2 > 0; verifier:647 [iii]: c1.a accumulation ag+ce+2PP-bh-df: <= 2(P-1)^2+2P^2 < 4P^2 < 2^64, subtractions leave >= 2PP-2(P-1)^2 > 0; verifier:648 [iii]: c1.a accumulation ag+ce+2PP-bh-df: <= 2(P-1)^2+2P^2 < 4P^2 < 2^64, subtractions leave >= 2PP-2(P-1)^2 > 0; verifier:650 [iii]: c1.b accumulation ah+bg+cf+de <= 4(P-1)^2 < 2^64; verifier:651 [iii]: c1.b accumulation ah+bg+cf+de <= 4(P-1)^2 < 2^64; verifier:652 [iii]: c1.b accumulation ah+bg+cf+de <= 4(P-1)^2 < 2^64; verifier:653 [iii]: c1.b accumulation ah+bg+cf+de <= 4(P-1)^2 < 2^64; verifier:654 [iii]: c1.b accumulation ah+bg+cf+de <= 4(P-1)^2 < 2^64; verifier:655 [iii]: c1.b accumulation ah+bg+cf+de <= 4(P-1)^2 < 2^64; verifier:656 [iii]: c1.b accumulation ah+bg+cf+de <= 4(P-1)^2 < 2^64.

### `aspis_core.field.PreparedQm31Multiplier.new.closure.Insts.CoreOpsFunctionFnTupleCM31ArrayM313.call` — Funs.lean:1524
- Model: none.
- Calls: `aspis_core.field.M31.add` (196).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_core.field.PreparedQm31Multiplier.new` — Funs.lean:1539
- Model: none.
- Calls: `aspis_core.field.CM31.add` (678); `aspis_core.field.PreparedQm31Multiplier.new.closure.Insts.CoreOpsFunctionFnTupleCM31ArrayM313.call` (1524).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.ONE` — Funs.lean:705
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.ZERO` — Funs.lean:855
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS` — Funs.lean:3064
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE` — Funs.lean:3093
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS` — Funs.lean:3073
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.square.PP` — Funs.lean:494
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.square.closure.Insts.CoreOpsFunctionFnTupleU64U64.call` — Funs.lean:480
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.num.U64.wrapping_add`.
- S1 direct: verifier:486 [i]: shift amount literal 31 < 64; a right shift cannot overflow; verifier:487 [iii]: (x & P) + (x >> 31) <= (2^31-1) + (2^33-1) < 2^34 for any u64 x.

### `aspis_core.field.QM31.square` — Funs.lean:504
- Model: none.
- Calls: `aspis_core.field.P` (189); `aspis_core.field.QM31.square.PP` (494); `aspis_core.field.QM31.square.closure.Insts.CoreOpsFunctionFnTupleU64U64.call` (480); `aspis_core.field.reduce_u64` (247).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.num.U64.wrapping_add`; `core.num.U64.wrapping_sub`.
- S1 direct: verifier:515 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:517 [iii]: a^2 + PP < 2^63; verifier:518 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:519 [iii]: minuend >= subtrahend: PP > (P-1)^2 >= sub-product (and for the -v step, minuend >= 5P-1 > v where v < 3*2^31); verifier:523 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:524 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:528 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:529 [iii]: a^2 + PP < 2^63; verifier:530 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:531 [iii]: minuend >= subtrahend: PP > (P-1)^2 >= sub-product (and for the -v step, minuend >= 5P-1 > v where v < 3*2^31); verifier:532 [iii]: u,v = partial(.) < 2^31+2^33 so 2u, 2v < 2^35; verifier:533 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:534 [i]: constant operands: 3*P and 2*PP; verifier:535 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:536 [iii]: minuend >= subtrahend: PP > (P-1)^2 >= sub-product (and for the -v step, minuend >= 5P-1 > v where v < 3*2^31); verifier:538 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:539 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:540 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:541 [iii]: u,v = partial(.) < 2^31+2^33 so 2u, 2v < 2^35; verifier:542 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:544 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:545 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:546 [i]: constant operands: 3*P and 2*PP; verifier:547 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:548 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:549 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:550 [iii]: minuend >= subtrahend: PP > (P-1)^2 >= sub-product (and for the -v step, minuend >= 5P-1 > v where v < 3*2^31); verifier:552 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:553 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:554 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:555 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034); verifier:556 [iii]: limbs<P so each product <= (P-1)^2 < 2^62 (PP=P^2<2^62); every intermediate is in [0,2^64) (field.rs:1033-1034).

### `aspis_core.state_only_hiding.mask_power_26` — Funs.lean:3227
- Model: none.
- Calls: `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.square` (504).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.M31.mul` — Funs.lean:266
- Model: none.
- Calls: `aspis_core.field.reduce_u64` (247).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: verifier:272 [iii]: u32 * u32 widened to u64 cannot wrap for any pair (max (2^32-1)^2 < 2^64); reduce_u64 accepts any u64.

### `aspis_core.field.CM31.mul_m31` — Funs.lean:1045
- Model: none.
- Calls: `aspis_core.field.M31.mul` (266).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.mul_m31` — Funs.lean:1058
- Model: none.
- Calls: `aspis_core.field.CM31.mul_m31` (1045).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS` — Funs.lean:3083
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.selected_mask_linears_loop.body` — Funs.lean:3168
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:3177 [ii]: variable>0 tested first.

### `aspis_core.state_only_hiding.selected_mask_linears_loop` — Funs.lean:3191
- Model: none.
- Calls: `aspis_core.state_only_hiding.selected_mask_linears_loop.body` (3168).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.selected_mask_linears` — Funs.lean:3207
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul_m31` (1058); `aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS` (3083); `aspis_core.state_only_hiding.selected_mask_linears_loop` (3191).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.FACTOR_EXPONENTS` — Funs.lean:3101
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.new` — Funs.lean:1431
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.M31.neg` — Funs.lean:346
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: verifier:350 [iii]: else-branch of `self.0 == 0` (field.rs:125); P - self cannot underflow because self <= P (canonical).

### `aspis_core.state_only_hiding.cm31_mul_i` — Funs.lean:3122
- Model: none.
- Calls: `aspis_core.field.CM31.new` (1431); `aspis_core.field.M31.neg` (346).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.M31.double` — Funs.lean:211
- Model: none.
- Calls: `aspis_core.field.M31.add` (196).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.M31.sub` — Funs.lean:220
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: verifier:224 [iii]: self < P so self + P < 2P < 2^32 (u32 does not wrap); verifier:225 [iii]: rhs < P <= self + P, so (self+P) - rhs >= 1, no underflow; verifier:227 [ii]: guarded by `s >= P` in the same branch (Lean line 226; Rust field.rs:118), so s - P cannot underflow.

### `aspis_core.state_only_hiding.cm31_mul_r` — Funs.lean:3131
- Model: none.
- Calls: `aspis_core.field.CM31.new` (1431); `aspis_core.field.M31.add` (196); `aspis_core.field.M31.double` (211); `aspis_core.field.M31.sub` (220).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.mul_tower_basis` — Funs.lean:3143
- Model: none.
- Calls: `aspis_core.state_only_hiding.cm31_mul_i` (3122); `aspis_core.state_only_hiding.cm31_mul_r` (3131).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.state_only_selected_mask_value_loop0.body` — Funs.lean:3242
- Model: none.
- Calls: `aspis_core.state_only_hiding.FACTOR_EXPONENTS` (3101); `aspis_core.state_only_hiding.mul_tower_basis` (3143).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `core.convert.num.FromUsizeU8.from`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.state_only_selected_mask_value_loop0` — Funs.lean:3269
- Model: none.
- Calls: `aspis_core.state_only_hiding.state_only_selected_mask_value_loop0.body` (3242).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS` — Funs.lean:3112
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.state_only_selected_mask_value_loop1.body` — Funs.lean:3287
- Model: none.
- Calls: `aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS` (3112); `aspis_core.state_only_hiding.mul_tower_basis` (3143).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `core.convert.num.FromUsizeU8.from`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.state_only_selected_mask_value_loop1` — Funs.lean:3315
- Model: none.
- Calls: `aspis_core.state_only_hiding.state_only_selected_mask_value_loop1.body` (3287).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.PreparedQm31Multiplier.mul` — Funs.lean:1616
- Model: none.
- Calls: `aspis_core.field.QM31.mul` (588).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.state_only_selected_mask_value_loop2.body` — Funs.lean:3333
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.QM31.add` (691).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:3342 [ii]: guard `while exponent > 0` immediately before the decrement (state_only_hiding.rs:666).

### `aspis_core.state_only_hiding.state_only_selected_mask_value_loop2` — Funs.lean:3356
- Model: none.
- Calls: `aspis_core.state_only_hiding.state_only_selected_mask_value_loop2.body` (3333).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.state_only_selected_mask_value` — Funs.lean:3373
- Model: R0P/MaskValue.lean:52 (maskValue; maskClaimsR0 selected projection).
- Calls: `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ONE` (705); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS` (3064); `aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE` (3093); `aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS` (3073); `aspis_core.state_only_hiding.mask_power_26` (3227); `aspis_core.state_only_hiding.selected_mask_linears` (3207); `aspis_core.state_only_hiding.state_only_selected_mask_value_loop0` (3269); `aspis_core.state_only_hiding.state_only_selected_mask_value_loop1` (3315); `aspis_core.state_only_hiding.state_only_selected_mask_value_loop2` (3356).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.repeat`.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.Insts.CoreCloneClone.clone` — Funs.lean:1485
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.Insts.CoreCloneClone` — Funs.lean:1493
- Model: none.
- Calls: `aspis_core.field.QM31.Insts.CoreCloneClone.clone` (1485).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.Insts.CoreMarkerCopy` — Funs.lean:1502
- Model: none.
- Calls: `aspis_core.field.QM31.Insts.CoreCloneClone` (1493); `aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq` (124).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_core.field.QM31`; `aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31`; `core.cmp.PartialEq`; `core.cmp.PartialEq.ne.trait_default`.
- S1 direct: none in worklist.

### `aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once` — Funs.lean:2608
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_core.r0.Error.Allocation`.
- S1 direct: none in worklist.

### `aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError` — Funs.lean:2622
- Model: none.
- Calls: `aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once` (2608).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.r0.heap.filled` — Funs.lean:2637
- Model: none.
- Calls: `aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError` (2622).
- Pinned opaque externals: `alloc.vec.Vec.try_reserve_exact`.
- Externals/interfaces: `alloc.alloc.Global`; `alloc.vec.Vec`; `alloc.vec.Vec.new`; `alloc.vec.Vec.resize`; `alloc.vec.Vec.try_reserve_exact`; `aspis_core.r0.Error`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`; `core.result.Result.map_err`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.claims.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once` — Funs.lean:23570
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error.Allocation`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.claims.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError` — Funs.lean:23583
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.claims.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once` (23570).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.claims.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxSliceArrayQM3129Error.call_once` — Funs.lean:23543
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error.Allocation`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.claims.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxSliceArrayQM3129Error` — Funs.lean:23556
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.claims.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxSliceArrayQM3129Error.call_once` (23543).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.Prefix.record` — Funs.lean:12500
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `aspis_r1_cost_probe.r1_wire.Error.InvalidRow`; `core.result.Result.Err`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.Prefix.validated_record` — Funs.lean:12516
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.Prefix.record` (12500).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.ValidatedRecord`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.ValidatedRecord.payload` — Funs.lean:22862
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.slice.index.Slice.index`; `core.slice.index.SliceIndexRangeFromUsizeSlice`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.validated_limb` — Funs.lean:22873
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`; `Slice.index_usize`; `core.num.U32.from_le_bytes`.
- S1 direct: verifier:22878 [ii]: only callers pass at in {0,4,8,12} (r1_wire.rs:199,200); verifier:22880 [ii]: same; verifier:22882 [ii]: same.

### `aspis_r1_cost_probe.r1_wire.validated_values_loop.body` — Funs.lean:22892
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.validated_limb` (22873).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.update`; `aspis_core.field.QM31`; `core.slice.index.Slice.index`; `core.slice.index.SliceIndexRangeUsizeSlice`.
- S1 direct: verifier:22900 [ii]: value < N (rs:196); 32*value+32 <= 32*N, and 32*N is computed with checked_mul at r1_wire.rs:281, slice get(byte_offset..end) at :287 range-checks the payload; verifier:22901 [ii]: value < N (rs:196); 32*value+32 <= 32*N, and 32*N is computed with checked_mul at r1_wire.rs:281, slice get(byte_offset..end) at :287 range-checks the payload; verifier:22902 [ii]: value < N (rs:196); 32*value+32 <= 32*N, and 32*N is computed with checked_mul at r1_wire.rs:281, slice get(byte_offset..end) at :287 range-checks the payload; verifier:22914 [ii]: value < N (rs:196); 32*value+32 <= 32*N, and 32*N is computed with checked_mul at r1_wire.rs:281, slice get(byte_offset..end) at :287 range-checks the payload.

### `aspis_r1_cost_probe.r1_wire.validated_values_loop` — Funs.lean:22922
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.validated_values_loop.body` (22892).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.validated_values` — Funs.lean:22936
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_r1_cost_probe.r1_wire.validated_values_loop` (22922).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.repeat`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k` — Funs.lean:22948
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.ValidatedRecord.payload` (22862); `aspis_r1_cost_probe.r1_wire.validated_values` (22936).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error.InvalidRow`; `aspis_r1_cost_probe.r1_wire.Error.Length`; `core.result.Result.Err`; `core.result.Result.Ok`; `core.slice.Slice.get`; `core.slice.index.SliceIndexRangeUsizeSlice`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.claims` — Funs.lean:23595
- Model: R1SelectedOpeningData.lean (Payloads/data; claims layout join owed).
- Calls: `aspis_core.field.QM31.Insts.CoreMarkerCopy` (1502); `aspis_core.field.QM31.ZERO` (855); `aspis_core.r0.heap.filled` (2637); `aspis_r1_cost_probe.r1_semantic.claims.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError` (23583); `aspis_r1_cost_probe.r1_semantic.claims.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxSliceArrayQM3129Error` (23556); `aspis_r1_cost_probe.r1_wire.Prefix.validated_record` (12516); `aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k` (22948).
- Pinned opaque externals: `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from`; `alloc.vec.Vec.into_boxed_slice`.
- Externals/interfaces: `Array.Insts.CoreMarkerCopy`; `Array.index_mut_usize`; `Array.repeat`; `Array.update`; `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from`; `alloc.alloc.Global`; `alloc.vec.Vec.into_boxed_slice`; `aspis_core.field.QM31`; `aspis_r1_cost_probe.r1_wire.Error`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`; `core.result.Result.map_err`.
- S1 direct: none in worklist.

### `aspis_core.field.M31.reduce_u64` — Funs.lean:374
- Model: none.
- Calls: `aspis_core.field.reduce_u64` (247).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.semantic_boundary_loop.body` — Funs.lean:23209
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `core.convert.num.FromU64U32.from`.
- S1 direct: verifier:23221 [iii]: 29 canonical limbs sum < 2^36 (r1_semantic.rs:129-130; 29*(P-1)); verifier:23226 [iii]: 29 canonical limbs sum < 2^36 (r1_semantic.rs:129-130; 29*(P-1)); verifier:23231 [iii]: 29 canonical limbs sum < 2^36 (r1_semantic.rs:129-130; 29*(P-1)); verifier:23236 [iii]: 29 canonical limbs sum < 2^36 (r1_semantic.rs:129-130; 29*(P-1)); verifier:23238 [ii]: i<28.

### `aspis_r1_cost_probe.r1_semantic.semantic_boundary_loop` — Funs.lean:23246
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.semantic_boundary_loop.body` (23209).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.semantic_boundary` — Funs.lean:23261
- Model: none.
- Calls: `aspis_core.field.M31.reduce_u64` (374); `aspis_r1_cost_probe.r1_semantic.semantic_boundary_loop` (23246).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.mul_add.PP` — Funs.lean:2079
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.mul_add.closure.Insts.CoreOpsFunctionFnTupleU64U64.call` — Funs.lean:2065
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.num.U64.wrapping_add`.
- S1 direct: verifier:2071 [i]: constant shift 31; verifier:2072 [iii]: none needed: (x&P)<2^31 and (x>>31)<2^33 for every u64, so the sum is < 2^34.

### `aspis_core.field.QM31.mul_add` — Funs.lean:2089
- Model: none.
- Calls: `aspis_core.field.P` (189); `aspis_core.field.QM31.mul_add.PP` (2079); `aspis_core.field.QM31.mul_add.closure.Insts.CoreOpsFunctionFnTupleU64U64.call` (2065); `aspis_core.field.reduce_u64` (247).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.num.U64.wrapping_add`; `core.num.U64.wrapping_sub`.
- S1 direct: verifier:2111 [iii]: each u64 limb product of two limbs < P is <= (P-1)^2 < 2^62 (u32 widened to u64 before the product); verifier:2113 [iii]: c*g + PP <= 2*PP < 2^63 (PP = P^2 constant); verifier:2114 [iii]: each u64 limb product of two limbs < P is <= (P-1)^2 < 2^62 (u32 widened to u64 before the product); verifier:2115 [iii]: c*g + PP - d*h: PP > d*h since d < P, no underflow; verifier:2119 [iii]: each u64 limb product of two limbs < P is <= (P-1)^2 < 2^62 (u32 widened to u64 before the product); verifier:2120 [iii]: each u64 limb product of two limbs < P is <= (P-1)^2 < 2^62 (u32 widened to u64 before the product); verifier:2121 [iii]: c*h + d*g <= 2(P-1)^2 < 2^63; verifier:2125 [iii]: each u64 limb product of two limbs < P is <= (P-1)^2 < 2^62 (u32 widened to u64 before the product); verifier:2126 [iii]: a*e + PP <= 2*PP < 2^63; verifier:2127 [iii]: each u64 limb product of two limbs < P is <= (P-1)^2 < 2^62 (u32 widened to u64 before the product); verifier:2128 [iii]: a*e + PP - b*f: PP > b*f since b,f < P, no underflow; verifier:2129 [iii]: 2 * u with u = partial(c*g + PP - d*h) <= (P-1) + 2^32 (fold of a value < 2^63): 2u < 2^34, no wrap; verifier:2130 [iii]: running sum a*e + PP - b*f + 2u < 2^63 + 2^34; verifier:2131 [i]: 3 * p with p = P as u64 a compile-time constant: constant-operand product; verifier:2132 [iii]: running sum + 3p < 2^63 + 2^35; verifier:2133 [iii]: subtracting v <= 3p: partial sum >= 3p >= v (v = partial(c*h + d*g) <= (P-1) + 2^32 - 1 = 3p), so no underflow; this is why the constant 3*p is added; verifier:2136 [iii]: adds the addend limb < P: total < 2^64; verifier:2138 [iii]: each u64 limb product of two limbs < P is <= (P-1)^2 < 2^62 (u32 widened to u64 before the product); verifier:2139 [iii]: each u64 limb product of two limbs < P is <= (P-1)^2 < 2^62 (u32 widened to u64 before the product); verifier:2140 [iii]: a*f + b*e <= 2(P-1)^2 < 2^63; verifier:2141 [iii]: running sum of two products plus u (< 3*2^31) plus 2v (< 3*2^32): < 2^64; verifier:2142 [iii]: running sum of two products plus u (< 3*2^31) plus 2v (< 3*2^32): < 2^64; verifier:2143 [iii]: running sum of two products plus u (< 3*2^31) plus 2v (< 3*2^32): < 2^64; verifier:2146 [iii]: adds the addend limb < P: total < 2^64; verifier:2148 [iii]: each u64 limb product of two limbs < P is <= (P-1)^2 < 2^62 (u32 widened to u64 before the product); verifier:2149 [iii]: each u64 limb product of two limbs < P is <= (P-1)^2 < 2^62 (u32 widened to u64 before the product); verifier:2150 [iii]: a*g + c*e <= 2(P-1)^2 < 2^63; verifier:2151 [i]: 2 * PP: product of literal 2 and the compile-time constant PP = P*P; verifier:2152 [iii]: a*g + c*e + 2PP <= 4PP - 4P + 2 < 2^64; verifier:2153 [iii]: each u64 limb product of two limbs < P is <= (P-1)^2 < 2^62 (u32 widened to u64 before the product); verifier:2154 [iii]: subtracting b*h then d*f (each <= (P-1)^2) from a sum >= 2PP: stays >= 0 (2PP - 2(P-1)^2 > 0); verifier:2155 [iii]: each u64 limb product of two limbs < P is <= (P-1)^2 < 2^62 (u32 widened to u64 before the product); verifier:2156 [iii]: subtracting b*h then d*f (each <= (P-1)^2) from a sum >= 2PP: stays >= 0 (2PP - 2(P-1)^2 > 0); verifier:2159 [iii]: adds the addend limb < P: total < 4P^2 + P < 2^64; verifier:2161 [iii]: each u64 limb product of two limbs < P is <= (P-1)^2 < 2^62 (u32 widened to u64 before the product); verifier:2162 [iii]: each u64 limb product of two limbs < P is <= (P-1)^2 < 2^62 (u32 widened to u64 before the product); verifier:2163 [iii]: sum of up to four products each <= (P-1)^2: <= 4(P-1)^2 < 2^64; verifier:2164 [iii]: each u64 limb product of two limbs < P is <= (P-1)^2 < 2^62 (u32 widened to u64 before the product); verifier:2165 [iii]: sum of up to four products each <= (P-1)^2: <= 4(P-1)^2 < 2^64; verifier:2166 [iii]: each u64 limb product of two limbs < P is <= (P-1)^2 < 2^62 (u32 widened to u64 before the product); verifier:2167 [iii]: sum of up to four products each <= (P-1)^2: <= 4(P-1)^2 < 2^64; verifier:2170 [iii]: adds the addend limb < P: 4(P-1)^2 + P < 2^64.

### `aspis_r1_cost_probe.r1_semantic.semantic_value_loop.body` — Funs.lean:23160
- Model: none.
- Calls: `aspis_core.field.QM31.mul_add` (2089).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:23169 [ii]: i > 0 (rs:197); i starts at 28.

### `aspis_r1_cost_probe.r1_semantic.semantic_value_loop` — Funs.lean:23180
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.semantic_value_loop.body` (23160).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.semantic_value` — Funs.lean:23196
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_r1_cost_probe.r1_semantic.semantic_value_loop` (23180).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated` — Funs.lean:12536
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`; `Array.to_slice`; `aspis_r1_cost_probe.r1_wire.Error.RowOrder`; `core.result.Result.Err`; `core.result.Result.Ok`.
- S1 direct: verifier:12550 [ii]: row <= 26 < 96 at EVERY caller: semantic_validated checks row<=24 (r1_wire.rs:357); circle_validated matches only 25|26 (r1_wire.rs:370-373); sample_block calls parse_record(row,..) first, row_shape accepts only 0..=26 (r1_wire.rs:39-48, :348); r1_wire.rs:944 guards row>24 before :949; verifier:12562 [ii]: next_row == row (check r1_wire.rs:327) and row <= 26 as above => next_row+1 <= 27.

### `aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed` — Funs.lean:12570
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row` — Funs.lean:12581
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.qm31_digits_loop0.body` — Funs.lean:9595
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `Array.update`; `core.num.U32.from_le_bytes`.
- S1 direct: verifier:9603 [ii]: i < 8 by guard sampler.rs:24; verifier:9605 [ii]: 4*i+1 <= 29; verifier:9607 [ii]: <=30; verifier:9609 [ii]: <=31; verifier:9614 [ii]: i < 8 guard.

### `aspis_r1_cost_probe.sampler.qm31_digits_loop0` — Funs.lean:9622
- Model: none.
- Calls: `aspis_r1_cost_probe.sampler.qm31_digits_loop0.body` (9595).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.qm31_div_pass_loop.body` — Funs.lean:9544
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `core.convert.num.FromU64U32.from`.
- S1 direct: verifier:9551 [ii]: j - 1 under `while j > 0` (sampler.rs:11; Lean `j > 0` guard); j starts at 8; verifier:9552 [iii]: the shift amount is the literal 32 (< 64) and remainder < P < 2^31, so remainder << 32 loses no bits (< 2^63); remainder starts 0 and is reassigned `dividend % P` (sampler.rs:15) so remainder < P at every entry.

### `aspis_r1_cost_probe.sampler.qm31_div_pass_loop` — Funs.lean:9569
- Model: none.
- Calls: `aspis_r1_cost_probe.sampler.qm31_div_pass_loop.body` (9544).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.qm31_div_pass` — Funs.lean:9582
- Model: none.
- Calls: `aspis_r1_cost_probe.sampler.qm31_div_pass_loop` (9569).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.qm31_digits_loop1.body` — Funs.lean:9636
- Model: none.
- Calls: `aspis_r1_cost_probe.sampler.qm31_div_pass` (9582).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.update`.
- S1 direct: verifier:9646 [ii]: i + 1 with i < 4 (`while i < 4`, sampler.rs:36).

### `aspis_r1_cost_probe.sampler.qm31_digits_loop1` — Funs.lean:9654
- Model: none.
- Calls: `aspis_r1_cost_probe.sampler.qm31_digits_loop1.body` (9636).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.qm31_digits` — Funs.lean:9668
- Model: none.
- Calls: `aspis_r1_cost_probe.sampler.qm31_digits_loop0` (9622); `aspis_r1_cost_probe.sampler.qm31_digits_loop1` (9654).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.repeat`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.qm31_sample` — Funs.lean:9681
- Model: none.
- Calls: `aspis_core.field.CM31.new` (1431); `aspis_r1_cost_probe.sampler.qm31_digits` (9668).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated` — Funs.lean:12590
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated` (12536); `aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed` (12570); `aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row` (12581); `aspis_r1_cost_probe.sampler.qm31_sample` (9681).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_core.field.QM31`; `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.Error.InvalidRow`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.semantic_round` — Funs.lean:23291
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.semantic_boundary` (23261); `aspis_r1_cost_probe.r1_semantic.semantic_value` (23196); `aspis_r1_cost_probe.r1_wire.Prefix.validated_record` (12516); `aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated` (12590); `aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k` (22948).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.update`; `aspis_core.field.QM31`; `aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31`; `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.Error.Boundary`; `aspis_r1_cost_probe.r1_wire.SemanticTranscript`; `core.cmp.PartialEq.ne.trait_default`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: verifier:23303 [ii]: round is a literal 0..9 at all ten call sites (r1_semantic.rs:248-285 and the prover variant 299-327) => row <= 24.

### `aspis_r1_cost_probe.r1_semantic.semantic_rounds` — Funs.lean:23361
- Model: R3SemanticEquationCore.lean (Equations; no emitted loop counterpart).
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_r1_cost_probe.r1_semantic.semantic_round` (23291); `aspis_r1_cost_probe.r1_wire.Prefix.validated_record` (12516); `aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k` (22948).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.repeat`; `aspis_core.field.QM31`; `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.SemanticTranscript`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once` — Funs.lean:23131
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error.Public`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError` — Funs.lean:23145
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once` (23131).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:23062
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:23079
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (23062).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:23096
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (23079).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:23112
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (23062); `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (23096).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:22992
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:23000 [ii]: i<10 (from_fn over the 10-element mask array), so <=25; claims[0] indexed with bounds check.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:23010
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (22992).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:23027
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (23010).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:23043
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (22992); `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (23027).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.Prefix.payload` — Funs.lean:22739
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.Prefix.record` (12500).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`; `core.slice.index.Slice.index`; `core.slice.index.SliceIndexRangeFromUsizeSlice`.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.sub` — Funs.lean:446
- Model: none.
- Calls: `aspis_core.field.M31.sub` (220).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.sub` — Funs.lean:665
- Model: none.
- Calls: `aspis_core.field.CM31.sub` (446).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.square_n_loop.body` — Funs.lean:280
- Model: none.
- Calls: `aspis_core.field.M31.mul` (266).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_core.field.square_n_loop` — Funs.lean:297
- Model: none.
- Calls: `aspis_core.field.square_n_loop.body` (280).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.square_n` — Funs.lean:309
- Model: none.
- Calls: `aspis_core.field.square_n_loop` (297).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.M31.inv` — Funs.lean:320
- Model: none.
- Calls: `aspis_core.field.M31.mul` (266); `aspis_core.field.square_n` (309).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.inv` — Funs.lean:358
- Model: none.
- Calls: `aspis_core.field.M31.add` (196); `aspis_core.field.M31.inv` (320); `aspis_core.field.M31.mul` (266); `aspis_core.field.M31.neg` (346).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.mul` — Funs.lean:407
- Model: none.
- Calls: `aspis_core.field.M31.mul` (266); `aspis_core.field.M31.reduce_u64` (374); `aspis_core.field.M31.sub` (220).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: verifier:417 [iii]: u64::from(u32)+u64::from(u32): cannot wrap for any u32 inputs (type bound); verifier:422 [iii]: u64::from(u32)+u64::from(u32): cannot wrap for any u32 inputs (type bound); verifier:423 [iii]: (a+b)*(c+d) with a,b,c,d < P: each sum < 2P < 2^32, product < 2^64 (field.rs:311-314 comment). Requires components < 2^31 (canonical); fails for arbitrary u32.

### `aspis_core.field.CM31.neg` — Funs.lean:435
- Model: none.
- Calls: `aspis_core.field.M31.neg` (346).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.square` — Funs.lean:384
- Model: none.
- Calls: `aspis_core.field.M31.double` (211); `aspis_core.field.M31.mul` (266); `aspis_core.field.M31.reduce_u64` (374); `aspis_core.field.P` (189).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: verifier:390 [iii]: a, b < P so a + b < 2P fits u64 (u32 values widened to u64 first); verifier:393 [iii]: a, b < P so a + b < 2P fits u64 (u32 values widened to u64 first); verifier:395 [iii]: a + P - b: (a + P) >= b since b < P, no underflow; verifier:396 [iii]: (a+b) <= 2P-2 and (a+P-b) <= 2P-1, product <= (2P-2)(2P-1) < 4P^2 = 2^64 - 2^34 + 4 < 2^64: no wrap (the Rust comment at field.rs:327-328 states 'product strictly below 2^64').

### `aspis_core.field.M31.is_zero` — Funs.lean:156
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.is_zero` — Funs.lean:165
- Model: none.
- Calls: `aspis_core.field.M31.is_zero` (156).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.is_zero` — Funs.lean:177
- Model: none.
- Calls: `aspis_core.field.CM31.is_zero` (165).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.mul_by_r` — Funs.lean:235
- Model: none.
- Calls: `aspis_core.field.M31.add` (196); `aspis_core.field.M31.double` (211); `aspis_core.field.M31.sub` (220).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.try_inv` — Funs.lean:459
- Model: none.
- Calls: `aspis_core.field.CM31.inv` (358); `aspis_core.field.CM31.mul` (407); `aspis_core.field.CM31.neg` (435); `aspis_core.field.CM31.square` (384); `aspis_core.field.CM31.sub` (446); `aspis_core.field.QM31.is_zero` (177); `aspis_core.field.mul_by_r` (235).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.circle.secure_circle_point_from_parameter` — Funs.lean:713
- Model: none.
- Calls: `aspis_core.field.QM31.ONE` (705); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.square` (504); `aspis_core.field.QM31.sub` (665); `aspis_core.field.QM31.try_inv` (459).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_core.circle.CirclePointError.SingularParameter`; `core.result.Result.Err`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.ZERO` — Funs.lean:738
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.circle.secure_ood_circle_point_from_parameter` — Funs.lean:746
- Model: none.
- Calls: `aspis_core.circle.secure_circle_point_from_parameter` (713); `aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq` (109); `aspis_core.field.CM31.ZERO` (738).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_core.circle.CirclePointError`; `aspis_core.circle.CirclePointError.ParameterInCm31Subfield`; `aspis_core.circle.SecureCirclePoint`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.ONE` — Funs.lean:1423
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS` — Funs.lean:3515
- Model: none.
- Calls: `aspis_core.field.CM31.ONE` (1423); `aspis_core.field.CM31.ZERO` (738).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_core.transcript.circle_fallback_point` — Funs.lean:3527
- Model: none.
- Calls: `aspis_core.circle.secure_ood_circle_point_from_parameter` (746); `aspis_core.field.QM31.ONE` (705); `aspis_core.field.QM31.ZERO` (855); `aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS` (3515).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `core.result.Result.Err`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint.call_once` — Funs.lean:22762
- Model: none.
- Calls: `aspis_core.transcript.circle_fallback_point` (3527).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_core.r0_transcript.CircleRow.First`; `aspis_core.r0_transcript.CircleRow.Second`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint` — Funs.lean:22779
- Model: none.
- Calls: `aspis_r1_cost_probe.sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint.call_once` (22762).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.circle_sample` — Funs.lean:22792
- Model: none.
- Calls: `aspis_core.circle.secure_ood_circle_point_from_parameter` (746); `aspis_r1_cost_probe.sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint` (22779); `aspis_r1_cost_probe.sampler.qm31_sample` (9681).
- Pinned opaque externals: `core.result.Result.unwrap_or_else`.
- Externals/interfaces: `core.result.Result.unwrap_or_else`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated` — Funs.lean:22807
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated` (12536); `aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed` (12570); `aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row` (12581); `aspis_r1_cost_probe.sampler.circle_sample` (22792).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_core.circle.SecureCirclePoint`; `aspis_core.r0_transcript.CircleRow.First`; `aspis_core.r0_transcript.CircleRow.Second`; `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.Error.InvalidRow`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.SemanticTranscript.impl.state` — Funs.lean:12360
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:13887
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:13906
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (13887).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:13923
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (13906).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:13937
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (13887); `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (13923).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31.call_once` — Funs.lean:13854
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31` — Funs.lean:13871
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31.call_once` (13854).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error.call_once` — Funs.lean:13823
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_core.state_only_prefix.r0.Error.Public`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error` — Funs.lean:13839
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error.call_once` (13823).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body` — Funs.lean:22264
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.QM31.sub` (665).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`.
- S1 direct: verifier:22273 [ii]: index - 1 under `while index > 0` (Selectors::expand, :152); verifier:22277 [ii]: 2 * index with index < len <= N/2 (len doubles per coordinate from 1; Selectors::expand is called only from Selectors::at_point (:163-164) with 6 coordinates for N = 64 and 4 coordinates for N = 16), so 2*index + 1 < N; verifier:22279 [ii]: 2 * index with index < len <= N/2 (len doubles per coordinate from 1; Selectors::expand is called only from Selectors::at_point (:163-164) with 6 coordinates for N = 64 and 4 coordinates for N = 16), so 2*index + 1 < N; verifier:22280 [ii]: 2 * index + 1 <= N - 1 as above.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0` — Funs.lean:22290
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body` (22264).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0.body` — Funs.lean:22307
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0` (22290).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.slice.iter.IteratorSliceIter.next`.
- S1 direct: verifier:22322 [ii]: len * 2 with len <= 32 before the last doubling (<= 6 coordinates) so len <= 64.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0` — Funs.lean:22330
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0.body` (22307).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand` — Funs.lean:22346
- Model: none.
- Calls: `aspis_core.field.QM31.ONE` (705); `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0` (22330).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.repeat`; `Array.update`; `SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.at_point` — Funs.lean:22363
- Model: R0P/SemDecision.lean:68 (selAt).
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand` (22346).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_core.field.QM31`; `core.array.Array.index`; `core.ops.index.IndexSlice`; `core.slice.index.SliceIndexRangeFromUsizeSlice`; `core.slice.index.SliceIndexRangeToUsizeSlice`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point` — Funs.lean:22388
- Model: R0P/SemDecision.lean:68 (selAt).
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.at_point` (22363).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_SCRATCH` — Funs.lean:21603
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.constants.ACTIVE_ROW_MASKS` — Funs.lean:21914
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis_loop0.body` — Funs.lean:21947
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_statement.pool_v1.pair_forest_copy_terminal.constants.ACTIVE_ROW_MASKS` (21914).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.to_slice`; `Array.update`; `Slice.len`.
- S1 direct: verifier:21979 [ii]: block + 1 under `while block < constants::ACTIVE_ROW_MASKS.len()` (64) in Selectors::active_mask_basis.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis_loop0` — Funs.lean:21988
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis_loop0.body` (21947).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis.MASKS` — Funs.lean:21935
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis_loop1.body` — Funs.lean:22006
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis.MASKS` (21935).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.to_slice`; `Slice.len`.
- S1 direct: verifier:22081 [ii]: coordinate + 1 under `while coordinate < MASKS.len()` (7).

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis_loop1` — Funs.lean:22090
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis_loop1.body` (22006).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis` — Funs.lean:22108
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis_loop0` (21988); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis_loop1` (22090).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.repeat`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active` — Funs.lean:22125
- Model: R0P/Copy.lean:40 (copyActiveLiteral).
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis` (22108).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_residual` — Funs.lean:21676
- Model: R0P/Copy.lean:111 (copyResidual).
- Calls: `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.sub` (665).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1` — Funs.lean:22138
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATE_GROUPS` — Funs.lean:20510
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATE_LOCALS` — Funs.lean:20234
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_group_local_coordinates_loop.body` — Funs.lean:20524
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATE_GROUPS` (20510); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATE_LOCALS` (20234).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_mut_usize`; `Array.index_usize`; `Array.to_slice`; `Array.update`; `Slice.len`.
- S1 direct: verifier:20549 [i]: coordinate + 1 under `while coordinate < COPY_GROUP_LOCAL_COORDINATE_GROUPS.len()`; const-evaluated.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_group_local_coordinates_loop` — Funs.lean:20559
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_group_local_coordinates_loop.body` (20524).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_group_local_coordinates` — Funs.lean:20575
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_group_local_coordinates_loop` (20559).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.repeat`; `core.num.U8.MAX`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATES` — Funs.lean:20588
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_group_local_coordinates` (20575).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATE_GROUPS` — Funs.lean:20219
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATE_LOCALS` — Funs.lean:21197
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATE_PATTERNS` — Funs.lean:21449
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_pattern_local_coordinates_loop.body` — Funs.lean:21464
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATE_GROUPS` (20219); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATE_LOCALS` (21197); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATE_PATTERNS` (21449).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_mut_usize`; `Array.index_usize`; `Array.to_slice`; `Array.update`; `Slice.len`.
- S1 direct: verifier:21496 [i]: coordinate + 1 under `while coordinate < COPY_PATTERN_LOCAL_COORDINATE_GROUPS.len()`; const fn used only in the const COPY_PATTERN_LOCAL_COORDINATES (:622).

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_pattern_local_coordinates_loop` — Funs.lean:21507
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_pattern_local_coordinates_loop.body` (21464).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_pattern_local_coordinates` — Funs.lean:21524
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_pattern_local_coordinates_loop` (21507).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.repeat`; `core.num.U8.MAX`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATES` — Funs.lean:21538
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_pattern_local_coordinates` (21524).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_PATTERN_OFFSET` — Funs.lean:21172
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_WEIGHT_OFFSET` — Funs.lean:20321
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.selected_binary_weight` — Funs.lean:21436
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.accumulate_endpoint_selector_tensor_basis` — Funs.lean:21548
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATES` (20588); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATES` (21538); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_PATTERN_OFFSET` (21172); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_WEIGHT_OFFSET` (20321); `aspis_statement.pool_v1.pair_forest_copy_terminal.selected_binary_weight` (21436).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Slice.index_usize`; `Slice.update`; `core.convert.num.FromUsizeU16.from`; `core.convert.num.FromUsizeU8.from`.
- S1 direct: verifier:21558 [ii]: side + usize::from(endpoint.slot): side is the literal 0 or 2 at both callers (pair_forest_copy_terminal.rs:1054-1068), slot is a u8 from the generated link table with values 0 or 1; verifier:21561 [i]: row >> 4: shift by the literal 4 (< 64) cannot wrap; verifier:21569 [ii]: COPY_SELECTOR_TENSOR_WEIGHT_OFFSET (30) + group_local, group_local is a u8 widened to usize (<= 255): sum <= 285; verifier:21587 [ii]: COPY_SELECTOR_TENSOR_PATTERN_OFFSET (60) + pattern_local, pattern_local is a u8 widened to usize (<= 255): sum <= 315; verifier:21593 [ii]: COPY_SELECTOR_TENSOR_PATTERN_OFFSET (60) + pattern_local, pattern_local is a u8 widened to usize (<= 255): sum <= 315.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_LINKS` — Funs.lean:19253
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_core.field.M31.ONE` — Funs.lean:1384
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq` — Funs.lean:21614
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight` — Funs.lean:21631
- Model: none.
- Calls: `aspis_core.field.M31.ONE` (1384); `aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq` (21614).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.PrivateTransfer`; `aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Withdrawal`; `core.convert.num.FromU32Bool.from`; `core.convert.num.FromU32U8.from`.
- S1 direct: verifier:21658 [ii]: shift amount weight_level < 64 (wrapping_shr masks the amount to 6 bits); I counted the generated table: weight_level in 0..=19 over all entries; verifier:21661 [ii]: 1 - bit where bit = (x >> k) & 1 in {0,1} (mask in the same expression), so no wrap; verifier:21665 [ii]: shift amount weight_level < 64 (wrapping_shr masks the amount to 6 bits); I counted the generated table: weight_level in 0..=19 over all entries.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop.body` — Funs.lean:22148
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1` (22138); `aspis_statement.pool_v1.pair_forest_copy_terminal.accumulate_endpoint_selector_tensor_basis` (21548); `aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_LINKS` (19253); `aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight` (21631).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `alloc.vec.Vec.deref_mut`.
- S1 direct: verifier:22180 [ii]: link_index<136.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop` — Funs.lean:22190
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop.body` (22148).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_GROUP_OFFSETS` — Funs.lean:20999
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_COORDINATE_PATTERNS` — Funs.lean:21009
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values_loop0_loop0.body` — Funs.lean:21023
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_COORDINATE_PATTERNS` (21009); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_GROUP_OFFSETS` (20999).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `core.convert.num.FromUsizeU8.from`.
- S1 direct: verifier:21031 [ii]: group + 1 under `while group < values.len()` (4); verifier:21049 [ii]: coordinate + 1 under `while coordinate < COPY_PATTERN_GROUP_OFFSETS[group+1]` (const table, <= 26).

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values_loop0_loop0` — Funs.lean:21058
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values_loop0_loop0.body` (21023).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values_loop0.body` — Funs.lean:21077
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_GROUP_OFFSETS` (20999); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values_loop0_loop0` (21058).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.to_slice`; `Slice.len`.
- S1 direct: verifier:21096 [ii]: group + 1 under `while group < values.len()` (4).

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values_loop0` — Funs.lean:21105
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values_loop0.body` (21077).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values` — Funs.lean:21123
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values_loop0` (21105).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_GROUP_OFFSETS` — Funs.lean:21212
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_core.field.M31.ZERO` — Funs.lean:1376
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop0.body` — Funs.lean:20598
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATES` (20588); `aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_LINKS` (19253).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.to_slice`; `Array.update`; `Slice.len`.
- S1 direct: verifier:20623 [i]: counts[..] += 1 (u16): at most 2 * 136 = 272 increments over 30 counters (COPY_LINKS has 136 entries); const-evaluated; verifier:20626 [i]: 2 + link.consumer.slot (slot is a small constant in the generated table); const-evaluated; verifier:20633 [i]: counts[..] += 1 (u16): at most 2 * 136 = 272 increments over 30 counters (COPY_LINKS has 136 entries); const-evaluated; verifier:20635 [i]: link_index + 1 under `while link_index < COPY_LINKS.len()` (136); const-evaluated.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop0` — Funs.lean:20644
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop0.body` (20598).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop1.body` — Funs.lean:20660
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.to_slice`; `Array.update`; `Slice.len`.
- S1 direct: verifier:20673 [i]: coordinate + 1 under `while coordinate < counts.len()` (30); const-evaluated; verifier:20674 [i]: offsets[c] + counts[c] (u16): prefix sums <= 272; const-evaluated; verifier:20676 [i]: coordinate + 1 under `while coordinate < counts.len()` (30); const-evaluated.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop1` — Funs.lean:20685
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop1.body` (20660).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets` — Funs.lean:20702
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop0` (20644); `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop1` (20685).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.repeat`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_TAG_COORDINATE_OFFSETS` — Funs.lean:20718
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets` (20702).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_TAG_TERMS` — Funs.lean:20403
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop0.body` — Funs.lean:20728
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_TAG_TERMS` (20403).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `core.convert.num.FromU64U32.from`; `core.convert.num.FromUsizeU8.from`.
- S1 direct: verifier:20749 [iii]: limb < P times tag <= 1124073607: <= (P-1)*1.13e9 < 2^62; verifier:20751 [iii]: raw[k] accumulates at most four such products: <= 4*(P-1)*1.13e9 ~ 9.7e18 < 2^64 = 1.8e19; verifier:20755 [iii]: limb < P times tag <= 1124073607: <= (P-1)*1.13e9 < 2^62; verifier:20757 [iii]: raw[k] accumulates at most four such products: <= 4*(P-1)*1.13e9 ~ 9.7e18 < 2^64 = 1.8e19; verifier:20761 [iii]: limb < P times tag <= 1124073607: <= (P-1)*1.13e9 < 2^62; verifier:20763 [iii]: raw[k] accumulates at most four such products: <= 4*(P-1)*1.13e9 ~ 9.7e18 < 2^64 = 1.8e19; verifier:20767 [iii]: limb < P times tag <= 1124073607: <= (P-1)*1.13e9 < 2^62; verifier:20769 [iii]: raw[k] accumulates at most four such products: <= 4*(P-1)*1.13e9 ~ 9.7e18 < 2^64 = 1.8e19; verifier:20771 [ii]: index + 1 with index < chunk_end <= end <= 272 (end from COPY_TAG_COORDINATE_OFFSETS, a const table of u16 prefix sums <= 272).

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop0` — Funs.lean:20780
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop0.body` (20728).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop1.body` — Funs.lean:20798
- Model: none.
- Calls: `aspis_core.field.M31.add` (196); `aspis_core.field.M31.reduce_u64` (374).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.to_slice`; `Array.update`; `Slice.len`.
- S1 direct: verifier:20814 [ii]: limb + 1 under `while limb < output.len()` (4).

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop1` — Funs.lean:20823
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop1.body` (20798).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0.body` — Funs.lean:20840
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop0` (20780); `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop1` (20823).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.repeat`; `core.cmp.OrdUsize`; `core.cmp.min`.
- S1 direct: verifier:20852 [ii]: index + 4 with index < end <= 272 (`while index < end`, :706; end from the const table COPY_TAG_COORDINATE_OFFSETS <= 272).

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0` — Funs.lean:20869
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0.body` (20840).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot` — Funs.lean:20887
- Model: none.
- Calls: `aspis_core.field.CM31.new` (1431); `aspis_core.field.M31.ZERO` (1376); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_TAG_COORDINATE_OFFSETS` (20718); `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0` (20869).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.repeat`; `core.convert.num.FromUsizeU16.from`.
- S1 direct: verifier:20897 [ii]: coordinate + 1 indexes COPY_TAG_COORDINATE_OFFSETS; coordinate is below the caller's loop bound (rs:869-872 coordinate < COPY_GROUP_LOCAL_COORDINATE_GROUPS.len(); rs:889 coordinate+index < end <= 30).

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_value` — Funs.lean:20916
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot` (20887).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:20929
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_value` (20916).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: verifier:20940 [ii]: coordinate + index with index < 4 (from_fn over [QM31;4], `index < count`) and coordinate < end <= 30 (COPY_GROUP_LOCAL_GROUP_OFFSETS const table, :876).

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:20952
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (20929).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:20969
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (20952).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:20983
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (20929); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (20969).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:20331
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_WEIGHT_OFFSET` (20321).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Slice.index_usize`.
- S1 direct: verifier:20343 [ii]: index<count so coordinate+index<end; COPY_SELECTOR_TENSOR_WEIGHT_OFFSET const; result indexes scratch (bounds-checked); verifier:20346 [ii]: index<count so coordinate+index<end; COPY_SELECTOR_TENSOR_WEIGHT_OFFSET const; result indexes scratch (bounds-checked).

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:20356
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (20331).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:20373
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (20356).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:20387
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (20331); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (20373).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:20248
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATE_LOCALS` (20234).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `core.convert.num.FromUsizeU8.from`.
- S1 direct: verifier:20259 [ii]: index<count=min(4,end-coordinate) so coordinate+index<end; end from const table COPY_GROUP_LOCAL_GROUP_OFFSETS.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:20274
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (20248).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:20291
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (20274).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:20305
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (20248); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (20291).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_from_karatsuba_channel_sums.closure.Insts.CoreOpsFunctionFnTupleArrayU643CM31.call` — Funs.lean:1635
- Model: none.
- Calls: `aspis_core.field.M31.reduce_u64` (374); `aspis_core.field.M31.sub` (220).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_from_karatsuba_channel_sums` — Funs.lean:1656
- Model: none.
- Calls: `aspis_core.field.CM31.add` (678); `aspis_core.field.CM31.sub` (446); `aspis_core.field.mul_by_r` (235); `aspis_core.field.qm31_from_karatsuba_channel_sums.closure.Insts.CoreOpsFunctionFnTupleArrayU643CM31.call` (1635).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body` — Funs.lean:1683
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_mut_usize`; `Array.index_usize`; `Array.update`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: verifier:1702 [iii]: u32 canonical components widened: product < 2^62 (any u32 pair fits u64); verifier:1705 [iii]: sums[component][channel] accumulates N products each <= (P-1)^2; N <= 4 gives 4*(P-1)^2 < 2^64 (doc comment on qm31_accumulate_product_channels, field.rs:515-520).

### `aspis_core.field.qm31_accumulate_product_channels_loop0_loop0` — Funs.lean:1715
- Model: none.
- Calls: `aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body` (1683).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_accumulate_product_channels_loop0.body` — Funs.lean:1734
- Model: none.
- Calls: `aspis_core.field.qm31_accumulate_product_channels_loop0_loop0` (1715).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_accumulate_product_channels_loop0` — Funs.lean:1757
- Model: none.
- Calls: `aspis_core.field.qm31_accumulate_product_channels_loop0.body` (1734).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_accumulate_product_channels` — Funs.lean:1774
- Model: none.
- Calls: `aspis_core.field.CM31.add` (678); `aspis_core.field.M31.add` (196); `aspis_core.field.qm31_accumulate_product_channels_loop0` (1757).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products_small_loop.body` — Funs.lean:1804
- Model: none.
- Calls: `aspis_core.field.qm31_accumulate_product_channels` (1774).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:1816 [ii]: index < N (rs:553).

### `aspis_core.field.qm31_sum_products_small_loop` — Funs.lean:1824
- Model: none.
- Calls: `aspis_core.field.qm31_sum_products_small_loop.body` (1804).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products_small` — Funs.lean:1839
- Model: none.
- Calls: `aspis_core.field.qm31_from_karatsuba_channel_sums` (1656); `aspis_core.field.qm31_sum_products_small_loop` (1824).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.repeat`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products2` — Funs.lean:1855
- Model: none.
- Calls: `aspis_core.field.qm31_sum_products_small` (1839).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products3` — Funs.lean:1867
- Model: none.
- Calls: `aspis_core.field.qm31_sum_products_small` (1839).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products4` — Funs.lean:1879
- Model: none.
- Calls: `aspis_core.field.qm31_sum_products_small` (1839).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.qm31_sum_products_up_to4` — Funs.lean:21138
- Model: none.
- Calls: `aspis_core.field.QM31.mul` (588); `aspis_core.field.qm31_sum_products2` (1855); `aspis_core.field.qm31_sum_products3` (1867); `aspis_core.field.qm31_sum_products4` (1879).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop0_loop0.body` — Funs.lean:21222
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (20983); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (20387); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (20305); `aspis_statement.pool_v1.pair_forest_copy_terminal.qm31_sum_products_up_to4` (21138).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `core.array.from_fn`; `core.cmp.OrdUsize`; `core.cmp.min`.
- S1 direct: verifier:21235 [ii]: coordinate < end (Lean line 'if coordinate < end'; rs:885) so end - coordinate > 0; verifier:21261 [ii]: count = min(4, end-coordinate) <= end-coordinate, so coordinate+count <= end <= 30 (COPY_GROUP_LOCAL_GROUP_OFFSETS rs:564 = [0,9,15,26,30]).

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop0_loop0` — Funs.lean:21270
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop0_loop0.body` (21222).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop0.body` — Funs.lean:21291
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_GROUP_OFFSETS` (21212); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop0_loop0` (21270).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.to_slice`; `Slice.len`.
- S1 direct: verifier:21305 [ii]: group < values.len() = 4 (rs:882); group+1 <= 4 indexes the 5-entry COPY_GROUP_LOCAL_GROUP_OFFSETS; verifier:21317 [ii]: group < values.len() = 4 (rs:882); group+1 <= 4 indexes the 5-entry COPY_GROUP_LOCAL_GROUP_OFFSETS.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop0` — Funs.lean:21326
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop0.body` (21291).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_OUTPUT_COORDINATES` — Funs.lean:21182
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop1.body` — Funs.lean:21346
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATE_GROUPS` (20219); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATE_LOCALS` (21197); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_OUTPUT_COORDINATES` (21182); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_PATTERN_OFFSET` (21172).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.to_slice`; `Array.update`; `Slice.index_usize`; `Slice.len`; `core.convert.num.FromUsizeU8.from`.
- S1 direct: verifier:21374 [ii]: coordinate < COPY_PATTERN_LOCAL_COORDINATE_GROUPS.len() = 43 (rs:920, table rs:566); 60 + coordinate <= 102; verifier:21381 [ii]: coordinate < COPY_PATTERN_LOCAL_COORDINATE_GROUPS.len() = 43 (rs:920, table rs:566); 60 + coordinate <= 102.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop1` — Funs.lean:21390
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop1.body` (21346).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis` — Funs.lean:21409
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values` (21123); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop0` (21326); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop1` (21390).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.repeat`.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier.call_mut` — Funs.lean:1561
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.new` (1539).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnOnceTupleQM31PreparedQm31Multiplier.call_once` — Funs.lean:1576
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.new` (1539).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnOnceTupleQM31PreparedQm31Multiplier` — Funs.lean:1588
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnOnceTupleQM31PreparedQm31Multiplier.call_once` (1576).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier` — Funs.lean:1601
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier.call_mut` (1561); `P.Insts.CoreOpsFunctionFnOnceTupleQM31PreparedQm31Multiplier` (1588).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.from_m31` — Funs.lean:1442
- Model: none.
- Calls: `aspis_core.field.M31.ZERO` (1376).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.from_cm31` — Funs.lean:2056
- Model: none.
- Calls: `aspis_core.field.CM31.ZERO` (738).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.lift_m31` — Funs.lean:21768
- Model: none.
- Calls: `aspis_core.field.CM31.from_m31` (1442); `aspis_core.field.QM31.from_cm31` (2056).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_windowed_loop.body` — Funs.lean:21778
- Model: none.
- Calls: `aspis_core.field.QM31.mul` (588).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.to_slice`; `Array.update`; `Slice.len`.
- S1 direct: verifier:21792 [ii]: slot + 1 under `while slot < powers.len()` (8) in pattern_values_windowed.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_windowed_loop` — Funs.lean:21801
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_windowed_loop.body` (21778).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_window_loop.body` — Funs.lean:21716
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.QM31.add` (691).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:21726 [ii]: start in {0,1,2,8} (callers :314-317), slot<8, so <=15<16=openings.len(); verifier:21730 [ii]: slot<8.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_window_loop` — Funs.lean:21739
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_window_loop.body` (21716).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_window` — Funs.lean:21756
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_window_loop` (21739).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_windowed` — Funs.lean:21819
- Model: R0P/Copy.lean:57 (copyPatternValuesLiteral).
- Calls: `P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier` (1601); `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.sub` (665); `aspis_statement.pool_v1.pair_forest_copy_terminal.lift_m31` (21768); `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_windowed_loop` (21801); `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_window` (21756).
- Pinned opaque externals: `core.array.Array.map`.
- Externals/interfaces: `Array.index_usize`; `Array.repeat`; `Array.update`; `core.array.Array.map`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values` — Funs.lean:21901
- Model: R0P/Copy.lean:57 (copyPatternValuesLiteral).
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_windowed` (21819).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors` — Funs.lean:22211
- Model: R0P/Copy.lean:126 (copyEvaluateWithSelectors).
- Calls: `aspis_core.field.QM31.Insts.CoreCloneClone` (1493); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.mul` (588); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_SCRATCH` (21603); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active` (22125); `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_residual` (21676); `aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop` (22190); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis` (21409); `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values` (21901).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `alloc.vec.Vec.deref`; `alloc.vec.from_elem`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1` — Funs.lean:16354
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_H1_COLUMN` — Funs.lean:19232
- Model: none.
- Calls: `aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS` (3073); `aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1` (16354).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_G_COLUMN` — Funs.lean:19242
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_H1_COLUMN` (19232).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1` — Funs.lean:16365
- Model: none.
- Calls: `aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS` (3073); `aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1` (16354).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim` — Funs.lean:16378
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1` (16365).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:16385 [ii]: point in {0,1,2}, COLUMNS=28 => <=56; verifier:16386 [ii]: column<28 at all callers (from_fn over 16-element arrays z/succ_z/xor12_z; 16+column with column<10; SELECTED_H1/G constants), so index<=83<84=claims.len().

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:16593
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim` (16378).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:16611
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (16593).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:16628
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (16611).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:16642
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (16593); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (16628).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:16528
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim` (16378).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:16546
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (16528).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:16563
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (16546).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:16577
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (16528); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (16563).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:16463
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim` (16378).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:16481
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (16463).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:16498
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (16481).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:16512
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (16463); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (16498).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:16394
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1` (16354); `aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim` (16378).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: verifier:16403 [ii]: column<10 = STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS (from_fn array length), so <=25.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:16416
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (16394).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:16433
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (16416).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:16447
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (16394); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (16433).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0.body` — Funs.lean:22399
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.QM31.add` (691).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:22409 [ii]: guard `while index > 0` (SF:1294).

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0` — Funs.lean:22422
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0.body` (22399).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1.body` — Funs.lean:22440
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.QM31.add` (691).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:22450 [ii]: guard `while index > 0` (SF:1297).

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1` — Funs.lean:22463
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1.body` (22440).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.copy_variant` — Funs.lean:16674
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.PrivateTransfer`; `aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Withdrawal`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.PrivateTransfer`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.Withdrawal`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.invalid_withdrawal_amount` — Funs.lean:16658
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: verifier:16666 [i]: constant shift 30 < 32.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0.body` — Funs.lean:18472
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0` — Funs.lean:18495
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0.body` (18472).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0.body` — Funs.lean:18513
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0` (18495).
- Pinned opaque externals: `core.ops.range.Range.Insts.CoreCloneClone.clone`.
- Externals/interfaces: `core.clone.CloneUsize`; `core.ops.range.Range.Insts.CoreCloneClone.clone`; `core.slice.iter.IteratorSliceIter.next`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0` — Funs.lean:18538
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0.body` (18513).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high` — Funs.lean:18554
- Model: R0P/Path.lean:24 (g2SumHigh).
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0` (18538).
- Pinned opaque externals: none directly.
- Externals/interfaces: `SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.poseidon_selectors` — Funs.lean:19027
- Model: R0P/Path.lean:18 (g2High), :21 (g2Low), :24 (g2SumHigh).
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high` (18554).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`; `Array.to_slice`; `core.ops.range.Range`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row` — Funs.lean:17846
- Model: R0P/Copy.lean:25 (copySelectorRow).
- Calls: `aspis_core.field.QM31.mul` (588).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:17851 [i]: shift amount constant 4.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK` — Funs.lean:17893
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.INPUT_OCCUPANCY_ROW` — Funs.lean:17825
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.OUTPUT_OCCUPANCY_ROW` — Funs.lean:17815
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call` — Funs.lean:2201
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_pack_base4` — Funs.lean:2214
- Model: R0P/CoreExt.lean:38 (pack4 with concrete tower basis; arithmetic lane).
- Calls: `aspis_core.field.CM31.new` (1431); `aspis_core.field.M31.reduce_u64` (374); `aspis_core.field.P` (189); `aspis_core.field.QM31.Insts.CoreMarkerCopy` (1502); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call` (2201).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.repeat`; `Slice.len`; `aspis_core.field.QM31`; `core.array.Array.index_mut`; `core.convert.num.FromU64U32.from`; `core.ops.index.IndexMutSlice`; `core.slice.Slice.copy_from_slice`; `core.slice.index.SliceIndexRangeToUsizeSlice`.
- S1 direct: verifier:2239 [iii]: p - limb with limb < P <= p: no underflow; verifier:2240 [iii]: running sum of at most six terms each <= 2P: accumulator < 8P < 2^34, no wrap; verifier:2244 [iii]: 2*limb with limb < P: below 2^32, u64 does not wrap; verifier:2245 [iii]: running sum of at most six terms each <= 2P: accumulator < 8P < 2^34, no wrap; verifier:2249 [iii]: p - limb with limb < P <= p: no underflow; verifier:2250 [iii]: running sum of at most six terms each <= 2P: accumulator < 8P < 2^34, no wrap; verifier:2254 [iii]: p - limb with limb < P <= p: no underflow; verifier:2255 [iii]: running sum of at most six terms each <= 2P: accumulator < 8P < 2^34, no wrap; verifier:2256 [i]: 2 * p: literal 2 times the compile-time constant p = P as u64; verifier:2260 [iii]: 2*limb with limb < P: below 2^32, u64 does not wrap; verifier:2261 [iii]: 2*p - 2*limb: limb < P so 2p >= 2limb, no underflow; verifier:2262 [iii]: running sum of at most six terms each <= 2P: accumulator < 8P < 2^34, no wrap; verifier:2269 [iii]: running sum of at most six terms each <= 2P: accumulator < 8P < 2^34, no wrap; verifier:2270 [iii]: running sum of at most six terms each <= 2P: accumulator < 8P < 2^34, no wrap; verifier:2271 [iii]: 2*limb with limb < P: below 2^32, u64 does not wrap; verifier:2272 [iii]: running sum of at most six terms each <= 2P: accumulator < 8P < 2^34, no wrap; verifier:2273 [iii]: 2*limb with limb < P: below 2^32, u64 does not wrap; verifier:2274 [iii]: running sum of at most six terms each <= 2P: accumulator < 8P < 2^34, no wrap; verifier:2275 [iii]: p - limb with limb < P <= p: no underflow; verifier:2276 [iii]: running sum of at most six terms each <= 2P: accumulator < 8P < 2^34, no wrap; verifier:2283 [iii]: p - limb with limb < P <= p: no underflow; verifier:2284 [iii]: running sum of at most six terms each <= 2P: accumulator < 8P < 2^34, no wrap; verifier:2288 [iii]: running sum of at most six terms each <= 2P: accumulator < 8P < 2^34, no wrap; verifier:2292 [iii]: p - limb with limb < P <= p: no underflow; verifier:2293 [iii]: running sum of at most six terms each <= 2P: accumulator < 8P < 2^34, no wrap; verifier:2300 [iii]: running sum of at most six terms each <= 2P: accumulator < 8P < 2^34, no wrap; verifier:2304 [iii]: running sum of at most six terms each <= 2P: accumulator < 8P < 2^34, no wrap; verifier:2308 [iii]: running sum of at most six terms each <= 2P: accumulator < 8P < 2^34, no wrap.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:17672
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:17683 [ii]: group in first..=last, last=(start+N-1)/4 (SF:128-130); packed[group] index-checked at SF:139; every caller passes constant start and N (SF:406,407,426,525,535,570,1171,1198; test :1813); verifier:17684 [ii]: slot < 4 (from_fn over [_;4]); same bound; verifier:17687 [i]: start and N are literals at every call site (see 132); verifier:17690 [ii]: guarded by `source >= start` (SF:133) in the same branch.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:17701
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (17672).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:17719
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (17701).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:17733
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (17672); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (17719).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body` — Funs.lean:17750
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_core.field.qm31_pack_base4` (2214); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (17733).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.to_slice`; `Array.update`; `core.array.from_fn`; `core.iter.range.StepUsize`; `core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop` — Funs.lean:17780
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body` (17750).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted` — Funs.lean:17797
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop` (17780).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.ops.range.RangeInclusive.new`.
- S1 direct: verifier:17803 [i]: start + N - 1 with start a literal at every call site and N a fixed array length >= 2 (16,17,33,2,12,DIGEST_ELEMS,scalars); no empty array so N-1 never underflows; verifier:17804 [i]: start + N - 1 with start a literal at every call site and N a fixed array length >= 2 (16,17,33,2,12,DIGEST_ELEMS,scalars); no empty array so N-1 never underflows.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31` — Funs.lean:16727
- Model: none.
- Calls: `aspis_core.field.CM31.from_m31` (1442); `aspis_core.field.QM31.from_cm31` (2056).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_factored_loop.body` — Funs.lean:17559
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: verifier:17573 [ii]: lane in 0..DIGEST_ELEMS (=8) (for loop SF:615); verifier:17576 [ii]: same.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_factored_loop` — Funs.lean:17585
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_factored_loop.body` (17559).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.poseidon2.DIGEST_ELEMS` — Funs.lean:17145
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_factored` — Funs.lean:17604
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ONE` (705); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.sub` (665); `aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31` (16727); `aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_factored_loop` (17585); `aspis_statement.poseidon2.DIGEST_ELEMS` (17145).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.repeat`; `Array.update`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.variant_expected_output` — Funs.lean:17651
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.PrivateTransfer`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.Withdrawal`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_occupancy_lanes` — Funs.lean:17862
- Model: R0P/Occupancy.lean:17 (occupancyLanesLiteral; packing via CoreExt.pack4).
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row` (17846); `aspis_statement.pool_v1.pair_forest_semantic_terminal.INPUT_OCCUPANCY_ROW` (17825); `aspis_statement.pool_v1.pair_forest_semantic_terminal.OUTPUT_OCCUPANCY_ROW` (17815); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted` (17797); `aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_factored` (17604); `aspis_statement.pool_v1.pair_forest_semantic_terminal.variant_expected_output` (17651).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.poseidon2.RATE` — Funs.lean:16232
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_factored` — Funs.lean:18366
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ONE` (705); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.sub` (665); `aspis_statement.poseidon2.RATE` (16232).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.repeat`; `Array.update`.
- S1 direct: verifier:18395 [i]: RATE and the literal are consts (RATE=8, poseidon2); verifier:18406 [i]: RATE and the literal are consts (RATE=8, poseidon2); verifier:18417 [i]: RATE and the literal are consts (RATE=8, poseidon2); verifier:18428 [i]: RATE and the literal are consts (RATE=8, poseidon2); verifier:18439 [i]: RATE and the literal are consts (RATE=8, poseidon2); verifier:18450 [i]: RATE and the literal are consts (RATE=8, poseidon2); verifier:18461 [i]: RATE and the literal are consts (RATE=8, poseidon2).

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_path_lanes` — Funs.lean:18570
- Model: R0P/Path.lean:118 (pathLanes; packing via CoreExt.pack4).
- Calls: `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted` (17797); `aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_factored` (18366); `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high` (18554).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `Array.to_slice`; `core.ops.range.Range`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:18625
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_statement.poseidon2.RATE` (16232).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:18650
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (18625).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:18667
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (18650).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:18681
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (18625); `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (18667).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored` — Funs.lean:18697
- Model: R0P/Schedule.lean:50 (scheduleAbsorptionLiteral).
- Calls: `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (18681).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`; `core.array.from_fn`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.initial_variant_selectors` — Funs.lean:18794
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.PrivateTransfer`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.Withdrawal`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:18723
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_statement.poseidon2.RATE` (16232).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:18747
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (18723).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:18764
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (18747).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:18778
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (18723); `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (18764).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.spend.DOMAIN_NOTE` — Funs.lean:18602
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.spend.DOMAIN_NULLIFIER` — Funs.lean:18609
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.spend.DOMAIN_OWNER_KEY` — Funs.lean:18617
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption` — Funs.lean:18822
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.mul_m31` (1058); `aspis_core.field.QM31.sub` (665); `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored` (18697); `aspis_statement.pool_v1.pair_forest_semantic_terminal.initial_variant_selectors` (18794); `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (18778); `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high` (18554); `aspis_statement.poseidon2.RATE` (16232); `aspis_statement.spend.DOMAIN_NOTE` (18602); `aspis_statement.spend.DOMAIN_NULLIFIER` (18609); `aspis_statement.spend.DOMAIN_OWNER_KEY` (18617).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `Array.to_slice`; `Array.update`; `core.array.from_fn`; `core.ops.range.Range`.
- S1 direct: verifier:18887 [i]: poseidon2::RATE + 1 = 9: RATE is the const 8 (poseidon2.rs:57), both operands constant; verifier:18892 [i]: poseidon2::RATE + 1 = 9: RATE is the const 8 (poseidon2.rs:57), both operands constant.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_schedule_lanes` — Funs.lean:18920
- Model: R0P/Schedule.lean:69 (scheduleFamily; packing via CoreExt.pack4).
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted` (17797); `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption` (18822).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:18020
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:18031 [ii]: group in first..=last = 12..=20 (start=49,N=33) so 4*group<=80; verifier:18032 [ii]: slot<4 (from_fn over [QM31;4]), group<=20: source<=83; verifier:18035 [i]: start=49 at the only non-test caller (semantic_terminal.rs:528; test caller :1814 also 49), N=33; verifier:18038 [ii]: source>=start checked first.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:18049
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (18020).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:18067
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (18049).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:18081
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (18020); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (18067).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector_loop.body` — Funs.lean:18098
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.qm31_pack_base4` (2214); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (18081).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.to_slice`; `Array.update`; `core.array.from_fn`; `core.iter.range.StepUsize`; `core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector_loop` — Funs.lean:18130
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector_loop.body` (18098).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector` — Funs.lean:18148
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector_loop` (18130).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.ops.range.RangeInclusive.new`.
- S1 direct: verifier:18156 [i]: start=49,N=33 at every call site (:528,:1814); N>=1 so subtraction safe; verifier:18157 [i]: start=49,N=33 at every call site (:528,:1814); N>=1 so subtraction safe.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:17902
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row` (17846); `aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK` (17893).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: verifier:17911 [i]: both const (VALUE_AUXILIARY_BLOCK=63, SF:59); verifier:17913 [i]: local from the literal array [0,2,4] (SF:489): values 1008,1010,1012.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:17923
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (17902).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:17940
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (17923).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:17954
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (17902); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (17940).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0.body` — Funs.lean:18168
- Model: none.
- Calls: `aspis_core.field.QM31.square` (504); `aspis_core.field.QM31.sub` (665).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`.
- S1 direct: verifier:18182 [ii]: index<10.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0` — Funs.lean:18191
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0.body` (18168).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1.body` — Funs.lean:18208
- Model: none.
- Calls: `aspis_core.field.QM31.square` (504); `aspis_core.field.QM31.sub` (665).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`.
- S1 direct: verifier:18221 [ii]: 10 + index with index < 10 (`while index < 10`, :501): <= 19 < 33 = range.len(); verifier:18223 [ii]: index + 1 with index < 10.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1` — Funs.lean:18232
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1.body` (18208).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2.body` — Funs.lean:18249
- Model: none.
- Calls: `aspis_core.field.QM31.square` (504); `aspis_core.field.QM31.sub` (665).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`.
- S1 direct: verifier:18262 [ii]: index<10 so <=29<33=range.len(); verifier:18264 [ii]: index<10.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2` — Funs.lean:18273
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2.body` (18249).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop.body` — Funs.lean:17970
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:17979 [ii]: guard `while i > 0` (SF:187).

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop` — Funs.lean:17991
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop.body` (17970).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10` — Funs.lean:18007
- Model: R0P/Value.lean:15 (valueReconstruct10).
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop` (17991).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes` — Funs.lean:18290
- Model: R0P/Value.lean:30 (valueRange; packing via CoreExt.pack4).
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.mul_m31` (1058); `aspis_core.field.QM31.sub` (665); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row` (17846); `aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK` (17893); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted` (17797); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector` (18148); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (17954); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0` (18191); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1` (18232); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2` (18273); `aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10` (18007).
- Pinned opaque externals: `core.array.Array.map`.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `Array.repeat`; `Array.update`; `core.array.Array.map`.
- S1 direct: verifier:18322 [i]: shift amount constant 10, value constant 1; verifier:18328 [i]: shift amount constant 20; verifier:18342 [i]: consts (VAB=63); verifier:18344 [i]: consts.

### `aspis_core.field.M31.constructor` — Funs.lean:1322
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnMutTupleU32M31.call_mut` — Funs.lean:1331
- Model: none.
- Calls: `aspis_core.field.M31.constructor` (1322).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnOnceTupleU32M31.call_once` — Funs.lean:1343
- Model: none.
- Calls: `aspis_core.field.M31.constructor` (1322).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnOnceTupleU32M31` — Funs.lean:1354
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnOnceTupleU32M31.call_once` (1343).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnMutTupleU32M31` — Funs.lean:1364
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnMutTupleU32M31.call_mut` (1331); `P.Insts.CoreOpsFunctionFnOnceTupleU32M31` (1354).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1` — Funs.lean:16812
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root` — Funs.lean:16907
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnMutTupleU32M31` (1364); `aspis_core.field.M31.constructor` (1322); `aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1` (16812).
- Pinned opaque externals: `core.array.Array.map`.
- Externals/interfaces: `Array.index_usize`; `core.array.Array.map`.
- S1 direct: none in worklist.

### `aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK` — Funs.lean:16802
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.append_level_packed_selector_tensor` — Funs.lean:16921
- Model: R0P/Digest.lean:82 (publicDigestLanes; no same-form helper).
- Calls: `aspis_core.field.M31.add` (196); `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.sub` (665); `aspis_core.field.qm31_pack_base4` (2214); `aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root` (16907); `aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31` (16727); `aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK` (16802); `aspis_statement.poseidon2.RATE` (16232).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `Array.repeat`; `Array.to_slice`.
- S1 direct: verifier:16932 [ii]: `next_pair_index >> (level as u32)` with level < 20: the only caller append_levels_packed_selector_tensor loops `while level < 20` (:977); shift amount < 64 so wrapping_shr does not mask; verifier:16943 [i]: poseidon2::RATE + k for the literals k = 1..7 and RATE = 8 (poseidon2.rs:57): all operands compile-time constants (index <= 15 < POSEIDON2_WIDTH); verifier:16950 [i]: poseidon2::RATE + k for the literals k = 1..7 and RATE = 8 (poseidon2.rs:57): all operands compile-time constants (index <= 15 < POSEIDON2_WIDTH); verifier:16957 [i]: poseidon2::RATE + k for the literals k = 1..7 and RATE = 8 (poseidon2.rs:57): all operands compile-time constants (index <= 15 < POSEIDON2_WIDTH); verifier:16964 [i]: poseidon2::RATE + k for the literals k = 1..7 and RATE = 8 (poseidon2.rs:57): all operands compile-time constants (index <= 15 < POSEIDON2_WIDTH); verifier:16971 [i]: poseidon2::RATE + k for the literals k = 1..7 and RATE = 8 (poseidon2.rs:57): all operands compile-time constants (index <= 15 < POSEIDON2_WIDTH); verifier:16978 [i]: poseidon2::RATE + k for the literals k = 1..7 and RATE = 8 (poseidon2.rs:57): all operands compile-time constants (index <= 15 < POSEIDON2_WIDTH); verifier:16985 [i]: poseidon2::RATE + k for the literals k = 1..7 and RATE = 8 (poseidon2.rs:57): all operands compile-time constants (index <= 15 < POSEIDON2_WIDTH).

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.append_levels_packed_selector_tensor_loop.body` — Funs.lean:17058
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_statement.pool_v1.pair_forest_semantic_terminal.append_level_packed_selector_tensor` (16921).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`.
- S1 direct: verifier:17073 [ii]: 34 + level with level < 20 (`while level < 20`, :977): <= 53 < 64 = selector_high.len(); verifier:17094 [ii]: level + 1 with level < 20.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.append_levels_packed_selector_tensor_loop` — Funs.lean:17103
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.append_levels_packed_selector_tensor_loop.body` (17058).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.append_levels_packed_selector_tensor` — Funs.lean:17125
- Model: R0P/Digest.lean:82 (publicDigestLanes; no same-form helper).
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_semantic_terminal.append_levels_packed_selector_tensor_loop` (17103).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.repeat`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop.body` — Funs.lean:17295
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: verifier:17306 [i]: shift amount constant 1; verifier:17307 [ii]: guard `while carry < 20` (SF:112).

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop` — Funs.lean:17316
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop.body` (17295).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry` — Funs.lean:17330
- Model: R0P/Digest.lean:20 (digestCarry).
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop` (17316).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.left_digest_packed_selector_tensor` — Funs.lean:17242
- Model: R0P/Digest.lean:77 (digestAddBinding; no same-form helper).
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.sub` (665); `aspis_core.field.qm31_pack_base4` (2214); `aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31` (16727).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `Array.to_slice`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.optional_carry_packed_selector_tensor` — Funs.lean:16737
- Model: R0P/Digest.lean:77 (digestAddBinding via digestKeys; no same-form helper).
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.sub` (665); `aspis_core.field.qm31_pack_base4` (2214); `aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31` (16727).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `Array.repeat`; `Array.to_slice`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.optional_recipient_packed_selector_tensor_loop.body` — Funs.lean:17152
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.QM31.sub` (665); `aspis_core.field.qm31_pack_base4` (2214); `aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31` (16727); `aspis_statement.poseidon2.DIGEST_ELEMS` (17145).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `Array.to_slice`; `Array.update`.
- S1 direct: verifier:17164 [ii]: group < DIGEST_ELEMS/4 = 2 (guard SF:882); verifier:17169 [ii]: lane <= 4; verifier:17171 [ii]: second use; verifier:17176 [ii]: ; verifier:17178 [ii]: ; verifier:17183 [ii]: ; verifier:17185 [ii]: ; verifier:17194 [ii]: guard SF:882.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.optional_recipient_packed_selector_tensor_loop` — Funs.lean:17203
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.optional_recipient_packed_selector_tensor_loop.body` (17152).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.optional_recipient_packed_selector_tensor` — Funs.lean:17222
- Model: R0P/Digest.lean:82 (publicDigestLanes; no same-form helper).
- Calls: `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_semantic_terminal.optional_recipient_packed_selector_tensor_loop` (17203).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.repeat`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_packed_selector_tensor` — Funs.lean:17340
- Model: R0P/Digest.lean:82 (publicDigestLanes; packing via CoreExt.pack4).
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_statement.pool_v1.pair_forest_semantic_terminal.append_levels_packed_selector_tensor` (17125); `aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry` (17330); `aspis_statement.pool_v1.pair_forest_semantic_terminal.left_digest_packed_selector_tensor` (17242); `aspis_statement.pool_v1.pair_forest_semantic_terminal.optional_carry_packed_selector_tensor` (16737); `aspis_statement.pool_v1.pair_forest_semantic_terminal.optional_recipient_packed_selector_tensor` (17222).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_mut_usize`; `Array.index_usize`; `Array.repeat`; `Array.update`; `core.cmp.OrdUsize`; `core.cmp.min`.
- S1 direct: verifier:17475 [ii]: carry_index = min(carry,19) (rs:1102): 33 + carry_index <= 52.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_packed` — Funs.lean:17544
- Model: R0P/Digest.lean:82 (publicDigestLanes; wrapper is not independent).
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_packed_selector_tensor` (17340).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.scalar_lanes` — Funs.lean:16697
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.PrivateTransfer`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.Withdrawal`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_packed` — Funs.lean:18942
- Model: R0P/LaneMap.lean:503 (semanticPackedLane).
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.sub` (665); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row` (17846); `aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK` (17893); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_occupancy_lanes` (17862); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_path_lanes` (18570); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted` (17797); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_schedule_lanes` (18920); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes` (18290); `aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31` (16727); `aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_packed` (17544); `aspis_statement.pool_v1.pair_forest_semantic_terminal.scalar_lanes` (16697).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.repeat`; `Array.update`; `core.option.Option.is_some`; `core.option.Option.unwrap_or`.
- S1 direct: verifier:18970 [i]: constants 21+1; verifier:18974 [i]: constants; verifier:18981 [i]: constants; verifier:18982 [i]: constants; verifier:18987 [i]: constants; verifier:18988 [i]: constants; verifier:18993 [i]: constants; verifier:18994 [i]: constants; verifier:19002 [i]: constants (pair_forest_semantic_terminal.rs:59); verifier:19004 [i]: constants.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition_loop.body` — Funs.lean:19066
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root` (16907).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `aspis_core.field.M31.Insts.CoreCmpPartialEqM31`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.PoolV1PairForestSemanticTerminalErrorV1.InvalidAppendTransition`; `core.array.equality.PartialEqArray.ne`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`; `core.result.Result.Err`; `core.result.Result.Ok`.
- S1 direct: verifier:19095 [ii]: shift amount level in 0..20 (for level in 0..20, rs:212) < 64; verifier:19125 [ii]: shift amount level in 0..20 (for level in 0..20, rs:212) < 64.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition_loop` — Funs.lean:19149
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition_loop.body` (19066).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH` — Funs.lean:19047
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY` — Funs.lean:19057
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH` (19047).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition` — Funs.lean:19169
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry` (17330); `aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition_loop` (19149); `aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY` (19057).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_semantic_terminal.PoolV1PairForestSemanticTerminalErrorV1.InvalidAppendTransition`; `core.array.equality.PartialEqArray.ne`; `core.cmp.PartialEq.ne.trait_default`; `core.cmp.PartialEqU64`; `core.cmp.PartialEqU8`; `core.option.Option.Insts.CoreCmpPartialEqOption`; `core.result.Result.Err`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0.body` — Funs.lean:1891
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_mut_usize`; `Array.index_usize`; `Array.update`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: verifier:1912 [iii]: one product of a prepared-left channel (< P) and a right component (< P, including a.add(b) canonical) is <= (P-1)^2 < 2^62; verifier:1915 [iii]: accumulation of at most 3 products per channel (outer loop `for index in 0..3`, field.rs:696): 3*(P-1)^2 < 2^64, as the doc comment at field.rs:688-690 states.

### `aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0` — Funs.lean:1926
- Model: none.
- Calls: `aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0.body` (1891).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products3_prepared_loop0_loop0.body` — Funs.lean:1945
- Model: none.
- Calls: `aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0` (1926).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products3_prepared_loop0_loop0` — Funs.lean:1970
- Model: none.
- Calls: `aspis_core.field.qm31_sum_products3_prepared_loop0_loop0.body` (1945).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products3_prepared_loop0.body` — Funs.lean:1988
- Model: none.
- Calls: `aspis_core.field.CM31.add` (678); `aspis_core.field.M31.add` (196); `aspis_core.field.qm31_sum_products3_prepared_loop0_loop0` (1970).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products3_prepared_loop0` — Funs.lean:2021
- Model: none.
- Calls: `aspis_core.field.qm31_sum_products3_prepared_loop0.body` (1988).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products3_prepared` — Funs.lean:2039
- Model: none.
- Calls: `aspis_core.field.qm31_from_karatsuba_channel_sums` (1656); `aspis_core.field.qm31_sum_products3_prepared_loop0` (2021).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.repeat`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:14028
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.QM31.sub` (665); `aspis_core.field.qm31_pack_base4` (2214); `aspis_core.field.qm31_sum_products3_prepared` (2039).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `aspis_core.field.QM31`; `core.array.Array.index`; `core.ops.index.IndexSlice`; `core.slice.index.SliceIndexRangeUsizeSlice`.
- S1 direct: verifier:14037 [ii]: 4 * group with group in 0..4 (from_fn over [QM31; STATE_ONLY_POSEIDON_PACKED_LANES], which is 4 by const assert state_only_poseidon.rs:39): <= 12; verifier:14038 [ii]: 4*group + 4 <= 16 = POSEIDON2_WIDTH, slice end for `succ_z[start..start+4]` and `internal[start..start+4]`; verifier:14044 [ii]: 4*group + 4 <= 16 = POSEIDON2_WIDTH, slice end for `succ_z[start..start+4]` and `internal[start..start+4]`.

### `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:14066
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (14028).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:14083
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (14066).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:14097
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (14028); `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (14083).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.poseidon2.EXTERNAL_FINAL` — Funs.lean:16016
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.poseidon2.EXTERNAL_INITIAL` — Funs.lean:16050
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.poseidon2.POSEIDON2_WIDTH` — Funs.lean:14574
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.array_from_fn_copy_loop.body` — Funs.lean:15611
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.update`.
- S1 direct: verifier:15621 [ii]: i < N (lib.rs:23).

### `aspis_statement.array_from_fn_copy_loop` — Funs.lean:15629
- Model: none.
- Calls: `aspis_statement.array_from_fn_copy_loop.body` (15611).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.array_from_fn_copy` — Funs.lean:15644
- Model: none.
- Calls: `aspis_statement.array_from_fn_copy_loop` (15629).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.repeat`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.extension_limbs` — Funs.lean:14560
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` — Funs.lean:15527
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.extension_limbs` (14560).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `core.convert.num.FromU64U32.from`.
- S1 direct: verifier:15540 [ii]: column index < 4 (4+column, 8+column, 12+column <= 15 = state.len()-1); verifier:15545 [iii]: sum of up to four widened u32 limbs < 2^34, cannot wrap; verifier:15546 [ii]: column index < 4 (4+column, 8+column, 12+column <= 15 = state.len()-1); verifier:15551 [iii]: sum of up to four widened u32 limbs < 2^34, cannot wrap; verifier:15552 [ii]: column index < 4 (4+column, 8+column, 12+column <= 15 = state.len()-1); verifier:15557 [iii]: sum of up to four widened u32 limbs < 2^34, cannot wrap.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` — Funs.lean:15565
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (15527).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` — Funs.lean:15582
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` (15565).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64` — Funs.lean:15596
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (15527); `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` (15582).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut` — Funs.lean:15659
- Model: none.
- Calls: `aspis_statement.array_from_fn_copy` (15644); `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64` (15596).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.marker.CopyU64`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644.call_once` — Funs.lean:15677
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut` (15659).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644` — Funs.lean:15693
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644.call_once` (15677).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644` — Funs.lean:15707
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut` (15659); `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644` (15693).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324.call_mut` — Funs.lean:15133
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.extension_limbs` (14560).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnOnceTupleQM31ArrayU324.call_once` — Funs.lean:15147
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.extension_limbs` (14560).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnOnceTupleQM31ArrayU324` — Funs.lean:15159
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnOnceTupleQM31ArrayU324.call_once` (15147).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324` — Funs.lean:15170
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324.call_mut` (15133); `P.Insts.CoreOpsFunctionFnOnceTupleQM31ArrayU324` (15159).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.M31.reduce_u62` — Funs.lean:1391
- Model: none.
- Calls: `aspis_core.field.reduce_u64` (247).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.extension_from_raw_limbs` — Funs.lean:14542
- Model: none.
- Calls: `aspis_core.field.CM31.new` (1431); `aspis_core.field.M31.reduce_u62` (1391).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` — Funs.lean:15723
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `core.convert.num.FromU64U32.from`.
- S1 direct: verifier:15745 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15746 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15747 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15748 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15749 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15752 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15753 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15754 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15755 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15756 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15759 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15760 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15761 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15762 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15763 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15766 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15767 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15768 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15769 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs; verifier:15770 [iii]: a,b,c,d are u32 limbs widened to u64 (state_only_poseidon.rs:145-148): every output <= 7*(2^32-1) < 2^35, no wrap for ANY u32 limbs.

### `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` — Funs.lean:15779
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (15723).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` — Funs.lean:15795
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` (15779).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64` — Funs.lean:15809
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (15723); `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` (15795).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy_row` — Funs.lean:15824
- Model: none.
- Calls: `aspis_statement.array_from_fn_copy` (15644); `aspis_statement.state_only_poseidon.extension_from_raw_limbs` (14542); `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64` (15809).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.marker.CopyU64`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy_loop0.body` — Funs.lean:15839
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324` (15170); `aspis_statement.state_only_poseidon.extension_limbs` (14560); `aspis_statement.state_only_poseidon.external_linear_lazy_row` (15824).
- Pinned opaque externals: `core.array.Array.map`.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `Array.update`; `core.array.Array.map`.
- S1 direct: verifier:15846 [ii]: group<4 so start<=12, start+3<=15<16=POSEIDON2_WIDTH; verifier:15848 [ii]: group<4 so start<=12, start+3<=15<16=POSEIDON2_WIDTH; verifier:15850 [ii]: group<4 so start<=12, start+3<=15<16=POSEIDON2_WIDTH; verifier:15852 [ii]: group<4 so start<=12, start+3<=15<16=POSEIDON2_WIDTH; verifier:15865 [ii]: group<4 so start<=12, start+3<=15<16=POSEIDON2_WIDTH; verifier:15870 [ii]: group<4 so start<=12, start+3<=15<16=POSEIDON2_WIDTH; verifier:15875 [ii]: group<4 so start<=12, start+3<=15<16=POSEIDON2_WIDTH; verifier:15877 [ii]: group<4 so start<=12, start+3<=15<16=POSEIDON2_WIDTH.

### `aspis_statement.state_only_poseidon.external_linear_lazy_loop0` — Funs.lean:15886
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy_loop0.body` (15839).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` — Funs.lean:15460
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `core.convert.num.FromU64U32.from`.
- S1 direct: verifier:15473 [iii]: u64::from(u32 limb) + sums[i&3][limb], where sums entry is a sum of four widened u32 limbs (< 2^34): result < 2^35, cannot wrap for any u32 inputs.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` — Funs.lean:15481
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (15460).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` — Funs.lean:15497
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` (15481).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64` — Funs.lean:15511
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (15460); `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` (15497).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy_loop1.body` — Funs.lean:15901
- Model: none.
- Calls: `aspis_statement.array_from_fn_copy` (15644); `aspis_statement.poseidon2.POSEIDON2_WIDTH` (14574); `aspis_statement.state_only_poseidon.extension_from_raw_limbs` (14542); `aspis_statement.state_only_poseidon.extension_limbs` (14560); `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64` (15511).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `core.marker.CopyU64`.
- S1 direct: verifier:15917 [ii]: index < POSEIDON2_WIDTH = 16 (rs:189).

### `aspis_statement.state_only_poseidon.external_linear_lazy_loop1` — Funs.lean:15926
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy_loop1.body` (15901).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy` — Funs.lean:15941
- Model: R0P/Poseidon.lean:45 (poseidonExternalLinear).
- Calls: `aspis_statement.array_from_fn_copy` (15644); `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644` (15707); `aspis_statement.state_only_poseidon.external_linear_lazy_loop0` (15886); `aspis_statement.state_only_poseidon.external_linear_lazy_loop1` (15926).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.Insts.CoreMarkerCopy`; `Array.repeat`; `core.marker.CopyU64`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.pow5` — Funs.lean:14727
- Model: R0P/Poseidon.lean:26 (poseidonPow5).
- Calls: `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.square` (504).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_loop.body` — Funs.lean:15961
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_statement.state_only_poseidon.pow5` (14727).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_loop` — Funs.lean:15984
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.full_round_loop.body` (15961).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round` — Funs.lean:16000
- Model: R0P/Poseidon.lean:65 (poseidonFullRound).
- Calls: `aspis_statement.poseidon2.POSEIDON2_WIDTH` (14574); `aspis_statement.state_only_poseidon.external_linear_lazy` (15941); `aspis_statement.state_only_poseidon.full_round_loop` (15984).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31.call_mut` — Funs.lean:14894
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnOnceTupleQM31QM31.call_once` — Funs.lean:14909
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31.call_mut` (14894).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnOnceTupleQM31QM31` — Funs.lean:14925
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnOnceTupleQM31QM31.call_once` (14909).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31` — Funs.lean:14939
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31.call_mut` (14894); `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnOnceTupleQM31QM31` (14925).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND` — Funs.lean:15123
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` — Funs.lean:14955
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `core.convert.num.FromU64U32.from`.
- S1 direct: verifier:14978 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:14979 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:14980 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:14981 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:14982 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:14985 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:14986 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:14987 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:14988 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:14989 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:14992 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:14993 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:14994 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:14995 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:14996 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:14999 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:15000 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:15001 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:15002 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants; verifier:15003 [iii]: a,b,c,d < P so every partial sum <= 7(P-1) < 2^34, no u64 wrap; scalar multipliers 2,3 are constants.

### `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` — Funs.lean:15012
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (14955).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` — Funs.lean:15029
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` (15012).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64` — Funs.lean:15043
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (14955); `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` (15029).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut` — Funs.lean:15059
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64` (15043).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.array.from_fn`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644.call_once` — Funs.lean:15077
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut` (15059).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644` — Funs.lean:15093
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644.call_once` (15077).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644` — Funs.lean:15107
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut` (15059); `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644` (15093).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0.body` — Funs.lean:15182
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND` (15123).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:15194 [ii]: guard `while limb < 4` (state_only_poseidon.rs:242).

### `aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0` — Funs.lean:15203
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0.body` (15182).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw_loop0.body` — Funs.lean:15219
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0` (15203).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: verifier:15229 [ii]: output + 1 under `while output < 4` (state_only_poseidon.rs:240).

### `aspis_statement.state_only_poseidon.external_local_packed_raw_loop0` — Funs.lean:15238
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw_loop0.body` (15219).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw` — Funs.lean:15253
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324` (15170); `aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND` (15123); `aspis_statement.state_only_poseidon.extension_limbs` (14560); `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644` (15107); `aspis_statement.state_only_poseidon.external_local_packed_raw_loop0` (15238).
- Pinned opaque externals: `core.array.Array.map`.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `core.array.Array.map`; `core.array.from_fn`.
- S1 direct: verifier:15270 [i]: constants: 5*bound, 2*bound with bound=7P; const assert 8*bound < 2^62 (:215); verifier:15271 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15274 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15277 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15278 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15280 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15283 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15285 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15286 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15289 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15291 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15293 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15294 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15296 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15297 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15298 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15300 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15302 [i]: constants: 5*bound, 2*bound with bound=7P; const assert 8*bound < 2^62 (:215); verifier:15303 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15305 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15307 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15309 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15312 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15314 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0; verifier:15316 [iii]: local[o][l] < 7P (inputs < P, row coefficient sum 7; :208-215, debug_assert :243,248); packed[0],[1] < 8*bound, [2],[3] < 4*bound < 2^62 (:261-264); offsets 5*bound/2*bound/bound dominate the subtracted terms so subtraction never goes below 0.

### `aspis_statement.state_only_poseidon.external_local_packed` — Funs.lean:15323
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.extension_from_raw_limbs` (14542); `aspis_statement.state_only_poseidon.external_local_packed_raw` (15253).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_packed_loop.body` — Funs.lean:15335
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed` (15323).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `Array.update`.
- S1 direct: verifier:15343 [ii]: group < 4 (Lean 'if group < 4'; rs:288): 4*group+3 <= 15 < state.len(); verifier:15345 [ii]: group < 4 (Lean 'if group < 4'; rs:288): 4*group+3 <= 15 < state.len(); verifier:15347 [ii]: group < 4 (Lean 'if group < 4'; rs:288): 4*group+3 <= 15 < state.len(); verifier:15349 [ii]: group < 4 (Lean 'if group < 4'; rs:288): 4*group+3 <= 15 < state.len(); verifier:15355 [ii]: group < 4 (Lean 'if group < 4'; rs:288): 4*group+3 <= 15 < state.len().

### `aspis_statement.state_only_poseidon.external_linear_packed_loop` — Funs.lean:15364
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_packed_loop.body` (15335).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_packed` — Funs.lean:15379
- Model: R0P/Poseidon.lean:45 (poseidonExternalLinear; packing via CoreExt.pack4).
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31` (14939); `aspis_statement.state_only_poseidon.external_linear_packed_loop` (15364).
- Pinned opaque externals: `core.array.Array.map`.
- Externals/interfaces: `Array.index_usize`; `Array.repeat`; `core.array.Array.map`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_packed_loop.body` — Funs.lean:15404
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_statement.state_only_poseidon.pow5` (14727).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_packed_loop` — Funs.lean:15428
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.full_round_packed_loop.body` (15404).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_packed` — Funs.lean:15444
- Model: R0P/Poseidon.lean:65 (poseidonFullRound; packing via CoreExt.pack4).
- Calls: `aspis_statement.poseidon2.POSEIDON2_WIDTH` (14574); `aspis_statement.state_only_poseidon.external_linear_packed` (15379); `aspis_statement.state_only_poseidon.full_round_packed_loop` (15428).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolate_three_constant_limb` — Funs.lean:14784
- Model: none.
- Calls: `aspis_core.field.M31.reduce_u64` (374).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: verifier:14791 [iii]: u32 * u32 widened to u64, each product <= (P-1)^2 < 2^62; verifier:14794 [iii]: u32 * u32 widened to u64, each product <= (P-1)^2 < 2^62; verifier:14795 [iii]: sum of three products <= 3*(P-1)^2 < 1.39e19 < 2^64 = 1.84e19; verifier:14798 [iii]: u32 * u32 widened to u64, each product <= (P-1)^2 < 2^62; verifier:14799 [iii]: sum of three products <= 3*(P-1)^2 < 1.39e19 < 2^64 = 1.84e19.

### `aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop.body` — Funs.lean:14807
- Model: none.
- Calls: `aspis_core.field.CM31.new` (1431); `aspis_statement.poseidon2.POSEIDON2_WIDTH` (14574); `aspis_statement.state_only_poseidon.interpolate_three_constant_limb` (14784).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `aspis_core.field.QM31`.
- S1 direct: verifier:14852 [ii]: lane < POSEIDON2_WIDTH = 16 (Lean 'if lane < POSEIDON2_WIDTH'; rs:444).

### `aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop` — Funs.lean:14861
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop.body` (14807).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolate_three_constant_columns` — Funs.lean:14879
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop` (14861).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.repeat`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_full_pair_packed` — Funs.lean:16084
- Model: R0P/Poseidon.lean:323 (poseidonInterpolatedFullPair; packing via CoreExt.pack4).
- Calls: `aspis_statement.poseidon2.EXTERNAL_FINAL` (16016); `aspis_statement.poseidon2.EXTERNAL_INITIAL` (16050); `aspis_statement.state_only_poseidon.full_round` (16000); `aspis_statement.state_only_poseidon.full_round_packed` (15444); `aspis_statement.state_only_poseidon.interpolate_three_constant_columns` (14879).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.make`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_m31_dot_loop0.body` — Funs.lean:2322
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `Slice.index_usize`; `Slice.len`; `core.convert.num.FromU64U32.from`.
- S1 direct: verifier:2336 [iii]: u64::from(u32 limb) * u64::from(u32 value) with both < P: product < 2^62 (in fact fits u64 for any u32 pair); verifier:2338 [iii]: raw[j] accumulates at most 4 products each < (P-1)^2: 4*(P-1)^2 < 2^64; needs <=4 iterations; verifier:2342 [iii]: u64::from(u32 limb) * u64::from(u32 value) with both < P: product < 2^62 (in fact fits u64 for any u32 pair); verifier:2344 [iii]: raw[j] accumulates at most 4 products each < (P-1)^2: 4*(P-1)^2 < 2^64; needs <=4 iterations; verifier:2348 [iii]: u64::from(u32 limb) * u64::from(u32 value) with both < P: product < 2^62 (in fact fits u64 for any u32 pair); verifier:2350 [iii]: raw[j] accumulates at most 4 products each < (P-1)^2: 4*(P-1)^2 < 2^64; needs <=4 iterations; verifier:2354 [iii]: u64::from(u32 limb) * u64::from(u32 value) with both < P: product < 2^62 (in fact fits u64 for any u32 pair); verifier:2356 [iii]: raw[j] accumulates at most 4 products each < (P-1)^2: 4*(P-1)^2 < 2^64; needs <=4 iterations; verifier:2358 [ii]: index < weights.len() (Lean line 2343; field.rs:1559).

### `aspis_core.field.qm31_m31_dot_loop0` — Funs.lean:2367
- Model: none.
- Calls: `aspis_core.field.qm31_m31_dot_loop0.body` (2322).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_m31_dot_loop1_loop0.body` — Funs.lean:2382
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `Slice.index_usize`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: verifier:2398 [iii]: weight limb * value, both < P: <= (P-1)^2 < 2^62; verifier:2400 [iii]: raw[k] accumulates at most four products (block size bound field.rs:1575 `end = min(start+4,len)`): 4(P-1)^2 < 2^64, as the Rust comment field.rs:1548-1550 states; verifier:2404 [iii]: weight limb * value, both < P: <= (P-1)^2 < 2^62; verifier:2406 [iii]: raw[k] accumulates at most four products (block size bound field.rs:1575 `end = min(start+4,len)`): 4(P-1)^2 < 2^64, as the Rust comment field.rs:1548-1550 states; verifier:2410 [iii]: weight limb * value, both < P: <= (P-1)^2 < 2^62; verifier:2412 [iii]: raw[k] accumulates at most four products (block size bound field.rs:1575 `end = min(start+4,len)`): 4(P-1)^2 < 2^64, as the Rust comment field.rs:1548-1550 states; verifier:2416 [iii]: weight limb * value, both < P: <= (P-1)^2 < 2^62; verifier:2418 [iii]: raw[k] accumulates at most four products (block size bound field.rs:1575 `end = min(start+4,len)`): 4(P-1)^2 < 2^64, as the Rust comment field.rs:1548-1550 states.

### `aspis_core.field.qm31_m31_dot_loop1_loop0` — Funs.lean:2427
- Model: none.
- Calls: `aspis_core.field.qm31_m31_dot_loop1_loop0.body` (2382).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_m31_dot_loop1_loop1.body` — Funs.lean:2443
- Model: none.
- Calls: `aspis_core.field.M31.reduce_u64` (374).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: verifier:2458 [iii]: each term < P (reduce_u64 result canonical, field.rs:34-44) and there are ceil(len/4) terms: no wrap while len < 2^35 (any in-memory slice).

### `aspis_core.field.qm31_m31_dot_loop1_loop1` — Funs.lean:2467
- Model: none.
- Calls: `aspis_core.field.qm31_m31_dot_loop1_loop1.body` (2443).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_m31_dot_loop1.body` — Funs.lean:2482
- Model: none.
- Calls: `aspis_core.field.qm31_m31_dot_loop1_loop0` (2427); `aspis_core.field.qm31_m31_dot_loop1_loop1` (2467).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.repeat`; `Slice.len`; `core.cmp.OrdUsize`; `core.cmp.min`; `core.iter.adapters.step_by.IteratorStepBy.next`; `core.iter.range.StepUsize`; `core.iter.traits.iterator.IteratorRange`.
- S1 direct: verifier:2495 [ii]: start ranges over (0..weights.len()).step_by(4) (field.rs:1574) so start < weights.len().

### `aspis_core.field.qm31_m31_dot_loop1` — Funs.lean:2512
- Model: none.
- Calls: `aspis_core.field.qm31_m31_dot_loop1.body` (2482).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_m31_dot` — Funs.lean:2528
- Model: none.
- Calls: `aspis_core.field.CM31.new` (1431); `aspis_core.field.M31.reduce_u64` (374); `aspis_core.field.qm31_m31_dot_loop0` (2367); `aspis_core.field.qm31_m31_dot_loop1` (2512).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.repeat`; `Slice.len`; `core.iter.range.StepUsize`; `core.iter.traits.iterator.Iterator.step_by.trait_default`; `core.iter.traits.iterator.IteratorRange`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` — Funs.lean:14478
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `core.convert.num.FromU64U32.from`.
- S1 direct: verifier:14489 [iii]: part_sum + old_zero <= 16(P-1) < 2^35.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` — Funs.lean:14497
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (14478).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` — Funs.lean:14513
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` (14497).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64` — Funs.lean:14527
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (14478); `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` (14513).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` — Funs.lean:14411
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `core.convert.num.FromU64U32.from`.
- S1 direct: verifier:14421 [iii]: part_sum <= 15(P-1) < 2^35; verifier:14424 [iii]: part_sum+P >= P > old_zero (old_zero < P).

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` — Funs.lean:14432
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (14411).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` — Funs.lean:14448
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` (14432).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64` — Funs.lean:14462
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (14411); `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` (14448).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy_loop0_loop0.body` — Funs.lean:14581
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `core.convert.num.FromU64U32.from`.
- S1 direct: verifier:14592 [iii]: at most 15 canonical limbs summed: < 15*2^31 < 2^35; verifier:14594 [ii]: limb<4.

### `aspis_statement.state_only_poseidon.internal_linear_lazy_loop0_loop0` — Funs.lean:14603
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy_loop0_loop0.body` (14581).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy_loop0.body` — Funs.lean:14619
- Model: none.
- Calls: `aspis_statement.poseidon2.POSEIDON2_WIDTH` (14574); `aspis_statement.state_only_poseidon.extension_limbs` (14560); `aspis_statement.state_only_poseidon.internal_linear_lazy_loop0_loop0` (14603).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:14632 [ii]: lane<16.

### `aspis_statement.state_only_poseidon.internal_linear_lazy_loop0` — Funs.lean:14641
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy_loop0.body` (14619).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS` — Funs.lean:14328
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` — Funs.lean:14340
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS` (14328).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `core.convert.num.FromU32U8.from`; `core.convert.num.FromU64U32.from`.
- S1 direct: verifier:14351 [ii]: lane>=1; verifier:14356 [iii]: limb < 2^31 and shift <= 16 (const table :309) so < 2^47; shift amount < 64; verifier:14357 [iii]: full_sum < 16P < 2^35, shifted limb < 2^47.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` — Funs.lean:14365
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (14340).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` — Funs.lean:14381
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` (14365).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64` — Funs.lean:14395
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (14340); `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` (14381).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy_loop1.body` — Funs.lean:14657
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.extension_from_raw_limbs` (14542); `aspis_statement.state_only_poseidon.extension_limbs` (14560); `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64` (14395).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `core.array.from_fn`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy_loop1` — Funs.lean:14683
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy_loop1.body` (14657).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy` — Funs.lean:14699
- Model: R0P/Poseidon.lean:57 (poseidonInternalLinear).
- Calls: `aspis_statement.poseidon2.POSEIDON2_WIDTH` (14574); `aspis_statement.state_only_poseidon.extension_from_raw_limbs` (14542); `aspis_statement.state_only_poseidon.extension_limbs` (14560); `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64` (14527); `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64` (14462); `aspis_statement.state_only_poseidon.internal_linear_lazy_loop0` (14641); `aspis_statement.state_only_poseidon.internal_linear_lazy_loop1` (14683).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.repeat`; `Array.update`; `core.array.from_fn`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_round` — Funs.lean:14737
- Model: R0P/Poseidon.lean:69 (poseidonInternalRound).
- Calls: `aspis_core.field.QM31.add` (691); `aspis_statement.state_only_poseidon.internal_linear_lazy` (14699); `aspis_statement.state_only_poseidon.pow5` (14727).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS` — Funs.lean:14317
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:14256
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:14271
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (14256).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:14287
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (14271).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:14301
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (14256); `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (14287).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.poseidon2.INTERNAL` — Funs.lean:14112
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut` — Funs.lean:14191
- Model: none.
- Calls: `aspis_statement.poseidon2.INTERNAL` (14112).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:14199 [i]: row ranges over the const array ROWS=[2..8] (:532); verifier:14200 [i]: <=12.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31.call_once` — Funs.lean:14209
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut` (14191).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31` — Funs.lean:14226
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31.call_once` (14209).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31` — Funs.lean:14240
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut` (14191); `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31` (14226).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut` — Funs.lean:14125
- Model: none.
- Calls: `aspis_statement.poseidon2.INTERNAL` (14112).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: verifier:14133 [i]: row ranges over the const array ROWS=[2..8] (:532); verifier:14134 [i]: <=12; verifier:14135 [i]: <=13 < INTERNAL.len().

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31.call_once` — Funs.lean:14144
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut` (14125).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31` — Funs.lean:14161
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31.call_once` (14144).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31` — Funs.lean:14175
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut` (14125); `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31` (14161).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair` — Funs.lean:14752
- Model: R0P/Poseidon.lean:334 (poseidonInterpolatedInternalPair).
- Calls: `aspis_core.field.qm31_m31_dot` (2528); `aspis_statement.state_only_poseidon.internal_round` (14737); `aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS` (14317); `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (14301); `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31` (14240); `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31` (14175).
- Pinned opaque externals: `core.array.Array.map`.
- Externals/interfaces: `Array.to_slice`; `core.array.Array.map`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_m31_constants_loop.body` — Funs.lean:16174
- Model: none.
- Calls: `aspis_core.field.M31.add` (196); `aspis_statement.state_only_poseidon.pow5` (14727).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_mut_usize`; `Array.index_usize`; `Array.update`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_m31_constants_loop` — Funs.lean:16200
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.full_round_m31_constants_loop.body` (16174).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_m31_constants` — Funs.lean:16216
- Model: none.
- Calls: `aspis_statement.poseidon2.POSEIDON2_WIDTH` (14574); `aspis_statement.state_only_poseidon.external_linear_lazy` (15941); `aspis_statement.state_only_poseidon.full_round_m31_constants_loop` (16200).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop.body` — Funs.lean:16114
- Model: none.
- Calls: `aspis_core.field.M31.add` (196); `aspis_statement.state_only_poseidon.pow5` (14727).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_mut_usize`; `Array.index_usize`; `Array.update`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop` — Funs.lean:16141
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop.body` (16114).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_m31_constants_packed` — Funs.lean:16158
- Model: none.
- Calls: `aspis_statement.poseidon2.POSEIDON2_WIDTH` (14574); `aspis_statement.state_only_poseidon.external_linear_packed` (15379); `aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop` (16141).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.leading_pair_packed_loop.body` — Funs.lean:16239
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.update`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.leading_pair_packed_loop` — Funs.lean:16262
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.leading_pair_packed_loop.body` (16239).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.leading_pair_packed` — Funs.lean:16278
- Model: R0P/Poseidon.lean:202 (poseidonLeadingPair; packing via CoreExt.pack4).
- Calls: `aspis_statement.poseidon2.EXTERNAL_INITIAL` (16050); `aspis_statement.poseidon2.RATE` (16232); `aspis_statement.state_only_poseidon.external_linear_lazy` (15941); `aspis_statement.state_only_poseidon.full_round_m31_constants` (16216); `aspis_statement.state_only_poseidon.full_round_m31_constants_packed` (16158); `aspis_statement.state_only_poseidon.leading_pair_packed_loop` (16262).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected` — Funs.lean:16301
- Model: R0P/Poseidon.lean:778 (poseidonPackedFamily).
- Calls: `P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier` (1601); `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (14097); `aspis_statement.state_only_poseidon.interpolated_full_pair_packed` (16084); `aspis_statement.state_only_poseidon.interpolated_internal_pair` (14752); `aspis_statement.state_only_poseidon.leading_pair_packed` (16278).
- Pinned opaque externals: `core.array.Array.map`.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `core.array.Array.map`; `core.array.from_fn`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts` — Funs.lean:22481
- Model: R0P/SemDecision.lean:45 (laneAt; composition fold at terminalValue).
- Calls: `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point` (22388); `aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors` (22211); `aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_G_COLUMN` (19242); `aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_H1_COLUMN` (19232); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (16642); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (16577); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (16512); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (16447); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0` (22422); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1` (22463); `aspis_statement.pool_v1.pair_forest_semantic_terminal.copy_variant` (16674); `aspis_statement.pool_v1.pair_forest_semantic_terminal.invalid_withdrawal_amount` (16658); `aspis_statement.pool_v1.pair_forest_semantic_terminal.poseidon_selectors` (19027); `aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim` (16378); `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_packed` (18942); `aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition` (19169); `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected` (16301).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.to_slice`; `Slice.len`; `aspis_core.field.QM31`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.PoolV1PairForestSemanticTerminalErrorV1`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.PoolV1PairForestSemanticTerminalErrorV1.InvalidPublicAmount`; `core.array.from_fn`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call` — Funs.lean:22578
- Model: none.
- Calls: `aspis_core.field.QM31.ONE` (705); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.sub` (665).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop.body` — Funs.lean:22597
- Model: none.
- Calls: `aspis_core.field.QM31.mul` (588); `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call` (22578).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.to_slice`; `Slice.len`.
- S1 direct: verifier:22615 [ii]: index + 1 under `while index < left.len()` (10, left: &[QM31;10]) in equality_value.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop` — Funs.lean:22624
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop.body` (22597).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value` — Funs.lean:22641
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call` (22578); `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop` (22624).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts` — Funs.lean:22659
- Model: R0P/SemDecision.lean:74 (terminalValue).
- Calls: `aspis_core.field.QM31.ONE` (705); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.sub` (665); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts` (22481); `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value` (22641).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_core.field.QM31`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.PoolV1PairForestSemanticTerminalErrorV1`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31` — Funs.lean:22706
- Model: R0P/SemDecision.lean:74 (terminalValue).
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic` (14009); `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (13937); `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31` (13871); `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error` (13839); `aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts` (22659).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.array.from_fn`; `core.result.Result.map`; `core.result.Result.map_err`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved` — Funs.lean:23681
- Model: R3SemanticRemainingJoins.lean:34 (EquationEndpoint; target).
- Calls: `aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq` (140); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.state_only_hiding.state_only_selected_mask_value` (3373); `aspis_r1_cost_probe.r1_semantic.claims` (23595); `aspis_r1_cost_probe.r1_semantic.semantic_rounds` (23361); `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError` (23145); `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (23112); `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (23043); `aspis_r1_cost_probe.r1_wire.Prefix.payload` (22739); `aspis_r1_cost_probe.r1_wire.Prefix.validated_record` (12516); `aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated` (22807); `aspis_r1_cost_probe.r1_wire.SemanticTranscript.impl.state` (12360); `aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k` (22948); `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31` (22706).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`; `Array.make`; `aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31`; `aspis_r1_cost_probe.r1_semantic.Verified`; `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.Error.EqualCirclePoints`; `aspis_r1_cost_probe.r1_wire.Error.Terminal`; `core.array.TryFromArrayCopySlice.try_from`; `core.array.from_fn`; `core.cmp.PartialEq.ne.trait_default`; `core.convert.FromSame`; `core.fmt.DebugTryFromSliceError`; `core.marker.CopyU8`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`; `core.result.Result.map_err`; `core.result.Result.unwrap`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.LANES` — Funs.lean:4448
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.POINTS` — Funs.lean:4441
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.CLAIMS` — Funs.lean:4455
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.LANES` (4448); `aspis_r1_cost_probe.r1_wire.POINTS` (4441).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.row_shape` — Funs.lean:4463
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.CLAIMS` (4455); `aspis_r1_cost_probe.r1_wire.LANES` (4448).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: verifier:4473 [i]: CLAIMS = POINTS*LANES, LANES = 29 (r1_wire.rs:13-15); (CLAIMS+LANES)*32, LANES*32, 28*32 are all small literals; verifier:4474 [i]: CLAIMS = POINTS*LANES, LANES = 29 (r1_wire.rs:13-15); (CLAIMS+LANES)*32, LANES*32, 28*32 are all small literals; verifier:4478 [i]: CLAIMS = POINTS*LANES, LANES = 29 (r1_wire.rs:13-15); (CLAIMS+LANES)*32, LANES*32, 28*32 are all small literals; verifier:4490 [i]: CLAIMS = POINTS*LANES, LANES = 29 (r1_wire.rs:13-15); (CLAIMS+LANES)*32, LANES*32, 28*32 are all small literals; verifier:4499 [i]: CLAIMS = POINTS*LANES, LANES = 29 (r1_wire.rs:13-15); (CLAIMS+LANES)*32, LANES*32, 28*32 are all small literals.

### `aspis_core.field.wide_exact.WideExact.BYTE_LEN` — Funs.lean:847
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.wide_exact.WideExact.from_limbs` — Funs.lean:1087
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_usize`.
- S1 direct: none in worklist.

### `aspis_core.field.wide_exact.WideExact.from_le_bytes` — Funs.lean:1161
- Model: none.
- Calls: `aspis_core.field.wide_exact.WideExact.BYTE_LEN` (847); `aspis_core.field.wide_exact.WideExact.from_limbs` (1087).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`; `Slice.index_usize`; `Slice.len`; `core.num.U32.from_le_bytes`.
- S1 direct: none in worklist.

### `aspis_core.field.wide_exact.WideExact.impl.c1` — Funs.lean:944
- Model: none.
- Calls: none.
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.validate_record_fields_loop.body` — Funs.lean:13192
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.wide_exact.WideExact.from_le_bytes` (1161); `aspis_core.field.wide_exact.WideExact.impl.c1` (944).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31`; `aspis_r1_cost_probe.r1_wire.Error.NonCanonical`; `core.cmp.PartialEq.ne.trait_default`; `core.iter.adapters.enumerate.IteratorEnumerate.next`; `core.iter.traits.iterator.IteratorChunksExact`; `core.result.Result.Err`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.validate_record_fields_loop` — Funs.lean:13228
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.validate_record_fields_loop.body` (13192).
- Pinned opaque externals: none directly.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.validate_record_fields` — Funs.lean:13242
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.validate_record_fields_loop` (13228).
- Pinned opaque externals: none directly.
- Externals/interfaces: `core.iter.traits.iterator.Iterator.enumerate.trait_default`; `core.iter.traits.iterator.IteratorChunksExact`; `core.slice.Slice.chunks_exact`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.parse_record` — Funs.lean:13257
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.row_shape` (4463); `aspis_r1_cost_probe.r1_wire.validate_record_fields` (13242).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`; `Slice.index_usize`; `Slice.len`; `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.Error.InvalidRow`; `aspis_r1_cost_probe.r1_wire.Error.Length`; `aspis_r1_cost_probe.r1_wire.Error.Tag`; `core.convert.FromSame`; `core.num.U32.from_le_bytes`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`; `core.slice.index.Slice.index`; `core.slice.index.SliceIndexRangeFromUsizeSlice`.
- S1 direct: verifier:13268 [ii]: 5 + size where size is the second component of row_shape(row) (r1_wire.rs:39-49): constants 0, 32, 896, (CLAIMS+LANES)*32, LANES*32; the `_ => None` arm returns before the addition.

### `aspis_r1_cost_probe.r1_wire.parse_record_at` — Funs.lean:13314
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.parse_record` (13257); `aspis_r1_cost_probe.r1_wire.row_shape` (4463).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.Error.Length`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.option.Option.unwrap`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`; `core.slice.Slice.get`; `core.slice.index.SliceIndexRangeUsizeSlice`.
- S1 direct: verifier:13321 [ii]: 5 + row_shape(row).unwrap().1: row is a literal 0..26 at every call in Prefix::parse (r1_wire.rs:430-460), size a table constant (r1_wire.rs:39-49); verifier:13322 [ii]: offset + length: offset starts at 32 and is the running sum of constant record lengths of previously accepted records (each `bytes.get(offset..offset+length)` succeeded), so offset <= bytes.len() and offset <= 32 + the constant total of the 27 rows; length <= 5 + 896; verifier:13334 [ii]: offset + length: offset starts at 32 and is the running sum of constant record lengths of previously accepted records (each `bytes.get(offset..offset+length)` succeeded), so offset <= bytes.len() and offset <= 32 + the constant total of the 27 rows; length <= 5 + 896.

### `aspis_r1_cost_probe.r1_wire.Prefix.parse` — Funs.lean:13347
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.parse_record_at` (13314).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.make`; `Slice.len`; `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.Error.Length`; `aspis_r1_cost_probe.r1_wire.Error.TrailingBytes`; `aspis_r1_cost_probe.r1_wire.Prefix`; `core.array.TryFromSharedArraySlice.try_from`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`; `core.slice.index.Slice.index`; `core.slice.index.SliceIndexRangeToUsizeSlice`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.begin` — Funs.lean:12625
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_r1_cost_probe.r1_wire.Prefix.validated_record` (12516); `aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated` (12590).
- Pinned opaque externals: none directly.
- Externals/interfaces: `Array.index_mut_usize`; `Array.repeat`; `aspis_core.state_only_prefix.r0.Challenges`; `aspis_r1_cost_probe.r1_wire.Error`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_unobserved` — Funs.lean:25131
- Model: R3SemanticRemainingJoins.lean:34 (EquationEndpoint; target, not implementation).
- Calls: `aspis_r1_cost_probe.r1_semantic.public_transcript` (25100); `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved` (23681); `aspis_r1_cost_probe.r1_wire.Prefix.parse` (13347); `aspis_r1_cost_probe.r1_wire.begin` (12625).
- Pinned opaque externals: none directly.
- Externals/interfaces: `aspis_r1_cost_probe.r1_semantic.Verified`; `aspis_r1_cost_probe.r1_wire.Error`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`.
- S1 direct: none in worklist.

## Next deliverables and limits

Named other-lane facts, if needed in future compositions, must use P0ABSFact_*, P0DIGFact_*, P1ACCFact_*, P1PARSEFact_*, P1GEOMFact_* or P1MERKLEFact_* and state the exact pointwise value equality for every H. None is introduced as an axiom or bundled closure premise here. No proof, compile or full replay is claimed by this inventory.

Status: target not yet established.

## Independent optimisation baselines (item 7 remains open)

| Emitted optimised node | Independent emitted baseline | Existing model definition |
|---|---|---|
| evaluate_state_only_poseidon_oracle_projected | none (no unprojected oracle in this emission) | Poseidon.lean:778 poseidonPackedFamily |
| leading_pair_packed | none | Poseidon.lean:202 poseidonLeadingPair |
| interpolated_full_pair_packed | none at pair level | Poseidon.lean:323 poseidonInterpolatedFullPair |
| full_round_packed / full_round_m31_constants_packed | full_round / full_round_m31_constants (these still use lazy field kernels) | Poseidon.lean:65 poseidonFullRound |
| external_linear_packed | external_linear_lazy (still optimised, not a scalar specification) | Poseidon.lean:45 poseidonExternalLinear |
| semantic_packed | none | LaneMap.lean:503 semanticPackedLane, SemDecision.lean:29 scalarLaneAt |
| public_digest_packed_selector_tensor | none; public_digest_packed is its wrapper | Digest.lean:82 publicDigestLanes, packed with CoreExt.lean:38 pack4 |
| optional_carry / append_level(s) / optional_recipient / left_digest packed_selector_tensor | none at helper level | Digest.lean:43–87 existing key/binding/lane definitions, no same-form tensor helper |
| absorption_lanes_factored | none | Schedule.lean:50 scheduleAbsorptionLiteral |
| finish_selector_tensor_basis / accumulate_endpoint_selector_tensor_basis | none | Copy.lean:100 copyAccumulateEndpoint, :126 copyEvaluateWithSelectors |
| pattern_values_windowed | none; pattern_values is its wrapper | Copy.lean:57 copyPatternValuesLiteral |
| path_lanes_factored / occupancy_lanes_factored | not reached from this root | Path.lean:118 pathLanes / Occupancy.lean:17 occupancyLanesLiteral |

Model paths in this table are relative to R0P/. Baseline existence is not an
equivalence proof. The compiled row-selector helper closes only Selectors.row,
not any whole tensor-basis or statement kernel in this table. The symbolic
Poseidon projection theorem closes algebra only, not the emitted oracle.
See P2-SEM-ROUND1.md for exact proved scopes, compile evidence and the public
binding suffix finding. In particular Public.public_bytes and the model's
strict encode/parsePublic are not currently interchangeable.
