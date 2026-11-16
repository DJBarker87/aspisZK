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
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error.Public`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError` — Funs.lean:25084
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once` (25070).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.DOMAIN` — Funs.lean:25019
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once` — Funs.lean:24989
- Model: none.
- Calls: none.
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error.Public`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError` — Funs.lean:25003
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once` (24989).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.SemanticTranscript.new` — Funs.lean:25034
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.DOMAIN` (25019); `aspis_r1_cost_probe.r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError` (25003).
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.SemanticTranscript`; `core.convert.FromSame`; `core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from`; `core.num.U32.to_le_bytes`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`; `core.result.Result.map_err`.
- S1 direct: none in worklist.

### `aspis_core.field.P` — Funs.lean:189
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop.body` — Funs.lean:23883
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Externals/interfaces: `alloc.vec.Vec.extend_from_slice`; `aspis_core.state_only_prefix.r0.Error.Public`; `core.clone.CloneU8`; `core.num.U32.to_le_bytes`; `core.result.Result.Err`; `core.result.Result.Ok`; `core.slice.iter.IteratorSliceIter.next`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop` — Funs.lean:23910
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop.body` (23883).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields` — Funs.lean:23928
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop` (23910).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier` — Funs.lean:23945
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields` (23928).
- Externals/interfaces: `aspis_core.state_only_prefix.r0.Error`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public` — Funs.lean:13981
- Model: none.
- Calls: none.
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.PrivateTransfer`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public` — Funs.lean:13953
- Model: none.
- Calls: none.
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.Withdrawal`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic` — Funs.lean:14009
- Model: R1SemanticPublicWire.lean:32 (toPublic).
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public` (13981); `aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public` (13953).
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.Transfer`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.Withdrawal`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes` — Funs.lean:24281
- Model: R1SemanticPublicWire.lean:50 (encode).
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields` (23928); `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier` (23945); `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic` (14009).
- Externals/interfaces: `alloc.vec.Vec`; `alloc.vec.Vec.extend_from_slice`; `alloc.vec.Vec.new`; `alloc.vec.Vec.push`; `aspis_core.state_only_prefix.r0.Error`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.PrivateTransfer`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.Withdrawal`; `core.clone.CloneU8`; `core.convert.FromSame`; `core.convert.num.FromU8Bool.from`; `core.num.U64.to_le_bytes`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.option.Option.is_some`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.public_transcript` — Funs.lean:25100
- Model: R1UnifiedSampler.lean:49 (samp row zero).
- Calls: `aspis_r1_cost_probe.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError` (25084); `aspis_r1_cost_probe.r1_wire.SemanticTranscript.new` (25034); `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes` (24281).
- Externals/interfaces: `alloc.vec.Vec.deref`; `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.SemanticTranscript`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.map_err`.
- S1 direct: none in worklist.

### `aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq` — Funs.lean:97
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq` — Funs.lean:109
- Model: none.
- Calls: `aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq` (97).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq` — Funs.lean:124
- Model: none.
- Calls: `aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq` (109).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq` — Funs.lean:140
- Model: none.
- Calls: `aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq` (124).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.M31.add` — Funs.lean:196
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.add` — Funs.lean:678
- Model: none.
- Calls: `aspis_core.field.M31.add` (196).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.add` — Funs.lean:691
- Model: none.
- Calls: `aspis_core.field.CM31.add` (678).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.mul.PP` — Funs.lean:578
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.mul.closure.Insts.CoreOpsFunctionFnTupleU64U64.call` — Funs.lean:565
- Model: none.
- Calls: none.
- Externals/interfaces: `core.num.U64.wrapping_add`.
- S1 direct: none in worklist.

### `aspis_core.field.reduce_u64` — Funs.lean:247
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.mul` — Funs.lean:588
- Model: none.
- Calls: `aspis_core.field.P` (189); `aspis_core.field.QM31.mul.PP` (578); `aspis_core.field.QM31.mul.closure.Insts.CoreOpsFunctionFnTupleU64U64.call` (565); `aspis_core.field.reduce_u64` (247).
- Externals/interfaces: `core.num.U64.wrapping_add`; `core.num.U64.wrapping_sub`.
- S1 direct: none in worklist.

### `aspis_core.field.PreparedQm31Multiplier.new.closure.Insts.CoreOpsFunctionFnTupleCM31ArrayM313.call` — Funs.lean:1524
- Model: none.
- Calls: `aspis_core.field.M31.add` (196).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.PreparedQm31Multiplier.new` — Funs.lean:1539
- Model: none.
- Calls: `aspis_core.field.CM31.add` (678); `aspis_core.field.PreparedQm31Multiplier.new.closure.Insts.CoreOpsFunctionFnTupleCM31ArrayM313.call` (1524).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.ONE` — Funs.lean:705
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.ZERO` — Funs.lean:855
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS` — Funs.lean:3064
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE` — Funs.lean:3093
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS` — Funs.lean:3073
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.square.PP` — Funs.lean:494
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.square.closure.Insts.CoreOpsFunctionFnTupleU64U64.call` — Funs.lean:480
- Model: none.
- Calls: none.
- Externals/interfaces: `core.num.U64.wrapping_add`.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.square` — Funs.lean:504
- Model: none.
- Calls: `aspis_core.field.P` (189); `aspis_core.field.QM31.square.PP` (494); `aspis_core.field.QM31.square.closure.Insts.CoreOpsFunctionFnTupleU64U64.call` (480); `aspis_core.field.reduce_u64` (247).
- Externals/interfaces: `core.num.U64.wrapping_add`; `core.num.U64.wrapping_sub`.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.mask_power_26` — Funs.lean:3227
- Model: none.
- Calls: `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.square` (504).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.M31.mul` — Funs.lean:266
- Model: none.
- Calls: `aspis_core.field.reduce_u64` (247).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.mul_m31` — Funs.lean:1045
- Model: none.
- Calls: `aspis_core.field.M31.mul` (266).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.mul_m31` — Funs.lean:1058
- Model: none.
- Calls: `aspis_core.field.CM31.mul_m31` (1045).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS` — Funs.lean:3083
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.selected_mask_linears_loop.body` — Funs.lean:3168
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.selected_mask_linears_loop` — Funs.lean:3191
- Model: none.
- Calls: `aspis_core.state_only_hiding.selected_mask_linears_loop.body` (3168).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.selected_mask_linears` — Funs.lean:3207
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul_m31` (1058); `aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS` (3083); `aspis_core.state_only_hiding.selected_mask_linears_loop` (3191).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.FACTOR_EXPONENTS` — Funs.lean:3101
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.new` — Funs.lean:1431
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.M31.neg` — Funs.lean:346
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.cm31_mul_i` — Funs.lean:3122
- Model: none.
- Calls: `aspis_core.field.CM31.new` (1431); `aspis_core.field.M31.neg` (346).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.M31.double` — Funs.lean:211
- Model: none.
- Calls: `aspis_core.field.M31.add` (196).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.M31.sub` — Funs.lean:220
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.cm31_mul_r` — Funs.lean:3131
- Model: none.
- Calls: `aspis_core.field.CM31.new` (1431); `aspis_core.field.M31.add` (196); `aspis_core.field.M31.double` (211); `aspis_core.field.M31.sub` (220).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.mul_tower_basis` — Funs.lean:3143
- Model: none.
- Calls: `aspis_core.state_only_hiding.cm31_mul_i` (3122); `aspis_core.state_only_hiding.cm31_mul_r` (3131).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.state_only_selected_mask_value_loop0.body` — Funs.lean:3242
- Model: none.
- Calls: `aspis_core.state_only_hiding.FACTOR_EXPONENTS` (3101); `aspis_core.state_only_hiding.mul_tower_basis` (3143).
- Externals/interfaces: `core.convert.num.FromUsizeU8.from`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.state_only_selected_mask_value_loop0` — Funs.lean:3269
- Model: none.
- Calls: `aspis_core.state_only_hiding.state_only_selected_mask_value_loop0.body` (3242).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS` — Funs.lean:3112
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.state_only_selected_mask_value_loop1.body` — Funs.lean:3287
- Model: none.
- Calls: `aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS` (3112); `aspis_core.state_only_hiding.mul_tower_basis` (3143).
- Externals/interfaces: `core.convert.num.FromUsizeU8.from`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.state_only_selected_mask_value_loop1` — Funs.lean:3315
- Model: none.
- Calls: `aspis_core.state_only_hiding.state_only_selected_mask_value_loop1.body` (3287).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.PreparedQm31Multiplier.mul` — Funs.lean:1616
- Model: none.
- Calls: `aspis_core.field.QM31.mul` (588).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.state_only_selected_mask_value_loop2.body` — Funs.lean:3333
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.QM31.add` (691).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.state_only_selected_mask_value_loop2` — Funs.lean:3356
- Model: none.
- Calls: `aspis_core.state_only_hiding.state_only_selected_mask_value_loop2.body` (3333).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.state_only_hiding.state_only_selected_mask_value` — Funs.lean:3373
- Model: R0P/MaskProtocol.lean:56 (terminalZ, via maskClaimsR0).
- Calls: `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ONE` (705); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS` (3064); `aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE` (3093); `aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS` (3073); `aspis_core.state_only_hiding.mask_power_26` (3227); `aspis_core.state_only_hiding.selected_mask_linears` (3207); `aspis_core.state_only_hiding.state_only_selected_mask_value_loop0` (3269); `aspis_core.state_only_hiding.state_only_selected_mask_value_loop1` (3315); `aspis_core.state_only_hiding.state_only_selected_mask_value_loop2` (3356).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.Insts.CoreCloneClone.clone` — Funs.lean:1485
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.Insts.CoreCloneClone` — Funs.lean:1493
- Model: none.
- Calls: `aspis_core.field.QM31.Insts.CoreCloneClone.clone` (1485).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.Insts.CoreMarkerCopy` — Funs.lean:1502
- Model: none.
- Calls: `aspis_core.field.QM31.Insts.CoreCloneClone` (1493); `aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq` (124).
- Externals/interfaces: `aspis_core.field.QM31`; `aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31`; `core.cmp.PartialEq`; `core.cmp.PartialEq.ne.trait_default`.
- S1 direct: none in worklist.

### `aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once` — Funs.lean:2608
- Model: none.
- Calls: none.
- Externals/interfaces: `aspis_core.r0.Error.Allocation`.
- S1 direct: none in worklist.

### `aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError` — Funs.lean:2622
- Model: none.
- Calls: `aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once` (2608).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.r0.heap.filled` — Funs.lean:2637
- Model: none.
- Calls: `aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError` (2622).
- Externals/interfaces: `alloc.alloc.Global`; `alloc.vec.Vec`; `alloc.vec.Vec.new`; `alloc.vec.Vec.resize`; `alloc.vec.Vec.try_reserve_exact`; `aspis_core.r0.Error`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`; `core.result.Result.map_err`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.claims.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once` — Funs.lean:23570
- Model: none.
- Calls: none.
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error.Allocation`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.claims.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError` — Funs.lean:23583
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.claims.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once` (23570).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.claims.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxSliceArrayQM3129Error.call_once` — Funs.lean:23543
- Model: none.
- Calls: none.
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error.Allocation`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.claims.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxSliceArrayQM3129Error` — Funs.lean:23556
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.claims.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxSliceArrayQM3129Error.call_once` (23543).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.Prefix.record` — Funs.lean:12500
- Model: none.
- Calls: none.
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error.InvalidRow`; `core.result.Result.Err`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.Prefix.validated_record` — Funs.lean:12516
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.Prefix.record` (12500).
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.ValidatedRecord`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.ValidatedRecord.payload` — Funs.lean:22862
- Model: none.
- Calls: none.
- Externals/interfaces: `core.slice.index.Slice.index`; `core.slice.index.SliceIndexRangeFromUsizeSlice`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.validated_limb` — Funs.lean:22873
- Model: none.
- Calls: none.
- Externals/interfaces: `core.num.U32.from_le_bytes`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.validated_values_loop.body` — Funs.lean:22892
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.validated_limb` (22873).
- Externals/interfaces: `aspis_core.field.QM31`; `core.slice.index.Slice.index`; `core.slice.index.SliceIndexRangeUsizeSlice`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.validated_values_loop` — Funs.lean:22922
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.validated_values_loop.body` (22892).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.validated_values` — Funs.lean:22936
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_r1_cost_probe.r1_wire.validated_values_loop` (22922).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k` — Funs.lean:22948
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.ValidatedRecord.payload` (22862); `aspis_r1_cost_probe.r1_wire.validated_values` (22936).
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error.InvalidRow`; `aspis_r1_cost_probe.r1_wire.Error.Length`; `core.result.Result.Err`; `core.result.Result.Ok`; `core.slice.Slice.get`; `core.slice.index.SliceIndexRangeUsizeSlice`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.claims` — Funs.lean:23595
- Model: R1SelectedOpeningData.lean (Payloads/data; claims layout join owed).
- Calls: `aspis_core.field.QM31.Insts.CoreMarkerCopy` (1502); `aspis_core.field.QM31.ZERO` (855); `aspis_core.r0.heap.filled` (2637); `aspis_r1_cost_probe.r1_semantic.claims.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError` (23583); `aspis_r1_cost_probe.r1_semantic.claims.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxSliceArrayQM3129Error` (23556); `aspis_r1_cost_probe.r1_wire.Prefix.validated_record` (12516); `aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k` (22948).
- Externals/interfaces: `alloc.alloc.Global`; `alloc.vec.Vec.into_boxed_slice`; `aspis_core.field.QM31`; `aspis_r1_cost_probe.r1_wire.Error`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`; `core.result.Result.map_err`.
- S1 direct: none in worklist.

### `aspis_core.field.M31.reduce_u64` — Funs.lean:374
- Model: none.
- Calls: `aspis_core.field.reduce_u64` (247).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.semantic_boundary_loop.body` — Funs.lean:23209
- Model: none.
- Calls: none.
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.semantic_boundary_loop` — Funs.lean:23246
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.semantic_boundary_loop.body` (23209).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.semantic_boundary` — Funs.lean:23261
- Model: none.
- Calls: `aspis_core.field.M31.reduce_u64` (374); `aspis_r1_cost_probe.r1_semantic.semantic_boundary_loop` (23246).
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.mul_add.PP` — Funs.lean:2079
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.mul_add.closure.Insts.CoreOpsFunctionFnTupleU64U64.call` — Funs.lean:2065
- Model: none.
- Calls: none.
- Externals/interfaces: `core.num.U64.wrapping_add`.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.mul_add` — Funs.lean:2089
- Model: none.
- Calls: `aspis_core.field.P` (189); `aspis_core.field.QM31.mul_add.PP` (2079); `aspis_core.field.QM31.mul_add.closure.Insts.CoreOpsFunctionFnTupleU64U64.call` (2065); `aspis_core.field.reduce_u64` (247).
- Externals/interfaces: `core.num.U64.wrapping_add`; `core.num.U64.wrapping_sub`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.semantic_value_loop.body` — Funs.lean:23160
- Model: none.
- Calls: `aspis_core.field.QM31.mul_add` (2089).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.semantic_value_loop` — Funs.lean:23180
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.semantic_value_loop.body` (23160).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.semantic_value` — Funs.lean:23196
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_r1_cost_probe.r1_semantic.semantic_value_loop` (23180).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated` — Funs.lean:12536
- Model: none.
- Calls: none.
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error.RowOrder`; `core.result.Result.Err`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed` — Funs.lean:12570
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row` — Funs.lean:12581
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.qm31_digits_loop0.body` — Funs.lean:9595
- Model: none.
- Calls: none.
- Externals/interfaces: `core.num.U32.from_le_bytes`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.qm31_digits_loop0` — Funs.lean:9622
- Model: none.
- Calls: `aspis_r1_cost_probe.sampler.qm31_digits_loop0.body` (9595).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.qm31_div_pass_loop.body` — Funs.lean:9544
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.qm31_div_pass_loop` — Funs.lean:9569
- Model: none.
- Calls: `aspis_r1_cost_probe.sampler.qm31_div_pass_loop.body` (9544).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.qm31_div_pass` — Funs.lean:9582
- Model: none.
- Calls: `aspis_r1_cost_probe.sampler.qm31_div_pass_loop` (9569).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.qm31_digits_loop1.body` — Funs.lean:9636
- Model: none.
- Calls: `aspis_r1_cost_probe.sampler.qm31_div_pass` (9582).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.qm31_digits_loop1` — Funs.lean:9654
- Model: none.
- Calls: `aspis_r1_cost_probe.sampler.qm31_digits_loop1.body` (9636).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.qm31_digits` — Funs.lean:9668
- Model: none.
- Calls: `aspis_r1_cost_probe.sampler.qm31_digits_loop0` (9622); `aspis_r1_cost_probe.sampler.qm31_digits_loop1` (9654).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.qm31_sample` — Funs.lean:9681
- Model: none.
- Calls: `aspis_core.field.CM31.new` (1431); `aspis_r1_cost_probe.sampler.qm31_digits` (9668).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated` — Funs.lean:12590
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated` (12536); `aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed` (12570); `aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row` (12581); `aspis_r1_cost_probe.sampler.qm31_sample` (9681).
- Externals/interfaces: `aspis_core.field.QM31`; `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.Error.InvalidRow`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.semantic_round` — Funs.lean:23291
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.semantic_boundary` (23261); `aspis_r1_cost_probe.r1_semantic.semantic_value` (23196); `aspis_r1_cost_probe.r1_wire.Prefix.validated_record` (12516); `aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated` (12590); `aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k` (22948).
- Externals/interfaces: `aspis_core.field.QM31`; `aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31`; `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.Error.Boundary`; `aspis_r1_cost_probe.r1_wire.SemanticTranscript`; `core.cmp.PartialEq.ne.trait_default`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.semantic_rounds` — Funs.lean:23361
- Model: R3SemanticEquationCore.lean (Equations; no emitted loop counterpart).
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_r1_cost_probe.r1_semantic.semantic_round` (23291); `aspis_r1_cost_probe.r1_wire.Prefix.validated_record` (12516); `aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k` (22948).
- Externals/interfaces: `aspis_core.field.QM31`; `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.SemanticTranscript`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once` — Funs.lean:23131
- Model: none.
- Calls: none.
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error.Public`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError` — Funs.lean:23145
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once` (23131).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:23062
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:23079
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (23062).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:23096
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (23079).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:23112
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (23062); `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (23096).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:22992
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:23010
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (22992).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:23027
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (23010).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:23043
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (22992); `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (23027).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.Prefix.payload` — Funs.lean:22739
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.Prefix.record` (12500).
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`; `core.slice.index.Slice.index`; `core.slice.index.SliceIndexRangeFromUsizeSlice`.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.sub` — Funs.lean:446
- Model: none.
- Calls: `aspis_core.field.M31.sub` (220).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.sub` — Funs.lean:665
- Model: none.
- Calls: `aspis_core.field.CM31.sub` (446).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.square_n_loop.body` — Funs.lean:280
- Model: none.
- Calls: `aspis_core.field.M31.mul` (266).
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_core.field.square_n_loop` — Funs.lean:297
- Model: none.
- Calls: `aspis_core.field.square_n_loop.body` (280).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.square_n` — Funs.lean:309
- Model: none.
- Calls: `aspis_core.field.square_n_loop` (297).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.M31.inv` — Funs.lean:320
- Model: none.
- Calls: `aspis_core.field.M31.mul` (266); `aspis_core.field.square_n` (309).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.inv` — Funs.lean:358
- Model: none.
- Calls: `aspis_core.field.M31.add` (196); `aspis_core.field.M31.inv` (320); `aspis_core.field.M31.mul` (266); `aspis_core.field.M31.neg` (346).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.mul` — Funs.lean:407
- Model: none.
- Calls: `aspis_core.field.M31.mul` (266); `aspis_core.field.M31.reduce_u64` (374); `aspis_core.field.M31.sub` (220).
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.neg` — Funs.lean:435
- Model: none.
- Calls: `aspis_core.field.M31.neg` (346).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.square` — Funs.lean:384
- Model: none.
- Calls: `aspis_core.field.M31.double` (211); `aspis_core.field.M31.mul` (266); `aspis_core.field.M31.reduce_u64` (374); `aspis_core.field.P` (189).
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_core.field.M31.is_zero` — Funs.lean:156
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.is_zero` — Funs.lean:165
- Model: none.
- Calls: `aspis_core.field.M31.is_zero` (156).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.is_zero` — Funs.lean:177
- Model: none.
- Calls: `aspis_core.field.CM31.is_zero` (165).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.mul_by_r` — Funs.lean:235
- Model: none.
- Calls: `aspis_core.field.M31.add` (196); `aspis_core.field.M31.double` (211); `aspis_core.field.M31.sub` (220).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.try_inv` — Funs.lean:459
- Model: none.
- Calls: `aspis_core.field.CM31.inv` (358); `aspis_core.field.CM31.mul` (407); `aspis_core.field.CM31.neg` (435); `aspis_core.field.CM31.square` (384); `aspis_core.field.CM31.sub` (446); `aspis_core.field.QM31.is_zero` (177); `aspis_core.field.mul_by_r` (235).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.circle.secure_circle_point_from_parameter` — Funs.lean:713
- Model: none.
- Calls: `aspis_core.field.QM31.ONE` (705); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.square` (504); `aspis_core.field.QM31.sub` (665); `aspis_core.field.QM31.try_inv` (459).
- Externals/interfaces: `aspis_core.circle.CirclePointError.SingularParameter`; `core.result.Result.Err`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.ZERO` — Funs.lean:738
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.circle.secure_ood_circle_point_from_parameter` — Funs.lean:746
- Model: none.
- Calls: `aspis_core.circle.secure_circle_point_from_parameter` (713); `aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq` (109); `aspis_core.field.CM31.ZERO` (738).
- Externals/interfaces: `aspis_core.circle.CirclePointError`; `aspis_core.circle.CirclePointError.ParameterInCm31Subfield`; `aspis_core.circle.SecureCirclePoint`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.ONE` — Funs.lean:1423
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS` — Funs.lean:3515
- Model: none.
- Calls: `aspis_core.field.CM31.ONE` (1423); `aspis_core.field.CM31.ZERO` (738).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.transcript.circle_fallback_point` — Funs.lean:3527
- Model: none.
- Calls: `aspis_core.circle.secure_ood_circle_point_from_parameter` (746); `aspis_core.field.QM31.ONE` (705); `aspis_core.field.QM31.ZERO` (855); `aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS` (3515).
- Externals/interfaces: `core.result.Result.Err`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint.call_once` — Funs.lean:22762
- Model: none.
- Calls: `aspis_core.transcript.circle_fallback_point` (3527).
- Externals/interfaces: `aspis_core.r0_transcript.CircleRow.First`; `aspis_core.r0_transcript.CircleRow.Second`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint` — Funs.lean:22779
- Model: none.
- Calls: `aspis_r1_cost_probe.sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint.call_once` (22762).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.sampler.circle_sample` — Funs.lean:22792
- Model: none.
- Calls: `aspis_core.circle.secure_ood_circle_point_from_parameter` (746); `aspis_r1_cost_probe.sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint` (22779); `aspis_r1_cost_probe.sampler.qm31_sample` (9681).
- Externals/interfaces: `core.result.Result.unwrap_or_else`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated` — Funs.lean:22807
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated` (12536); `aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed` (12570); `aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row` (12581); `aspis_r1_cost_probe.sampler.circle_sample` (22792).
- Externals/interfaces: `aspis_core.circle.SecureCirclePoint`; `aspis_core.r0_transcript.CircleRow.First`; `aspis_core.r0_transcript.CircleRow.Second`; `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.Error.InvalidRow`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.SemanticTranscript.impl.state` — Funs.lean:12360
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:13887
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:13906
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (13887).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:13923
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (13906).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:13937
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (13887); `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (13923).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31.call_once` — Funs.lean:13854
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31` — Funs.lean:13871
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31.call_once` (13854).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error.call_once` — Funs.lean:13823
- Model: none.
- Calls: none.
- Externals/interfaces: `aspis_core.state_only_prefix.r0.Error.Public`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error` — Funs.lean:13839
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error.call_once` (13823).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body` — Funs.lean:22264
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.QM31.sub` (665).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0` — Funs.lean:22290
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body` (22264).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0.body` — Funs.lean:22307
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0` (22290).
- Externals/interfaces: `core.slice.iter.IteratorSliceIter.next`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0` — Funs.lean:22330
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0.body` (22307).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand` — Funs.lean:22346
- Model: none.
- Calls: `aspis_core.field.QM31.ONE` (705); `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0` (22330).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.at_point` — Funs.lean:22363
- Model: R0P/SemDecision.lean:68 (selAt).
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand` (22346).
- Externals/interfaces: `aspis_core.field.QM31`; `core.array.Array.index`; `core.ops.index.IndexSlice`; `core.slice.index.SliceIndexRangeFromUsizeSlice`; `core.slice.index.SliceIndexRangeToUsizeSlice`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point` — Funs.lean:22388
- Model: R0P/SemDecision.lean:68 (selAt).
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.at_point` (22363).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_SCRATCH` — Funs.lean:21603
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.constants.ACTIVE_ROW_MASKS` — Funs.lean:21914
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis_loop0.body` — Funs.lean:21947
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_statement.pool_v1.pair_forest_copy_terminal.constants.ACTIVE_ROW_MASKS` (21914).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis_loop0` — Funs.lean:21988
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis_loop0.body` (21947).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis.MASKS` — Funs.lean:21935
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis_loop1.body` — Funs.lean:22006
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis.MASKS` (21935).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis_loop1` — Funs.lean:22090
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis_loop1.body` (22006).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis` — Funs.lean:22108
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis_loop0` (21988); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis_loop1` (22090).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active` — Funs.lean:22125
- Model: R0P/Copy.lean:40 (copyActiveLiteral).
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_mask_basis` (22108).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_residual` — Funs.lean:21676
- Model: R0P/Copy.lean:111 (copyResidual).
- Calls: `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.sub` (665).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1` — Funs.lean:22138
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATE_GROUPS` — Funs.lean:20510
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATE_LOCALS` — Funs.lean:20234
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_group_local_coordinates_loop.body` — Funs.lean:20524
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATE_GROUPS` (20510); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATE_LOCALS` (20234).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_group_local_coordinates_loop` — Funs.lean:20559
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_group_local_coordinates_loop.body` (20524).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_group_local_coordinates` — Funs.lean:20575
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_group_local_coordinates_loop` (20559).
- Externals/interfaces: `core.num.U8.MAX`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATES` — Funs.lean:20588
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_group_local_coordinates` (20575).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATE_GROUPS` — Funs.lean:20219
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATE_LOCALS` — Funs.lean:21197
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATE_PATTERNS` — Funs.lean:21449
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_pattern_local_coordinates_loop.body` — Funs.lean:21464
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATE_GROUPS` (20219); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATE_LOCALS` (21197); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATE_PATTERNS` (21449).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_pattern_local_coordinates_loop` — Funs.lean:21507
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_pattern_local_coordinates_loop.body` (21464).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_pattern_local_coordinates` — Funs.lean:21524
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_pattern_local_coordinates_loop` (21507).
- Externals/interfaces: `core.num.U8.MAX`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATES` — Funs.lean:21538
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_pattern_local_coordinates` (21524).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_PATTERN_OFFSET` — Funs.lean:21172
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_WEIGHT_OFFSET` — Funs.lean:20321
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.selected_binary_weight` — Funs.lean:21436
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.accumulate_endpoint_selector_tensor_basis` — Funs.lean:21548
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATES` (20588); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATES` (21538); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_PATTERN_OFFSET` (21172); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_WEIGHT_OFFSET` (20321); `aspis_statement.pool_v1.pair_forest_copy_terminal.selected_binary_weight` (21436).
- Externals/interfaces: `core.convert.num.FromUsizeU16.from`; `core.convert.num.FromUsizeU8.from`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_LINKS` — Funs.lean:19253
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.M31.ONE` — Funs.lean:1384
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq` — Funs.lean:21614
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight` — Funs.lean:21631
- Model: none.
- Calls: `aspis_core.field.M31.ONE` (1384); `aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq` (21614).
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.PrivateTransfer`; `aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Withdrawal`; `core.convert.num.FromU32Bool.from`; `core.convert.num.FromU32U8.from`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop.body` — Funs.lean:22148
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1` (22138); `aspis_statement.pool_v1.pair_forest_copy_terminal.accumulate_endpoint_selector_tensor_basis` (21548); `aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_LINKS` (19253); `aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight` (21631).
- Externals/interfaces: `alloc.vec.Vec.deref_mut`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop` — Funs.lean:22190
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop.body` (22148).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_GROUP_OFFSETS` — Funs.lean:20999
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_COORDINATE_PATTERNS` — Funs.lean:21009
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values_loop0_loop0.body` — Funs.lean:21023
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_COORDINATE_PATTERNS` (21009); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_GROUP_OFFSETS` (20999).
- Externals/interfaces: `core.convert.num.FromUsizeU8.from`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values_loop0_loop0` — Funs.lean:21058
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values_loop0_loop0.body` (21023).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values_loop0.body` — Funs.lean:21077
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_GROUP_OFFSETS` (20999); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values_loop0_loop0` (21058).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values_loop0` — Funs.lean:21105
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values_loop0.body` (21077).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values` — Funs.lean:21123
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values_loop0` (21105).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_GROUP_OFFSETS` — Funs.lean:21212
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.M31.ZERO` — Funs.lean:1376
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop0.body` — Funs.lean:20598
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATES` (20588); `aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_LINKS` (19253).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop0` — Funs.lean:20644
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop0.body` (20598).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop1.body` — Funs.lean:20660
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop1` — Funs.lean:20685
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop1.body` (20660).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets` — Funs.lean:20702
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop0` (20644); `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets_loop1` (20685).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_TAG_COORDINATE_OFFSETS` — Funs.lean:20718
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.build_copy_tag_coordinate_offsets` (20702).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_TAG_TERMS` — Funs.lean:20403
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop0.body` — Funs.lean:20728
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_TAG_TERMS` (20403).
- Externals/interfaces: `core.convert.num.FromU64U32.from`; `core.convert.num.FromUsizeU8.from`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop0` — Funs.lean:20780
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop0.body` (20728).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop1.body` — Funs.lean:20798
- Model: none.
- Calls: `aspis_core.field.M31.add` (196); `aspis_core.field.M31.reduce_u64` (374).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop1` — Funs.lean:20823
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop1.body` (20798).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0.body` — Funs.lean:20840
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop0` (20780); `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0_loop1` (20823).
- Externals/interfaces: `core.cmp.OrdUsize`; `core.cmp.min`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0` — Funs.lean:20869
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0.body` (20840).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot` — Funs.lean:20887
- Model: none.
- Calls: `aspis_core.field.CM31.new` (1431); `aspis_core.field.M31.ZERO` (1376); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_TAG_COORDINATE_OFFSETS` (20718); `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot_loop0` (20869).
- Externals/interfaces: `core.convert.num.FromUsizeU16.from`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_value` — Funs.lean:20916
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_dot` (20887).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:20929
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_tag_coordinate_value` (20916).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:20952
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (20929).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:20969
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (20952).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:20983
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (20929); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (20969).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:20331
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_WEIGHT_OFFSET` (20321).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:20356
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (20331).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:20373
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (20356).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:20387
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (20331); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (20373).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:20248
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_COORDINATE_LOCALS` (20234).
- Externals/interfaces: `core.convert.num.FromUsizeU8.from`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:20274
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (20248).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:20291
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (20274).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:20305
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (20248); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (20291).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_from_karatsuba_channel_sums.closure.Insts.CoreOpsFunctionFnTupleArrayU643CM31.call` — Funs.lean:1635
- Model: none.
- Calls: `aspis_core.field.M31.reduce_u64` (374); `aspis_core.field.M31.sub` (220).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_from_karatsuba_channel_sums` — Funs.lean:1656
- Model: none.
- Calls: `aspis_core.field.CM31.add` (678); `aspis_core.field.CM31.sub` (446); `aspis_core.field.mul_by_r` (235); `aspis_core.field.qm31_from_karatsuba_channel_sums.closure.Insts.CoreOpsFunctionFnTupleArrayU643CM31.call` (1635).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body` — Funs.lean:1683
- Model: none.
- Calls: none.
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_accumulate_product_channels_loop0_loop0` — Funs.lean:1715
- Model: none.
- Calls: `aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body` (1683).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_accumulate_product_channels_loop0.body` — Funs.lean:1734
- Model: none.
- Calls: `aspis_core.field.qm31_accumulate_product_channels_loop0_loop0` (1715).
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_accumulate_product_channels_loop0` — Funs.lean:1757
- Model: none.
- Calls: `aspis_core.field.qm31_accumulate_product_channels_loop0.body` (1734).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_accumulate_product_channels` — Funs.lean:1774
- Model: none.
- Calls: `aspis_core.field.CM31.add` (678); `aspis_core.field.M31.add` (196); `aspis_core.field.qm31_accumulate_product_channels_loop0` (1757).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products_small_loop.body` — Funs.lean:1804
- Model: none.
- Calls: `aspis_core.field.qm31_accumulate_product_channels` (1774).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products_small_loop` — Funs.lean:1824
- Model: none.
- Calls: `aspis_core.field.qm31_sum_products_small_loop.body` (1804).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products_small` — Funs.lean:1839
- Model: none.
- Calls: `aspis_core.field.qm31_from_karatsuba_channel_sums` (1656); `aspis_core.field.qm31_sum_products_small_loop` (1824).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products2` — Funs.lean:1855
- Model: none.
- Calls: `aspis_core.field.qm31_sum_products_small` (1839).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products3` — Funs.lean:1867
- Model: none.
- Calls: `aspis_core.field.qm31_sum_products_small` (1839).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products4` — Funs.lean:1879
- Model: none.
- Calls: `aspis_core.field.qm31_sum_products_small` (1839).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.qm31_sum_products_up_to4` — Funs.lean:21138
- Model: none.
- Calls: `aspis_core.field.QM31.mul` (588); `aspis_core.field.qm31_sum_products2` (1855); `aspis_core.field.qm31_sum_products3` (1867); `aspis_core.field.qm31_sum_products4` (1879).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop0_loop0.body` — Funs.lean:21222
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (20983); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (20387); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (20305); `aspis_statement.pool_v1.pair_forest_copy_terminal.qm31_sum_products_up_to4` (21138).
- Externals/interfaces: `core.array.from_fn`; `core.cmp.OrdUsize`; `core.cmp.min`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop0_loop0` — Funs.lean:21270
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop0_loop0.body` (21222).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop0.body` — Funs.lean:21291
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_GROUP_LOCAL_GROUP_OFFSETS` (21212); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop0_loop0` (21270).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop0` — Funs.lean:21326
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop0.body` (21291).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_OUTPUT_COORDINATES` — Funs.lean:21182
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop1.body` — Funs.lean:21346
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATE_GROUPS` (20219); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_COORDINATE_LOCALS` (21197); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_PATTERN_LOCAL_OUTPUT_COORDINATES` (21182); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_PATTERN_OFFSET` (21172).
- Externals/interfaces: `core.convert.num.FromUsizeU8.from`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop1` — Funs.lean:21390
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop1.body` (21346).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis` — Funs.lean:21409
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_pattern_basis_values` (21123); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop0` (21326); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis_loop1` (21390).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier.call_mut` — Funs.lean:1561
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.new` (1539).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnOnceTupleQM31PreparedQm31Multiplier.call_once` — Funs.lean:1576
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.new` (1539).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnOnceTupleQM31PreparedQm31Multiplier` — Funs.lean:1588
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnOnceTupleQM31PreparedQm31Multiplier.call_once` (1576).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier` — Funs.lean:1601
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier.call_mut` (1561); `P.Insts.CoreOpsFunctionFnOnceTupleQM31PreparedQm31Multiplier` (1588).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.CM31.from_m31` — Funs.lean:1442
- Model: none.
- Calls: `aspis_core.field.M31.ZERO` (1376).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.QM31.from_cm31` — Funs.lean:2056
- Model: none.
- Calls: `aspis_core.field.CM31.ZERO` (738).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.lift_m31` — Funs.lean:21768
- Model: none.
- Calls: `aspis_core.field.CM31.from_m31` (1442); `aspis_core.field.QM31.from_cm31` (2056).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_windowed_loop.body` — Funs.lean:21778
- Model: none.
- Calls: `aspis_core.field.QM31.mul` (588).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_windowed_loop` — Funs.lean:21801
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_windowed_loop.body` (21778).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_window_loop.body` — Funs.lean:21716
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.QM31.add` (691).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_window_loop` — Funs.lean:21739
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_window_loop.body` (21716).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_window` — Funs.lean:21756
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_window_loop` (21739).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_windowed` — Funs.lean:21819
- Model: R0P/Copy.lean:57 (copyPatternValuesLiteral).
- Calls: `P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier` (1601); `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.sub` (665); `aspis_statement.pool_v1.pair_forest_copy_terminal.lift_m31` (21768); `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_windowed_loop` (21801); `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_window` (21756).
- Externals/interfaces: `core.array.Array.map`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values` — Funs.lean:21901
- Model: R0P/Copy.lean:57 (copyPatternValuesLiteral).
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_windowed` (21819).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors` — Funs.lean:22211
- Model: R0P/Copy.lean:126 (copyEvaluateWithSelectors).
- Calls: `aspis_core.field.QM31.Insts.CoreCloneClone` (1493); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.mul` (588); `aspis_statement.pool_v1.pair_forest_copy_terminal.COPY_SELECTOR_TENSOR_SCRATCH` (21603); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active` (22125); `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_residual` (21676); `aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop` (22190); `aspis_statement.pool_v1.pair_forest_copy_terminal.finish_selector_tensor_basis` (21409); `aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values` (21901).
- Externals/interfaces: `alloc.vec.Vec.deref`; `alloc.vec.from_elem`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1` — Funs.lean:16354
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_H1_COLUMN` — Funs.lean:19232
- Model: none.
- Calls: `aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS` (3073); `aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1` (16354).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_G_COLUMN` — Funs.lean:19242
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_H1_COLUMN` (19232).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1` — Funs.lean:16365
- Model: none.
- Calls: `aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS` (3073); `aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1` (16354).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim` — Funs.lean:16378
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1` (16365).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:16593
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim` (16378).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:16611
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (16593).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:16628
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (16611).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:16642
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (16593); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (16628).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:16528
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim` (16378).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:16546
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (16528).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:16563
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (16546).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:16577
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (16528); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (16563).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:16463
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim` (16378).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:16481
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (16463).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:16498
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (16481).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:16512
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (16463); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (16498).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:16394
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1` (16354); `aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim` (16378).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:16416
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (16394).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:16433
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (16416).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:16447
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (16394); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (16433).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0.body` — Funs.lean:22399
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.QM31.add` (691).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0` — Funs.lean:22422
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0.body` (22399).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1.body` — Funs.lean:22440
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.QM31.add` (691).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1` — Funs.lean:22463
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1.body` (22440).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.copy_variant` — Funs.lean:16674
- Model: none.
- Calls: none.
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.PrivateTransfer`; `aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Withdrawal`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.PrivateTransfer`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.Withdrawal`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.invalid_withdrawal_amount` — Funs.lean:16658
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0.body` — Funs.lean:18472
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691).
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0` — Funs.lean:18495
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0.body` (18472).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0.body` — Funs.lean:18513
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0` (18495).
- Externals/interfaces: `core.clone.CloneUsize`; `core.ops.range.Range.Insts.CoreCloneClone.clone`; `core.slice.iter.IteratorSliceIter.next`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0` — Funs.lean:18538
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0.body` (18513).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high` — Funs.lean:18554
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0` (18538).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.poseidon_selectors` — Funs.lean:19027
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high` (18554).
- Externals/interfaces: `core.ops.range.Range`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row` — Funs.lean:17846
- Model: R0P/Copy.lean:25 (copySelectorRow).
- Calls: `aspis_core.field.QM31.mul` (588).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK` — Funs.lean:17893
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.INPUT_OCCUPANCY_ROW` — Funs.lean:17825
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.OUTPUT_OCCUPANCY_ROW` — Funs.lean:17815
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call` — Funs.lean:2201
- Model: none.
- Calls: none.
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_pack_base4` — Funs.lean:2214
- Model: none.
- Calls: `aspis_core.field.CM31.new` (1431); `aspis_core.field.M31.reduce_u64` (374); `aspis_core.field.P` (189); `aspis_core.field.QM31.Insts.CoreMarkerCopy` (1502); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call` (2201).
- Externals/interfaces: `aspis_core.field.QM31`; `core.array.Array.index_mut`; `core.convert.num.FromU64U32.from`; `core.ops.index.IndexMutSlice`; `core.slice.Slice.copy_from_slice`; `core.slice.index.SliceIndexRangeToUsizeSlice`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:17672
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:17701
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (17672).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:17719
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (17701).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:17733
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (17672); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (17719).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body` — Funs.lean:17750
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_core.field.qm31_pack_base4` (2214); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (17733).
- Externals/interfaces: `core.array.from_fn`; `core.iter.range.StepUsize`; `core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop` — Funs.lean:17780
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body` (17750).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted` — Funs.lean:17797
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop` (17780).
- Externals/interfaces: `core.ops.range.RangeInclusive.new`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31` — Funs.lean:16727
- Model: none.
- Calls: `aspis_core.field.CM31.from_m31` (1442); `aspis_core.field.QM31.from_cm31` (2056).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_factored_loop.body` — Funs.lean:17559
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616).
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_factored_loop` — Funs.lean:17585
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_factored_loop.body` (17559).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.poseidon2.DIGEST_ELEMS` — Funs.lean:17145
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_factored` — Funs.lean:17604
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ONE` (705); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.sub` (665); `aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31` (16727); `aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_factored_loop` (17585); `aspis_statement.poseidon2.DIGEST_ELEMS` (17145).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.variant_expected_output` — Funs.lean:17651
- Model: none.
- Calls: none.
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.PrivateTransfer`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.Withdrawal`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_occupancy_lanes` — Funs.lean:17862
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row` (17846); `aspis_statement.pool_v1.pair_forest_semantic_terminal.INPUT_OCCUPANCY_ROW` (17825); `aspis_statement.pool_v1.pair_forest_semantic_terminal.OUTPUT_OCCUPANCY_ROW` (17815); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted` (17797); `aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_factored` (17604); `aspis_statement.pool_v1.pair_forest_semantic_terminal.variant_expected_output` (17651).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.poseidon2.RATE` — Funs.lean:16232
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_factored` — Funs.lean:18366
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ONE` (705); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.sub` (665); `aspis_statement.poseidon2.RATE` (16232).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_path_lanes` — Funs.lean:18570
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted` (17797); `aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_factored` (18366); `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high` (18554).
- Externals/interfaces: `core.ops.range.Range`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:18625
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_statement.poseidon2.RATE` (16232).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:18650
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (18625).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:18667
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (18650).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:18681
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (18625); `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (18667).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored` — Funs.lean:18697
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (18681).
- Externals/interfaces: `core.array.from_fn`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.initial_variant_selectors` — Funs.lean:18794
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691).
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.PrivateTransfer`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.Withdrawal`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:18723
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_statement.poseidon2.RATE` (16232).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:18747
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (18723).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:18764
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (18747).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:18778
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (18723); `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (18764).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.spend.DOMAIN_NOTE` — Funs.lean:18602
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.spend.DOMAIN_NULLIFIER` — Funs.lean:18609
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.spend.DOMAIN_OWNER_KEY` — Funs.lean:18617
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption` — Funs.lean:18822
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.mul_m31` (1058); `aspis_core.field.QM31.sub` (665); `aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_factored` (18697); `aspis_statement.pool_v1.pair_forest_semantic_terminal.initial_variant_selectors` (18794); `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (18778); `aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high` (18554); `aspis_statement.poseidon2.RATE` (16232); `aspis_statement.spend.DOMAIN_NOTE` (18602); `aspis_statement.spend.DOMAIN_NULLIFIER` (18609); `aspis_statement.spend.DOMAIN_OWNER_KEY` (18617).
- Externals/interfaces: `core.array.from_fn`; `core.ops.range.Range`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_schedule_lanes` — Funs.lean:18920
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted` (17797); `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption` (18822).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:18020
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:18049
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (18020).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:18067
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (18049).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:18081
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (18020); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (18067).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector_loop.body` — Funs.lean:18098
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.qm31_pack_base4` (2214); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (18081).
- Externals/interfaces: `core.array.from_fn`; `core.iter.range.StepUsize`; `core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector_loop` — Funs.lean:18130
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector_loop.body` (18098).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector` — Funs.lean:18148
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector_loop` (18130).
- Externals/interfaces: `core.ops.range.RangeInclusive.new`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:17902
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row` (17846); `aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK` (17893).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:17923
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (17902).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:17940
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (17923).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:17954
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (17902); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (17940).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0.body` — Funs.lean:18168
- Model: none.
- Calls: `aspis_core.field.QM31.square` (504); `aspis_core.field.QM31.sub` (665).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0` — Funs.lean:18191
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0.body` (18168).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1.body` — Funs.lean:18208
- Model: none.
- Calls: `aspis_core.field.QM31.square` (504); `aspis_core.field.QM31.sub` (665).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1` — Funs.lean:18232
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1.body` (18208).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2.body` — Funs.lean:18249
- Model: none.
- Calls: `aspis_core.field.QM31.square` (504); `aspis_core.field.QM31.sub` (665).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2` — Funs.lean:18273
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2.body` (18249).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop.body` — Funs.lean:17970
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop` — Funs.lean:17991
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop.body` (17970).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10` — Funs.lean:18007
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop` (17991).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes` — Funs.lean:18290
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.mul_m31` (1058); `aspis_core.field.QM31.sub` (665); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row` (17846); `aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK` (17893); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted` (17797); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_shared_selector` (18148); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (17954); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0` (18191); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1` (18232); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2` (18273); `aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10` (18007).
- Externals/interfaces: `core.array.Array.map`.
- S1 direct: none in worklist.

### `aspis_core.field.M31.constructor` — Funs.lean:1322
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnMutTupleU32M31.call_mut` — Funs.lean:1331
- Model: none.
- Calls: `aspis_core.field.M31.constructor` (1322).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnOnceTupleU32M31.call_once` — Funs.lean:1343
- Model: none.
- Calls: `aspis_core.field.M31.constructor` (1322).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnOnceTupleU32M31` — Funs.lean:1354
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnOnceTupleU32M31.call_once` (1343).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnMutTupleU32M31` — Funs.lean:1364
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnMutTupleU32M31.call_mut` (1331); `P.Insts.CoreOpsFunctionFnOnceTupleU32M31` (1354).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1` — Funs.lean:16812
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root` — Funs.lean:16907
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnMutTupleU32M31` (1364); `aspis_core.field.M31.constructor` (1322); `aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1` (16812).
- Externals/interfaces: `core.array.Array.map`.
- S1 direct: none in worklist.

### `aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK` — Funs.lean:16802
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.append_level_packed_selector_tensor` — Funs.lean:16921
- Model: none.
- Calls: `aspis_core.field.M31.add` (196); `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.sub` (665); `aspis_core.field.qm31_pack_base4` (2214); `aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root` (16907); `aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31` (16727); `aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK` (16802); `aspis_statement.poseidon2.RATE` (16232).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.append_levels_packed_selector_tensor_loop.body` — Funs.lean:17058
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_statement.pool_v1.pair_forest_semantic_terminal.append_level_packed_selector_tensor` (16921).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.append_levels_packed_selector_tensor_loop` — Funs.lean:17103
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.append_levels_packed_selector_tensor_loop.body` (17058).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.append_levels_packed_selector_tensor` — Funs.lean:17125
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_semantic_terminal.append_levels_packed_selector_tensor_loop` (17103).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop.body` — Funs.lean:17295
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop` — Funs.lean:17316
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop.body` (17295).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry` — Funs.lean:17330
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop` (17316).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.left_digest_packed_selector_tensor` — Funs.lean:17242
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.sub` (665); `aspis_core.field.qm31_pack_base4` (2214); `aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31` (16727).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.optional_carry_packed_selector_tensor` — Funs.lean:16737
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.sub` (665); `aspis_core.field.qm31_pack_base4` (2214); `aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31` (16727).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.optional_recipient_packed_selector_tensor_loop.body` — Funs.lean:17152
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.QM31.sub` (665); `aspis_core.field.qm31_pack_base4` (2214); `aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31` (16727); `aspis_statement.poseidon2.DIGEST_ELEMS` (17145).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.optional_recipient_packed_selector_tensor_loop` — Funs.lean:17203
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.optional_recipient_packed_selector_tensor_loop.body` (17152).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.optional_recipient_packed_selector_tensor` — Funs.lean:17222
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ZERO` (855); `aspis_statement.pool_v1.pair_forest_semantic_terminal.optional_recipient_packed_selector_tensor_loop` (17203).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_packed_selector_tensor` — Funs.lean:17340
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_statement.pool_v1.pair_forest_semantic_terminal.append_levels_packed_selector_tensor` (17125); `aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry` (17330); `aspis_statement.pool_v1.pair_forest_semantic_terminal.left_digest_packed_selector_tensor` (17242); `aspis_statement.pool_v1.pair_forest_semantic_terminal.optional_carry_packed_selector_tensor` (16737); `aspis_statement.pool_v1.pair_forest_semantic_terminal.optional_recipient_packed_selector_tensor` (17222).
- Externals/interfaces: `core.cmp.OrdUsize`; `core.cmp.min`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_packed` — Funs.lean:17544
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_packed_selector_tensor` (17340).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.scalar_lanes` — Funs.lean:16697
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691).
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.PrivateTransfer`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant.Withdrawal`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_packed` — Funs.lean:18942
- Model: R0P/LaneMap.lean:503 (semanticPackedLane).
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.sub` (665); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row` (17846); `aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK` (17893); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_occupancy_lanes` (17862); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_path_lanes` (18570); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted` (17797); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_schedule_lanes` (18920); `aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes` (18290); `aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31` (16727); `aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_packed` (17544); `aspis_statement.pool_v1.pair_forest_semantic_terminal.scalar_lanes` (16697).
- Externals/interfaces: `core.option.Option.is_some`; `core.option.Option.unwrap_or`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition_loop.body` — Funs.lean:19066
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root` (16907).
- Externals/interfaces: `aspis_core.field.M31.Insts.CoreCmpPartialEqM31`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.PoolV1PairForestSemanticTerminalErrorV1.InvalidAppendTransition`; `core.array.equality.PartialEqArray.ne`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`; `core.result.Result.Err`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition_loop` — Funs.lean:19149
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition_loop.body` (19066).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH` — Funs.lean:19047
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY` — Funs.lean:19057
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH` (19047).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition` — Funs.lean:19169
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry` (17330); `aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition_loop` (19149); `aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY` (19057).
- Externals/interfaces: `aspis_statement.pool_v1.pair_forest_semantic_terminal.PoolV1PairForestSemanticTerminalErrorV1.InvalidAppendTransition`; `core.array.equality.PartialEqArray.ne`; `core.cmp.PartialEq.ne.trait_default`; `core.cmp.PartialEqU64`; `core.cmp.PartialEqU8`; `core.option.Option.Insts.CoreCmpPartialEqOption`; `core.result.Result.Err`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0.body` — Funs.lean:1891
- Model: none.
- Calls: none.
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0` — Funs.lean:1926
- Model: none.
- Calls: `aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0.body` (1891).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products3_prepared_loop0_loop0.body` — Funs.lean:1945
- Model: none.
- Calls: `aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0` (1926).
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products3_prepared_loop0_loop0` — Funs.lean:1970
- Model: none.
- Calls: `aspis_core.field.qm31_sum_products3_prepared_loop0_loop0.body` (1945).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products3_prepared_loop0.body` — Funs.lean:1988
- Model: none.
- Calls: `aspis_core.field.CM31.add` (678); `aspis_core.field.M31.add` (196); `aspis_core.field.qm31_sum_products3_prepared_loop0_loop0` (1970).
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products3_prepared_loop0` — Funs.lean:2021
- Model: none.
- Calls: `aspis_core.field.qm31_sum_products3_prepared_loop0.body` (1988).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_sum_products3_prepared` — Funs.lean:2039
- Model: none.
- Calls: `aspis_core.field.qm31_from_karatsuba_channel_sums` (1656); `aspis_core.field.qm31_sum_products3_prepared_loop0` (2021).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:14028
- Model: none.
- Calls: `aspis_core.field.PreparedQm31Multiplier.mul` (1616); `aspis_core.field.QM31.sub` (665); `aspis_core.field.qm31_pack_base4` (2214); `aspis_core.field.qm31_sum_products3_prepared` (2039).
- Externals/interfaces: `aspis_core.field.QM31`; `core.array.Array.index`; `core.ops.index.IndexSlice`; `core.slice.index.SliceIndexRangeUsizeSlice`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:14066
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (14028).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:14083
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (14066).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:14097
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (14028); `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (14083).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.poseidon2.EXTERNAL_FINAL` — Funs.lean:16016
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.poseidon2.EXTERNAL_INITIAL` — Funs.lean:16050
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.poseidon2.POSEIDON2_WIDTH` — Funs.lean:14574
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.array_from_fn_copy_loop.body` — Funs.lean:15611
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.array_from_fn_copy_loop` — Funs.lean:15629
- Model: none.
- Calls: `aspis_statement.array_from_fn_copy_loop.body` (15611).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.array_from_fn_copy` — Funs.lean:15644
- Model: none.
- Calls: `aspis_statement.array_from_fn_copy_loop` (15629).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.extension_limbs` — Funs.lean:14560
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` — Funs.lean:15527
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.extension_limbs` (14560).
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` — Funs.lean:15565
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (15527).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` — Funs.lean:15582
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` (15565).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64` — Funs.lean:15596
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (15527); `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` (15582).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut` — Funs.lean:15659
- Model: none.
- Calls: `aspis_statement.array_from_fn_copy` (15644); `aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64` (15596).
- Externals/interfaces: `core.marker.CopyU64`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644.call_once` — Funs.lean:15677
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut` (15659).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644` — Funs.lean:15693
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644.call_once` (15677).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644` — Funs.lean:15707
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut` (15659); `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644` (15693).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324.call_mut` — Funs.lean:15133
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.extension_limbs` (14560).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnOnceTupleQM31ArrayU324.call_once` — Funs.lean:15147
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.extension_limbs` (14560).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnOnceTupleQM31ArrayU324` — Funs.lean:15159
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnOnceTupleQM31ArrayU324.call_once` (15147).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324` — Funs.lean:15170
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324.call_mut` (15133); `P.Insts.CoreOpsFunctionFnOnceTupleQM31ArrayU324` (15159).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.M31.reduce_u62` — Funs.lean:1391
- Model: none.
- Calls: `aspis_core.field.reduce_u64` (247).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.extension_from_raw_limbs` — Funs.lean:14542
- Model: none.
- Calls: `aspis_core.field.CM31.new` (1431); `aspis_core.field.M31.reduce_u62` (1391).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` — Funs.lean:15723
- Model: none.
- Calls: none.
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` — Funs.lean:15779
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (15723).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` — Funs.lean:15795
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` (15779).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64` — Funs.lean:15809
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (15723); `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` (15795).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy_row` — Funs.lean:15824
- Model: none.
- Calls: `aspis_statement.array_from_fn_copy` (15644); `aspis_statement.state_only_poseidon.extension_from_raw_limbs` (14542); `aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64` (15809).
- Externals/interfaces: `core.marker.CopyU64`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy_loop0.body` — Funs.lean:15839
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324` (15170); `aspis_statement.state_only_poseidon.extension_limbs` (14560); `aspis_statement.state_only_poseidon.external_linear_lazy_row` (15824).
- Externals/interfaces: `core.array.Array.map`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy_loop0` — Funs.lean:15886
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy_loop0.body` (15839).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` — Funs.lean:15460
- Model: none.
- Calls: none.
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` — Funs.lean:15481
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (15460).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` — Funs.lean:15497
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` (15481).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64` — Funs.lean:15511
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (15460); `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` (15497).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy_loop1.body` — Funs.lean:15901
- Model: none.
- Calls: `aspis_statement.array_from_fn_copy` (15644); `aspis_statement.poseidon2.POSEIDON2_WIDTH` (14574); `aspis_statement.state_only_poseidon.extension_from_raw_limbs` (14542); `aspis_statement.state_only_poseidon.extension_limbs` (14560); `aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64` (15511).
- Externals/interfaces: `core.marker.CopyU64`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy_loop1` — Funs.lean:15926
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_lazy_loop1.body` (15901).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_lazy` — Funs.lean:15941
- Model: none.
- Calls: `aspis_statement.array_from_fn_copy` (15644); `aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644` (15707); `aspis_statement.state_only_poseidon.external_linear_lazy_loop0` (15886); `aspis_statement.state_only_poseidon.external_linear_lazy_loop1` (15926).
- Externals/interfaces: `core.marker.CopyU64`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.pow5` — Funs.lean:14727
- Model: none.
- Calls: `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.square` (504).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_loop.body` — Funs.lean:15961
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_statement.state_only_poseidon.pow5` (14727).
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_loop` — Funs.lean:15984
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.full_round_loop.body` (15961).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round` — Funs.lean:16000
- Model: none.
- Calls: `aspis_statement.poseidon2.POSEIDON2_WIDTH` (14574); `aspis_statement.state_only_poseidon.external_linear_lazy` (15941); `aspis_statement.state_only_poseidon.full_round_loop` (15984).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31.call_mut` — Funs.lean:14894
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnOnceTupleQM31QM31.call_once` — Funs.lean:14909
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31.call_mut` (14894).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnOnceTupleQM31QM31` — Funs.lean:14925
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnOnceTupleQM31QM31.call_once` (14909).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31` — Funs.lean:14939
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31.call_mut` (14894); `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnOnceTupleQM31QM31` (14925).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND` — Funs.lean:15123
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` — Funs.lean:14955
- Model: none.
- Calls: none.
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` — Funs.lean:15012
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (14955).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` — Funs.lean:15029
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` (15012).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64` — Funs.lean:15043
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (14955); `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` (15029).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut` — Funs.lean:15059
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64` (15043).
- Externals/interfaces: `core.array.from_fn`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644.call_once` — Funs.lean:15077
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut` (15059).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644` — Funs.lean:15093
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644.call_once` (15077).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644` — Funs.lean:15107
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut` (15059); `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644` (15093).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0.body` — Funs.lean:15182
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND` (15123).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0` — Funs.lean:15203
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0.body` (15182).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw_loop0.body` — Funs.lean:15219
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0` (15203).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw_loop0` — Funs.lean:15238
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed_raw_loop0.body` (15219).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed_raw` — Funs.lean:15253
- Model: none.
- Calls: `P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324` (15170); `aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND` (15123); `aspis_statement.state_only_poseidon.extension_limbs` (14560); `aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644` (15107); `aspis_statement.state_only_poseidon.external_local_packed_raw_loop0` (15238).
- Externals/interfaces: `core.array.Array.map`; `core.array.from_fn`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_local_packed` — Funs.lean:15323
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.extension_from_raw_limbs` (14542); `aspis_statement.state_only_poseidon.external_local_packed_raw` (15253).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_packed_loop.body` — Funs.lean:15335
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_local_packed` (15323).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_packed_loop` — Funs.lean:15364
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.external_linear_packed_loop.body` (15335).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.external_linear_packed` — Funs.lean:15379
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31` (14939); `aspis_statement.state_only_poseidon.external_linear_packed_loop` (15364).
- Externals/interfaces: `core.array.Array.map`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_packed_loop.body` — Funs.lean:15404
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_statement.state_only_poseidon.pow5` (14727).
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_packed_loop` — Funs.lean:15428
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.full_round_packed_loop.body` (15404).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_packed` — Funs.lean:15444
- Model: none.
- Calls: `aspis_statement.poseidon2.POSEIDON2_WIDTH` (14574); `aspis_statement.state_only_poseidon.external_linear_packed` (15379); `aspis_statement.state_only_poseidon.full_round_packed_loop` (15428).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolate_three_constant_limb` — Funs.lean:14784
- Model: none.
- Calls: `aspis_core.field.M31.reduce_u64` (374).
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop.body` — Funs.lean:14807
- Model: none.
- Calls: `aspis_core.field.CM31.new` (1431); `aspis_statement.poseidon2.POSEIDON2_WIDTH` (14574); `aspis_statement.state_only_poseidon.interpolate_three_constant_limb` (14784).
- Externals/interfaces: `aspis_core.field.QM31`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop` — Funs.lean:14861
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop.body` (14807).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolate_three_constant_columns` — Funs.lean:14879
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop` (14861).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_full_pair_packed` — Funs.lean:16084
- Model: none.
- Calls: `aspis_statement.poseidon2.EXTERNAL_FINAL` (16016); `aspis_statement.poseidon2.EXTERNAL_INITIAL` (16050); `aspis_statement.state_only_poseidon.full_round` (16000); `aspis_statement.state_only_poseidon.full_round_packed` (15444); `aspis_statement.state_only_poseidon.interpolate_three_constant_columns` (14879).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_m31_dot_loop0.body` — Funs.lean:2322
- Model: none.
- Calls: none.
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_m31_dot_loop0` — Funs.lean:2367
- Model: none.
- Calls: `aspis_core.field.qm31_m31_dot_loop0.body` (2322).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_m31_dot_loop1_loop0.body` — Funs.lean:2382
- Model: none.
- Calls: none.
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_m31_dot_loop1_loop0` — Funs.lean:2427
- Model: none.
- Calls: `aspis_core.field.qm31_m31_dot_loop1_loop0.body` (2382).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_m31_dot_loop1_loop1.body` — Funs.lean:2443
- Model: none.
- Calls: `aspis_core.field.M31.reduce_u64` (374).
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_m31_dot_loop1_loop1` — Funs.lean:2467
- Model: none.
- Calls: `aspis_core.field.qm31_m31_dot_loop1_loop1.body` (2443).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_m31_dot_loop1.body` — Funs.lean:2482
- Model: none.
- Calls: `aspis_core.field.qm31_m31_dot_loop1_loop0` (2427); `aspis_core.field.qm31_m31_dot_loop1_loop1` (2467).
- Externals/interfaces: `core.cmp.OrdUsize`; `core.cmp.min`; `core.iter.adapters.step_by.IteratorStepBy.next`; `core.iter.range.StepUsize`; `core.iter.traits.iterator.IteratorRange`.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_m31_dot_loop1` — Funs.lean:2512
- Model: none.
- Calls: `aspis_core.field.qm31_m31_dot_loop1.body` (2482).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.qm31_m31_dot` — Funs.lean:2528
- Model: none.
- Calls: `aspis_core.field.CM31.new` (1431); `aspis_core.field.M31.reduce_u64` (374); `aspis_core.field.qm31_m31_dot_loop0` (2367); `aspis_core.field.qm31_m31_dot_loop1` (2512).
- Externals/interfaces: `core.iter.range.StepUsize`; `core.iter.traits.iterator.Iterator.step_by.trait_default`; `core.iter.traits.iterator.IteratorRange`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` — Funs.lean:14478
- Model: none.
- Calls: none.
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` — Funs.lean:14497
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (14478).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` — Funs.lean:14513
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` (14497).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64` — Funs.lean:14527
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (14478); `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` (14513).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` — Funs.lean:14411
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` — Funs.lean:14432
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (14411).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` — Funs.lean:14448
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` (14432).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64` — Funs.lean:14462
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (14411); `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` (14448).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy_loop0_loop0.body` — Funs.lean:14581
- Model: none.
- Calls: none.
- Externals/interfaces: `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy_loop0_loop0` — Funs.lean:14603
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy_loop0_loop0.body` (14581).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy_loop0.body` — Funs.lean:14619
- Model: none.
- Calls: `aspis_statement.poseidon2.POSEIDON2_WIDTH` (14574); `aspis_statement.state_only_poseidon.extension_limbs` (14560); `aspis_statement.state_only_poseidon.internal_linear_lazy_loop0_loop0` (14603).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy_loop0` — Funs.lean:14641
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy_loop0.body` (14619).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS` — Funs.lean:14328
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` — Funs.lean:14340
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS` (14328).
- Externals/interfaces: `core.convert.num.FromU32U8.from`; `core.convert.num.FromU64U32.from`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` — Funs.lean:14365
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (14340).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` — Funs.lean:14381
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once` (14365).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64` — Funs.lean:14395
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut` (14340); `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeU64` (14381).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy_loop1.body` — Funs.lean:14657
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.extension_from_raw_limbs` (14542); `aspis_statement.state_only_poseidon.extension_limbs` (14560); `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64` (14395).
- Externals/interfaces: `core.array.from_fn`; `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy_loop1` — Funs.lean:14683
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.internal_linear_lazy_loop1.body` (14657).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_linear_lazy` — Funs.lean:14699
- Model: none.
- Calls: `aspis_statement.poseidon2.POSEIDON2_WIDTH` (14574); `aspis_statement.state_only_poseidon.extension_from_raw_limbs` (14542); `aspis_statement.state_only_poseidon.extension_limbs` (14560); `aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64` (14527); `aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64` (14462); `aspis_statement.state_only_poseidon.internal_linear_lazy_loop0` (14641); `aspis_statement.state_only_poseidon.internal_linear_lazy_loop1` (14683).
- Externals/interfaces: `core.array.from_fn`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.internal_round` — Funs.lean:14737
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691); `aspis_statement.state_only_poseidon.internal_linear_lazy` (14699); `aspis_statement.state_only_poseidon.pow5` (14727).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS` — Funs.lean:14317
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` — Funs.lean:14256
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` — Funs.lean:14271
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (14256).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` — Funs.lean:14287
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31.call_once` (14271).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` — Funs.lean:14301
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut` (14256); `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQM31` (14287).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.poseidon2.INTERNAL` — Funs.lean:14112
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut` — Funs.lean:14191
- Model: none.
- Calls: `aspis_statement.poseidon2.INTERNAL` (14112).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31.call_once` — Funs.lean:14209
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut` (14191).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31` — Funs.lean:14226
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31.call_once` (14209).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31` — Funs.lean:14240
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut` (14191); `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31` (14226).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut` — Funs.lean:14125
- Model: none.
- Calls: `aspis_statement.poseidon2.INTERNAL` (14112).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31.call_once` — Funs.lean:14144
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut` (14125).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31` — Funs.lean:14161
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31.call_once` (14144).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31` — Funs.lean:14175
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut` (14125); `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31` (14161).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.interpolated_internal_pair` — Funs.lean:14752
- Model: none.
- Calls: `aspis_core.field.qm31_m31_dot` (2528); `aspis_statement.state_only_poseidon.internal_round` (14737); `aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS` (14317); `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (14301); `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31` (14240); `aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31` (14175).
- Externals/interfaces: `core.array.Array.map`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_m31_constants_loop.body` — Funs.lean:16174
- Model: none.
- Calls: `aspis_core.field.M31.add` (196); `aspis_statement.state_only_poseidon.pow5` (14727).
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_m31_constants_loop` — Funs.lean:16200
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.full_round_m31_constants_loop.body` (16174).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_m31_constants` — Funs.lean:16216
- Model: none.
- Calls: `aspis_statement.poseidon2.POSEIDON2_WIDTH` (14574); `aspis_statement.state_only_poseidon.external_linear_lazy` (15941); `aspis_statement.state_only_poseidon.full_round_m31_constants_loop` (16200).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop.body` — Funs.lean:16114
- Model: none.
- Calls: `aspis_core.field.M31.add` (196); `aspis_statement.state_only_poseidon.pow5` (14727).
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop` — Funs.lean:16141
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop.body` (16114).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.full_round_m31_constants_packed` — Funs.lean:16158
- Model: none.
- Calls: `aspis_statement.poseidon2.POSEIDON2_WIDTH` (14574); `aspis_statement.state_only_poseidon.external_linear_packed` (15379); `aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop` (16141).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.leading_pair_packed_loop.body` — Funs.lean:16239
- Model: none.
- Calls: `aspis_core.field.QM31.add` (691).
- Externals/interfaces: `core.iter.range.IteratorRange.next`; `core.iter.range.StepUsize`.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.leading_pair_packed_loop` — Funs.lean:16262
- Model: none.
- Calls: `aspis_statement.state_only_poseidon.leading_pair_packed_loop.body` (16239).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.leading_pair_packed` — Funs.lean:16278
- Model: none.
- Calls: `aspis_statement.poseidon2.EXTERNAL_INITIAL` (16050); `aspis_statement.poseidon2.RATE` (16232); `aspis_statement.state_only_poseidon.external_linear_lazy` (15941); `aspis_statement.state_only_poseidon.full_round_m31_constants` (16216); `aspis_statement.state_only_poseidon.full_round_m31_constants_packed` (16158); `aspis_statement.state_only_poseidon.leading_pair_packed_loop` (16262).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected` — Funs.lean:16301
- Model: R0P/Poseidon.lean:778 (poseidonPackedFamily).
- Calls: `P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier` (1601); `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.QM31.add` (691); `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (14097); `aspis_statement.state_only_poseidon.interpolated_full_pair_packed` (16084); `aspis_statement.state_only_poseidon.interpolated_internal_pair` (14752); `aspis_statement.state_only_poseidon.leading_pair_packed` (16278).
- Externals/interfaces: `core.array.Array.map`; `core.array.from_fn`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts` — Funs.lean:22481
- Model: R0P/SemDecision.lean:45 (laneAt; composition fold at terminalValue).
- Calls: `aspis_core.field.PreparedQm31Multiplier.new` (1539); `aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point` (22388); `aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors` (22211); `aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_G_COLUMN` (19242); `aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_H1_COLUMN` (19232); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (16642); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (16577); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (16512); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (16447); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0` (22422); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1` (22463); `aspis_statement.pool_v1.pair_forest_semantic_terminal.copy_variant` (16674); `aspis_statement.pool_v1.pair_forest_semantic_terminal.invalid_withdrawal_amount` (16658); `aspis_statement.pool_v1.pair_forest_semantic_terminal.poseidon_selectors` (19027); `aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim` (16378); `aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_packed` (18942); `aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition` (19169); `aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected` (16301).
- Externals/interfaces: `aspis_core.field.QM31`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.PoolV1PairForestSemanticTerminalErrorV1`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.PoolV1PairForestSemanticTerminalErrorV1.InvalidPublicAmount`; `core.array.from_fn`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call` — Funs.lean:22578
- Model: none.
- Calls: `aspis_core.field.QM31.ONE` (705); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.sub` (665).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop.body` — Funs.lean:22597
- Model: none.
- Calls: `aspis_core.field.QM31.mul` (588); `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call` (22578).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop` — Funs.lean:22624
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop.body` (22597).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value` — Funs.lean:22641
- Model: none.
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call` (22578); `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop` (22624).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts` — Funs.lean:22659
- Model: R0P/SemDecision.lean:74 (terminalValue).
- Calls: `aspis_core.field.QM31.ONE` (705); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.field.QM31.sub` (665); `aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts` (22481); `aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value` (22641).
- Externals/interfaces: `aspis_core.field.QM31`; `aspis_statement.pool_v1.pair_forest_semantic_terminal.PoolV1PairForestSemanticTerminalErrorV1`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31` — Funs.lean:22706
- Model: R0P/SemDecision.lean:74 (terminalValue).
- Calls: `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic` (14009); `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (13937); `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31` (13871); `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error` (13839); `aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts` (22659).
- Externals/interfaces: `core.array.from_fn`; `core.result.Result.map`; `core.result.Result.map_err`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved` — Funs.lean:23681
- Model: R3SemanticRemainingJoins.lean:34 (EquationEndpoint; target).
- Calls: `aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq` (140); `aspis_core.field.QM31.add` (691); `aspis_core.field.QM31.mul` (588); `aspis_core.state_only_hiding.state_only_selected_mask_value` (3373); `aspis_r1_cost_probe.r1_semantic.claims` (23595); `aspis_r1_cost_probe.r1_semantic.semantic_rounds` (23361); `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError` (23145); `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (23112); `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31` (23043); `aspis_r1_cost_probe.r1_wire.Prefix.payload` (22739); `aspis_r1_cost_probe.r1_wire.Prefix.validated_record` (12516); `aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated` (22807); `aspis_r1_cost_probe.r1_wire.SemanticTranscript.impl.state` (12360); `aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k` (22948); `aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31` (22706).
- Externals/interfaces: `aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31`; `aspis_r1_cost_probe.r1_semantic.Verified`; `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.Error.EqualCirclePoints`; `aspis_r1_cost_probe.r1_wire.Error.Terminal`; `core.array.TryFromArrayCopySlice.try_from`; `core.array.from_fn`; `core.cmp.PartialEq.ne.trait_default`; `core.convert.FromSame`; `core.fmt.DebugTryFromSliceError`; `core.marker.CopyU8`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`; `core.result.Result.map_err`; `core.result.Result.unwrap`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.LANES` — Funs.lean:4448
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.POINTS` — Funs.lean:4441
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.CLAIMS` — Funs.lean:4455
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.LANES` (4448); `aspis_r1_cost_probe.r1_wire.POINTS` (4441).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.row_shape` — Funs.lean:4463
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.CLAIMS` (4455); `aspis_r1_cost_probe.r1_wire.LANES` (4448).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.wide_exact.WideExact.BYTE_LEN` — Funs.lean:847
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.wide_exact.WideExact.from_limbs` — Funs.lean:1087
- Model: none.
- Calls: `aspis_core.field.P` (189).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_core.field.wide_exact.WideExact.from_le_bytes` — Funs.lean:1161
- Model: none.
- Calls: `aspis_core.field.wide_exact.WideExact.BYTE_LEN` (847); `aspis_core.field.wide_exact.WideExact.from_limbs` (1087).
- Externals/interfaces: `core.num.U32.from_le_bytes`.
- S1 direct: none in worklist.

### `aspis_core.field.wide_exact.WideExact.impl.c1` — Funs.lean:944
- Model: none.
- Calls: none.
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.validate_record_fields_loop.body` — Funs.lean:13192
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_core.field.wide_exact.WideExact.from_le_bytes` (1161); `aspis_core.field.wide_exact.WideExact.impl.c1` (944).
- Externals/interfaces: `aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31`; `aspis_r1_cost_probe.r1_wire.Error.NonCanonical`; `core.cmp.PartialEq.ne.trait_default`; `core.iter.adapters.enumerate.IteratorEnumerate.next`; `core.iter.traits.iterator.IteratorChunksExact`; `core.result.Result.Err`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.validate_record_fields_loop` — Funs.lean:13228
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.validate_record_fields_loop.body` (13192).
- Externals/interfaces: none.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.validate_record_fields` — Funs.lean:13242
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.validate_record_fields_loop` (13228).
- Externals/interfaces: `core.iter.traits.iterator.Iterator.enumerate.trait_default`; `core.iter.traits.iterator.IteratorChunksExact`; `core.slice.Slice.chunks_exact`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.parse_record` — Funs.lean:13257
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.row_shape` (4463); `aspis_r1_cost_probe.r1_wire.validate_record_fields` (13242).
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.Error.InvalidRow`; `aspis_r1_cost_probe.r1_wire.Error.Length`; `aspis_r1_cost_probe.r1_wire.Error.Tag`; `core.convert.FromSame`; `core.num.U32.from_le_bytes`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`; `core.slice.index.Slice.index`; `core.slice.index.SliceIndexRangeFromUsizeSlice`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.parse_record_at` — Funs.lean:13314
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.parse_record` (13257); `aspis_r1_cost_probe.r1_wire.row_shape` (4463).
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.Error.Length`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.option.Option.unwrap`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`; `core.slice.Slice.get`; `core.slice.index.SliceIndexRangeUsizeSlice`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.Prefix.parse` — Funs.lean:13347
- Model: none.
- Calls: `aspis_r1_cost_probe.r1_wire.parse_record_at` (13314).
- Externals/interfaces: `aspis_r1_cost_probe.r1_wire.Error`; `aspis_r1_cost_probe.r1_wire.Error.Length`; `aspis_r1_cost_probe.r1_wire.Error.TrailingBytes`; `aspis_r1_cost_probe.r1_wire.Prefix`; `core.array.TryFromSharedArraySlice.try_from`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Err`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`; `core.slice.index.Slice.index`; `core.slice.index.SliceIndexRangeToUsizeSlice`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_wire.begin` — Funs.lean:12625
- Model: none.
- Calls: `aspis_core.field.QM31.ZERO` (855); `aspis_r1_cost_probe.r1_wire.Prefix.validated_record` (12516); `aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated` (12590).
- Externals/interfaces: `aspis_core.state_only_prefix.r0.Challenges`; `aspis_r1_cost_probe.r1_wire.Error`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`; `core.result.Result.Ok`.
- S1 direct: none in worklist.

### `aspis_r1_cost_probe.r1_semantic.verify_unobserved` — Funs.lean:25131
- Model: R3SemanticRemainingJoins.lean:34 (EquationEndpoint; target, not implementation).
- Calls: `aspis_r1_cost_probe.r1_semantic.public_transcript` (25100); `aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved` (23681); `aspis_r1_cost_probe.r1_wire.Prefix.parse` (13347); `aspis_r1_cost_probe.r1_wire.begin` (12625).
- Externals/interfaces: `aspis_r1_cost_probe.r1_semantic.Verified`; `aspis_r1_cost_probe.r1_wire.Error`; `core.convert.FromSame`; `core.ops.control_flow.ControlFlow.Break`; `core.ops.control_flow.ControlFlow.Continue`; `core.result.Result.Insts.CoreOpsTry.branch`; `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual`.
- S1 direct: none in worklist.

## Next deliverables and limits

Named other-lane facts, if needed in future compositions, must use P0ABSFact_*, P0DIGFact_*, P1ACCFact_*, P1PARSEFact_*, P1GEOMFact_* or P1MERKLEFact_* and state the exact pointwise value equality for every H. None is introduced as an axiom or bundled closure premise here. No proof, compile or full replay is claimed by this inventory.

Status: target not yet established.
