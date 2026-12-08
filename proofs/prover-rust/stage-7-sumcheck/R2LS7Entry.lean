import R2LS57ModelDef
import R2LS57Stage7Values

/-!
# Stage 6 → Stage 7 Value-Level Entry Interface (`R2LS7Entry`)

Defines the single handoff structure `Stage7Entry` from Stage 6 (`gm-r2ls57`) to Stage 7
(`gm-r2ls7`), right after the accepted semantic rows `0..14` in `host_semantic.build_with_material`
(`buildHelperSumcheck` / `buildHelperSumcheckProgram` immediately after `semanticScalarStep` at
row `14#u8`).

Every field of `Stage7Entry` is a fact ONLY about:
- the concrete values that Stages 5 and 6 returned at the Stage 6 → Stage 7 boundary
  (`c`, `eta`, `bytes15`, `backend2`, `tr15`, `columns`, `dc`, `initial_claim`, `val`, `val10`,
  and the C1/C2 commitments and trees inside `backend2`); and
- the model's Stage 5–6 run (`treeCode`, `semanticCode`, `call3`) given BY DEFINITION from
  `R2LS57ModelDef` (`s57EncodeC2`, `s57MaskSum`, `s57ColumnsModel`).

No field quantifies over all `enc`, over all `alpha`, or over any value not computed by Stages 5–6.
No field contains an oracle read equality, Stage 7 outcome, `NoActivePole`, or continuation program
equation. Each field documents the exact Stage 5/6 theorem or emitted step that delivers it.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.S7

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.ConsumerBridge
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.X8
open PTOP.R2L.S57

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited (Array aspis_core.field.wide_exact.WideExact 1024#usize) :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩

/-! ## 1. Emitted Continuation of `build_with_material` Directly After Row 14 -/

/-- Exact prefix `Challenges` record constructed in `host_semantic.build_with_helper_mode`
(`R2LEffectsGmBuildSemantic.buildHelperSumcheck`) from the 15 squeezed challenges of rows `0..14`. -/
def mkPrefixChallenges
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta :
      aspis_core.field.QM31) : aspis_core.state_only_prefix.r0.Challenges :=
  { lambda := val4
    chi := val6
    theta := val12
    zc := Array.make 10#usize
      [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32]
    mu := val34
    eta := eta }

/-- Exact `Result`-monad continuation of `host_semantic.build_with_material` directly after the
accepted semantic rows `0..14` (`R2LEffectsGmBuildSemantic.buildHelperSumcheck` lines 581–598):
calls `host_sumcheck.prove_sumcheck_folded` at `realComposeInst` and, on `.Ok val38`, runs
`buildHelperTail` (rows 25–26, circle points `z0` and `z1`, equal-circle-points check, and
`BuiltSemantics` assembly). -/
def stage7EmittedCont
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (backend2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (tr15 : r1_wire.SemanticTranscript Hash)
    (bytes15 : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31) :
    Result ((core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash) := do
  let c := mkPrefixChallenges val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28
    val30 val32 val34 eta
  let (r25, val37, bytes16) ←
    host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst
      tr15 bytes15 initial_claim columns (pub, c, eta, dc)
  let cf22 ← core.result.Result.Insts.CoreOpsTry.branch r25
  match cf22 with
  | core.ops.control_flow.ControlFlow.Continue val38 =>
    buildHelperTail columns .S2 backend2
      val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
      val val10 val37 bytes16 val38
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r26 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
    ok (r26, backend2)

/-- Exact CPS `Program` continuation of `buildWithMaterialProgram` directly after row 14
(`R2LEffectsGmBuildSemantic.buildHelperSumcheckProgram` lines 641–656). -/
def stage7ContProgram {A : Type}
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (backend2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (tr15 : r1_wire.SemanticTranscript Hash)
    (bytes15 : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31)
    (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  let c := mkPrefixChallenges val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28
    val30 val32 val34 eta
  proveSumcheckProgram realComposeInst tr15 bytes15 initial_claim columns (pub, c, eta, dc)
    fun p =>
      match p.1 with
      | .Err e => next (.Err e, backend2)
      | .Ok val38 =>
        buildHelperTailProgram columns .S2 backend2
          val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
          val val10 p.2.1 p.2.2 val38 next

/-! ## 2. Stage 6 → Stage 7 Entry Structure (`Stage7Entry`) -/

/-- Exact value handoff from Stage 6 (`gm-r2ls57`) to Stage 7 (`gm-r2ls7`) when the semantic
prefix (`rows 0..14`) succeeds.

All model quantities (`x`, `d1`, `tree1`, `semStart`, `semRun`, `jcall`) are defined BY DEFINITION
from `(payment, compiled, ready, pad, prior, H_call, n_pre, helper, H)` via `treeCode`,
`semanticCode`, `call3`, `s57EncodeC2`, `s57MaskSum`, and `s57ColumnsModel` (`R2LS57ModelDef`).
Every field states a pure value property of the concrete objects returned by Stages 5 and 6 in
THIS run, naming the Stage 5/6 theorem or emitted step that delivers it. -/
structure Stage7Entry
    (H : Hash)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (c1_salts c2_salts : host_commitment.PrivateSalts)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (a : Nat) (c0 : Coins) (store0 : Store) (hist0 : History)
    (ready : Ready) (pad : Semantic.Padding)
    (prior : List EEvent) (H_call : Hash) (n_pre : Nat) (helper : Semantic.Helper)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (eta : aspis_core.field.QM31)
    (bytes15 : alloc.vec.Vec U8)
    (backend2 : prover.Backend Hash)
    (tr15 : r1_wire.SemanticTranscript Hash)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (initial_claim : aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (semSucc : Semantic.Success) : Prop where
  /-- [Stage 6 accepted exit: `CausalSemanticCode3.semanticCode_eval` +
  `R2LS57Stage6Accepted.stage6_accepted_full_eq`]
  The model's `semanticCode` run (defined by definition from `(x, ready, pad, H)`) succeeds
  with `semSucc`. -/
  sem_accepted :
    let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let d1 := PVSim.PreludeJoin.input a ready
    let tree1 := (eval H (treeCode x d1 18)).2
    let semStart := lastState3 tree1
    let semRun := (eval H (semanticCode x a c0 store0 ready semStart prior
        helper (Semantic.applyPadding pad)
        (s57EncodeC2 domain messages0 g_arr)
        (s57MaskSum noised_c1 mask_only d_arr g_arr))).2
    semRun.outcome = .success semSucc
  /-- [Stage 5 C1 tree event shape: `prior_no_semantic_of_tree1_plain` /
  `prior_no_semantic_of_prelude_tree1` proved below from `PModel.events_exact`]
  Prior events before Stage 6 contain no `.semantic` query. -/
  prior_no_semantic :
    ∀ s, .structured s ∈ prior → ∀ st0 r tag p v a1 a2 a3,
      restore n_pre s ≠ .ordinary (.query (.semantic st0 r tag p) v a1 a2 a3)
  /-- [Stage 6 rows `0..14` scalar squeezes: `R2LS57Stage6Accepted.stage6_accepted_full_eq` +
  `R2LS57Sampler.qm31_sample_val_eq_model` + `R2LS57ModelDef.q4ToQM31_of_qm31EqQ4`]
  The emitted `Challenges` struct `c` and row-14 scalar `eta` equal `q4ToQM31` of the model's
  squeezed challenges in `semSucc` (`lambda`, `chi`, `later[0..12]`). -/
  challenges_eq :
    c.lambda = q4ToQM31 semSucc.lambda ∧
    c.chi = q4ToQM31 semSucc.chi ∧
    c.theta = q4ToQM31 (semSucc.later.getD 0 Semantic.zero) ∧
    c.zc.val = ((List.range 10).map fun i => q4ToQM31 (semSucc.later.getD (i + 1) Semantic.zero)) ∧
    c.mu = q4ToQM31 (semSucc.later.getD 11 Semantic.zero) ∧
    c.eta = eta ∧
    eta = q4ToQM31 (semSucc.later.getD 12 Semantic.zero)
  /-- [Stage 6 row-14 transcript exit: `R2LS57Stage6Accepted.stage6_accepted_full_eq` (`tr15`)]
  After row 14, the emitted `SemanticTranscript` has `state = sourceState semSucc.state`,
  `hash = H`, and `next_row = 15#u8`. -/
  tr15_eq :
    tr15 = { state := sourceState semSucc.state, hash := H, next_row := 15#u8 }
  /-- [Stage 5 `R2LS57Stage5Exec.stage5_exec_forward` (`bytes0`) +
  Stage 6 `R2LS57Stage6Accepted.stage6_accepted_full_eq` (`bytes15`)]
  After row 14, `bytes15` equals `bytes c1Root` followed by the `framed4` records of rows `0..14`. -/
  bytes15_eq :
    let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let d1 := PVSim.PreludeJoin.input a ready
    let tree1 := (eval H (treeCode x d1 18)).2
    let semStart := lastState3 tree1
    let semRun := (eval H (semanticCode x a c0 store0 ready semStart prior
        helper (Semantic.applyPadding pad)
        (s57EncodeC2 domain messages0 g_arr)
        (s57MaskSum noised_c1 mask_only d_arr g_arr))).2
    let jcall := call3 x hist0 H_call n_pre semRun
    let c1Root := rootData8 jcall.privateRun.events .C1
    let c2Root := rootData8 jcall.privateRun.events .C2
    let maskSum := s57MaskSum noised_c1 mask_only d_arr g_arr (restrictReady ready) semSucc.helper
    bytes15.val.map sourceByte =
      bytes c1Root ++
      framed4 0 [] ++ framed4 0 [] ++
      ((List.range 13).flatMap fun i =>
        framed4 (semanticRowTag (2 + i)) (Semantic.payloads c2Root maskSum (2 + i)).2)
  /-- [Stage 5 `R2LS57Stage5Exec.stage5_exec_forward` (`val`) +
  Stage 6 `R2LS57Stage6Accepted.stage6_accepted_full_eq` & `commitment_root_of_level18` (`val10`)]
  The 32-byte root arrays `val` and `val10` equal `sourceState` of the C1 and C2 Merkle roots in
  `jcall.privateRun.events`, and the C2 root equals `semSucc.c2`. -/
  roots_eq :
    let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let d1 := PVSim.PreludeJoin.input a ready
    let tree1 := (eval H (treeCode x d1 18)).2
    let semStart := lastState3 tree1
    let semRun := (eval H (semanticCode x a c0 store0 ready semStart prior
        helper (Semantic.applyPadding pad)
        (s57EncodeC2 domain messages0 g_arr)
        (s57MaskSum noised_c1 mask_only d_arr g_arr))).2
    let jcall := call3 x hist0 H_call n_pre semRun
    val = sourceState (rootData8 jcall.privateRun.events .C1) ∧
    val10 = sourceState (rootData8 jcall.privateRun.events .C2) ∧
    rootData8 jcall.privateRun.events .C2 = semSucc.c2
  /-- [Stage 5 `R2LS57Stage5Exec.build_with_material_from_fn_total` (`c1`) +
  Stage 6 helper/padding steps (`R2LS57Stage6Total.closure_1_call_once_total`,
  `R2LS57Stage6Total.apply_h1_padding_mask_total_and_eq`, `TryFromSharedArraySlice.try_from`) +
  Stage 6 `buildHelperSumcheck` step `host_semantic.semantic_columns`
  (`R2LS57Columns.stage5_columns_all_29_eq`)]
  The concrete Stage 5/6 column arrays (`c1`, `hv`, `s4`, `s6`, `h1`, `columns`) returned by this
  run satisfy their emitted call equations, canonicality of `h1`, and `qm31ListToQ4 h1.val = semSucc.helper`. -/
  columns_built :
    ∃ (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
      (hv : alloc.vec.Vec aspis_core.field.QM31)
      (s4 s6 : Slice aspis_core.field.QM31)
      (h1 : Array aspis_core.field.QM31 1024#usize),
      core.array.from_fn 26#usize
        (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
          oracleDigest realBackendCommitments)
        (noised_c1, mask_only) = ok c1 ∧
      aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
        compiled.trace compiled.public_statement.live_snapshot.next_pair_index
        c.lambda c.chi = ok (.Ok hv) ∧
      s4.val = hv.val ∧
      aspis_prover.state_only_hiding.apply_pool_v1_pair_forest_h1_padding_mask_v1
        s4 (Array.to_slice h1_pad_arr) = ok (.Ok (), s6) ∧
      h1.val = s6.val ∧
      (∀ r, r < 1024 → PVQM31.CanonQM31 h1.val[r]!) ∧
      qm31ListToQ4 h1.val = semSucc.helper ∧
      host_semantic.semantic_columns c1 h1 g_arr d_arr = ok columns
  /-- [Stage 6 `buildHelperSumcheck` step `transport.Variant.coefficients`:
  `R2LS57EncodeCore.variant_s2_coefficients_canon`]
  The `.S2` coefficient array `dc` equals `Variant.coefficients .S2 d_arr`. -/
  dc_eq :
    transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy .S2 d_arr = ok dc
  /-- [Stage 6 `buildHelperSumcheck` `mask_sum` steps (`R2LEffectsGmBuildSemantic.lean:573-579`)]
  `initial_claim` (`mask_sum2`) is returned by `rows_mask_sum columns` plus `512 * side_fold dc 0`
  plus `512 * side_fold dc 1` immediately before row 14. -/
  initial_claim_eq :
    ∃ (total q0 q1 s1 q2 q3 : aspis_core.field.QM31),
      host_semantic.rows_mask_sum columns = ok total ∧
      host_semantic.side_fold dc 0#usize = ok q0 ∧
      aspis_core.field.QM31.mul_m31 q0 512#u32 = ok q1 ∧
      aspis_core.field.QM31.add total q1 = ok s1 ∧
      host_semantic.side_fold dc 1#usize = ok q2 ∧
      aspis_core.field.QM31.mul_m31 q2 512#u32 = ok q3 ∧
      aspis_core.field.QM31.add s1 q3 = ok initial_claim
  /-- [Stage 5 `R2LS57Stage5Exec.stage5_exec_forward` + Stage 6 `backendCommitC2Program`]
  `backend2` preserves `domain`. -/
  backend2_domain :
    backend2.domain = domain
  /-- [Stage 5 `R2LS57Stage5Exec.stage5_exec_forward` (lanes `0..25, 28`) +
  Stage 6 `R2LS57WriteCols.write_c2_columns_total` (lanes `26, 27`) +
  `R2LS57ModelDef.{wideExact_from_m31_eq_e5, wideExact_from_qm31_eq_e5}`]
  `backend2.messages` has 29 lanes matching `s57ColumnsModel` pointwise on all `1024` rows. -/
  backend2_messages :
    backend2.messages.val.length = 29 ∧
    ∀ (l : Fin 29) (j : Fin 1024),
      wideExactEqE5 ((backend2.messages.val[l.val]!).val[j.val]!)
        (s57ColumnsModel noised_c1 mask_only d_arr g_arr semSucc.helper l j)
  /-- [Stage 5 `R2LS57Stage5Exec.stage5_exec_forward` +
  `R2LS57TreeValues.commitment_values_match_of_all_levels` + Stage 6 `backendCommitC2Program`]
  `backend2.c1` holds the C1 commitment matching `jcall.privateRun.events` on all 19 tree levels. -/
  c1_values :
    let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let d1 := PVSim.PreludeJoin.input a ready
    let tree1 := (eval H (treeCode x d1 18)).2
    let semStart := lastState3 tree1
    let semRun := (eval H (semanticCode x a c0 store0 ready semStart prior
        helper (Semantic.applyPadding pad)
        (s57EncodeC2 domain messages0 g_arr)
        (s57MaskSum noised_c1 mask_only d_arr g_arr))).2
    let jcall := call3 x hist0 H_call n_pre semRun
    ∃ cc1, backend2.c1 = some cc1 ∧
      CommitmentValuesMatch cc1 jcall.privateRun.events .C1 c1Lanes
  /-- [Stage 6 `backendCommitC2Program` + `R2LS57Stage6Accepted.stage6_accepted_full_eq` (`tree2`) +
  `R2LS57TreeValues.commitment_values_match_of_all_levels`]
  `backend2.c2` holds the C2 commitment and all-19-levels C2 Merkle tree matching
  `jcall.privateRun.events`. -/
  c2_values :
    let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let d1 := PVSim.PreludeJoin.input a ready
    let tree1 := (eval H (treeCode x d1 18)).2
    let semStart := lastState3 tree1
    let semRun := (eval H (semanticCode x a c0 store0 ready semStart prior
        helper (Semantic.applyPadding pad)
        (s57EncodeC2 domain messages0 g_arr)
        (s57MaskSum noised_c1 mask_only d_arr g_arr))).2
    let jcall := call3 x hist0 H_call n_pre semRun
    ∃ cc2, backend2.c2 = some cc2 ∧
      CommitmentValuesMatch cc2 jcall.privateRun.events .C2 c2Lanes

/-! ## 3. Ready-to-Use Dischargers for `Stage7Entry.prior_no_semantic` -/

private theorem restore_eq_semantic_iff (n : Nat) (s : SEvent)
    (st0 : State) (r : Nat) (tag : Fin 256) (p : Bytes) (v : State) (a1 a2 : Bool)
    (a3 : State × List Bytes) :
    restore n s = .ordinary (.query (.semantic st0 r tag p) v a1 a2 a3) ↔
      s = .ordinary (.query (.semantic st0 r tag p) v a1 a2 a3) := by
  cases s <;> simp [restore]

/-- No structured event emitted by `treeCode x d height` is a `.semantic` query. -/
theorem treeCode_events_ne_semantic (x : Public) (H : Hash) (d : PModel.Input) (height : Nat) :
    ∀ s ∈ (eval H (treeCode x d height)).2.events,
      ∀ st0 r tag p v a1 a2 a3,
        s ≠ .ordinary (.query (.semantic st0 r tag p) v a1 a2 a3) := by
  intro s hs st0 r tag p v a1 a2 a3
  rw [treeCode_eval, PModel.events_exact] at hs
  rcases List.mem_append.mp hs with hclosed | htail
  · unfold PModel.closed at hclosed
    rcases List.mem_append.mp hclosed with hleaf | hnodes
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hleaf
      simp [PModel.leafEvent]
    · obtain ⟨l, _, hnode⟩ := List.mem_flatMap.mp hnodes
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hnode
      simp [PModel.nodeEvent]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
    rcases htail with rfl | rfl <;> simp

/-- No structured event emitted by `treeCode x d height` becomes a `.semantic` query under any
`restore n_pre` offset. -/
theorem treeCode_events_no_semantic (x : Public) (H : Hash) (d : PModel.Input)
    (height n_pre : Nat) :
    ∀ s ∈ (eval H (treeCode x d height)).2.events,
      ∀ st0 r tag p v a1 a2 a3,
        restore n_pre s ≠ .ordinary (.query (.semantic st0 r tag p) v a1 a2 a3) := by
  intro s hs st0 r tag p v a1 a2 a3
  rw [ne_eq, restore_eq_semantic_iff]
  exact treeCode_events_ne_semantic x H d height s hs st0 r tag p v a1 a2 a3

/-- Discharges `Stage7Entry.prior_no_semantic` when
`prior = (eval H (treeCode x d1 height)).2.events.map EEvent.structured` and `n_pre = 0`
(at `height = 18`, the `R2LS57StatementCheck` shape; `height` kept symbolic to avoid kernel
reduction of `2^18`). -/
theorem prior_no_semantic_of_tree1_plain (x : Public) (H : Hash) (d1 : PModel.Input)
    (height : Nat) :
    ∀ s, .structured s ∈ (eval H (treeCode x d1 height)).2.events.map EEvent.structured →
      ∀ st0 r tag p v a1 a2 a3,
        restore 0 s ≠ .ordinary (.query (.semantic st0 r tag p) v a1 a2 a3) := by
  intro s hs
  obtain ⟨s', hs', heq⟩ := List.mem_map.mp hs
  injection heq with hss
  subst hss
  exact treeCode_events_no_semantic x H d1 height 0 s' hs'

/-- Discharges `Stage7Entry.prior_no_semantic` when
`prior = pre.map EEvent.read ++ (eval H (treeCode x d1 height)).2.events.map (fun e => .structured (relocate pre.length e))`
and `n_pre = pre.length` (at `height = 18`, the `honestCode3` shape; `height` kept symbolic). -/
theorem prior_no_semantic_of_prelude_tree1 (x : Public) (H : Hash) (d1 : PModel.Input)
    (height : Nat) (pre : List ExtraFrame) :
    let prior := pre.map EEvent.read ++
      (eval H (treeCode x d1 height)).2.events.map (fun e => .structured (relocate pre.length e))
    ∀ s, .structured s ∈ prior →
      ∀ st0 r tag p v a1 a2 a3,
        restore pre.length s ≠ .ordinary (.query (.semantic st0 r tag p) v a1 a2 a3) := by
  intro prior s hs
  rcases List.mem_append.mp hs with hread | htree
  · obtain ⟨av, _, habs⟩ := List.mem_map.mp hread
    cases habs
  · obtain ⟨s', hs', heq⟩ := List.mem_map.mp htree
    injection heq with hss
    subst hss
    rw [restore_relocate]
    exact treeCode_events_ne_semantic x H d1 height s' hs'

#print axioms treeCode_events_ne_semantic
#print axioms treeCode_events_no_semantic
#print axioms prior_no_semantic_of_tree1_plain
#print axioms prior_no_semantic_of_prelude_tree1

end PTOP.R2L.S7
end
