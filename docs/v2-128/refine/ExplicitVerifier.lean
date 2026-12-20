import ExplicitSampler

namespace V2.Refine.Explicit
open Aeneas Aeneas.Std AspisV2 Result ControlFlow Error
noncomputable section
set_option maxRecDepth 4096

set_option maxHeartbeats 1500000 in
def PreparedF5W24_from_proof_with_slices

  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (slices : Option aspis_r1_cost_probe.f5w24_verify.CanonicalPublicSlices)
  (proof : Slice Std.U8) (hash : SolanaDigest)
  (g : Array aspis_core.field.decic.Decic 30#usize) :
  Program ((core.result.Result aspis_r1_cost_probe.f5w24_verify.PreparedF5W24
    aspis_r1_cost_probe.verifier.Error) × (Array aspis_core.field.decic.Decic
    30#usize))
  := do
  let i ← aspis_r1_cost_probe.f5w24_format.OFF_SEMANTIC
  let i1 ← aspis_r1_cost_probe.f5w24_format.SEMANTIC_PREFIX_BYTES
  let i2 ← lift (Std.Usize.wrapping_add i i1)
  let sem_prefix ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) proof { start := i, «end» := i2 }
  let r ←
    read_state_f5_with_slices
       «public» slices sem_prefix hash
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (point, values, state) := val
    let i3 ←
      lift (Std.Usize.wrapping_mul 4#usize
        aspis_r1_cost_probe.f5w24_format.COLS)
    let i4 ←
      lift (Std.Usize.wrapping_mul i3 aspis_r1_cost_probe.f5w24_format.F_BYTES)
    let r27_len ← lift (Std.Usize.wrapping_add 5#usize i4)
    let i5 ← lift (Std.Usize.wrapping_sub i1 r27_len)
    let r27 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sem_prefix
        { start := i5 }
    let o ←
      sample_ood_f_simul
         state r27 hash
    match o with
    | none =>
      pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Semantic,
        g)
    | some v =>
      let (z, state1) := v
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) sem_prefix
          { «end» := 32#usize }
      let r1 ←
        core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s
      let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r1
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) sem_prefix
          { start := 57#usize, «end» := 89#usize }
      let r2 ←
        core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8
          s1
      let a1 ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r2
      let i6 ← aspis_r1_cost_probe.f5w24_format.OFF_OOD
      let i7 ← aspis_r1_cost_probe.f5w24_format.OFF_INACTIVE
      let ood_bytes ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
          { start := i6, «end» := i7 }
      let i8 ← aspis_r1_cost_probe.f5w24_format.OFF_ROUND0
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
          { start := i7, «end» := i8 }
      let o1 ← aspis_core.field.decic.Decic.from_le_bytes s2
      match o1 with
      | none =>
        pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Parse, g)
      | some v1 =>
        let i9 ← aspis_r1_cost_probe.f5w24_format.OFF_FOLDED_ROOT
        let round0 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
            { start := i8, «end» := i9 }
        let i10 ← aspis_r1_cost_probe.f5w24_format.OFF_FINAL
        let folded_and_r1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
            { start := i9, «end» := i10 }
        let i11 ← aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS
        let final_message ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
            { start := i10, «end» := i11 }
        let t ←
          TranscriptF5_new
             hash state1
            aspis_r1_cost_probe.transport.Variant.S2
        let (g1, t1) ←
          TranscriptF5_sample_affine_g
             t 30#u8 ood_bytes
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
            { start := i7, «end» := i8 }
        let (kappa, t2) ←
          TranscriptF5_scalar_f
             t1 31#u8 s3 false
        let (alpha0, t3) ←
          TranscriptF5_scalar_g
             t2 32#u8 round0 false
        let (alpha1, t4) ←
          TranscriptF5_scalar_g
             t3 33#u8 folded_and_r1 false
        let (r3, t5) ←
          TranscriptF5_queries
             t4 34#u8 final_message
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let (rho, t6) ←
            TranscriptF5_scalar_f
               t5 35#u8 s4 false
          let s5 := alloc.vec.Vec.deref values
          let claim ←
            aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted
              g1 s5 ood_bytes v1 kappa
          pure (core.result.Result.Ok
            {
              roots := (Array.make 2#usize [ a, a1 ]),
              kappa,
              alpha := (Array.make 2#usize [ alpha0, alpha1 ]),
              rho,
              queries := val1,
              point_alpha := point,
              z,
              claim,
              state := t6.state
            }, g1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              aspis_r1_cost_probe.f5w24_verify.PreparedF5W24
              (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
              residual
          pure (r4, g1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        aspis_r1_cost_probe.f5w24_verify.PreparedF5W24 (core.convert.FromSame
        aspis_r1_cost_probe.verifier.Error) residual
    pure (r1, g)

theorem exact_PreparedF5W24_from_proof_with_slices : ∀ «public» slices proof hash g,
    PreparedF5W24_from_proof_with_slices «public» slices proof hash g = Code.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices «public» slices proof hash g := by
  intro «public» slices proof hash g
  rfl

#print axioms exact_PreparedF5W24_from_proof_with_slices

def verify_unobserved_with_slices

  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (slices : Option aspis_r1_cost_probe.f5w24_verify.CanonicalPublicSlices)
  (proof : Slice Std.U8) (hash : SolanaDigest) :
  Program (core.result.Result Unit aspis_r1_cost_probe.verifier.Error)
  := do
  let r ← aspis_r1_cost_probe.f5w24_format.parse_shape_f5 proof
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← aspis_r1_cost_probe.f5w24_format.canonical_scan_f5 proof
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let g := Array.repeat 30#usize aspis_core.field.decic.Decic.ZERO
      let (r2, g1) ←
        PreparedF5W24_from_proof_with_slices
           «public» slices proof hash g
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i ← aspis_r1_cost_probe.f5w24_format.OFF_GEOMETRY
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) proof
            { start := i }
        let r3 ←
          aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5 val.queries s
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let w ← aspis_r1_cost_probe.f5w24_weights.powers_f 21#usize val.rho
          let i1 ← aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS
          let i2 ← aspis_r1_cost_probe.f5w24_format.OFF_NODES
          let openings ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
              { start := i1, «end» := i2 }
          let r4 ← aspis_r1_cost_probe.f5w24_one_tx.projected_f5 w val1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let r5 ←
              aspis_r1_cost_probe.f5w24_one_tx.joint_base_g openings g1
                val2.circle
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let s1 := alloc.vec.Vec.deref val2.line
              let (lhs1, rhs1, rhs2) ←
                aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g openings
                  val.queries val1 w s1 val.alpha val3
              let b ←
                core.cmp.PartialEq.ne.trait_default
                  aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic lhs1
                  rhs1
              if b
              then
                pure (core.result.Result.Err
                  aspis_r1_cost_probe.verifier.Error.Query)
              else
                let i3 ← aspis_r1_cost_probe.f5w24_format.OFF_ROUND0
                let i4 ← aspis_r1_cost_probe.f5w24_format.OFF_FOLDED_ROOT
                let s2 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
                    { start := i3, «end» := i4 }
                let d ← Array.index_usize val.alpha 0#usize
                let r6 ←
                  aspis_r1_cost_probe.f5w24_one_tx.finish_relation_round_g s2 d
                    val.claim
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  let i5 ← aspis_r1_cost_probe.f5w24_format.OFF_ROUND1
                  let i6 ← aspis_r1_cost_probe.f5w24_format.OFF_FINAL
                  let s3 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
                      { start := i5, «end» := i6 }
                  let d1 ← Array.index_usize val.alpha 1#usize
                  let r7 ←
                    aspis_r1_cost_probe.f5w24_one_tx.finish_relation_round_g s3
                      d1 val4
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue val5 =>
                    let s4 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                        proof { start := i6, «end» := i1 }
                    let i7 ← aspis_r1_cost_probe.f5w24_format.OFF_CERTIFICATE
                    let i8 ←
                      aspis_r1_cost_probe.f5w24_format.CERTIFICATE_BYTES
                    let i9 ← lift (Std.Usize.wrapping_add i7 i8)
                    let s5 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                        proof { start := i7, «end» := i9 }
                    let r8 ←
                      final_sumcheck_checks_f5
                         val s4 val5 rhs2 val1 s5
                        hash w
                    let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                    match cf8 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let s6 ←
                        core.slice.index.Slice.index
                          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                          proof { start := i4, «end» := i5 }
                      let r9 ←
                        core.array.TryFromArrayCopySlice.try_from 32#usize
                          core.marker.CopyU8 s6
                      let folded_root ←
                        core.result.Result.unwrap
                          core.fmt.DebugTryFromSliceError r9
                      merged_merkle_f5
                         proof val folded_root hash
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        Unit (core.convert.FromSame
                        aspis_r1_cost_probe.verifier.Error) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      Unit (core.convert.FromSame
                      aspis_r1_cost_probe.verifier.Error) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame
                    aspis_r1_cost_probe.verifier.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual

theorem exact_verify_unobserved_with_slices : ∀ «public» slices proof hash,
    verify_unobserved_with_slices «public» slices proof hash = Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices «public» slices proof hash := by
  intro «public» slices proof hash
  rfl

#print axioms exact_verify_unobserved_with_slices

end
end V2.Refine.Explicit
