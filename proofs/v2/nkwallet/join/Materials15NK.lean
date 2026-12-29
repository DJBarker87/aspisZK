import nkwallet.join.Writes13NK
open Aeneas Aeneas.Std Result ControlFlow Error
open AspisV2Prover
noncomputable section
namespace AspisV2ProverPin8
set_option linter.unusedVariables false
set_option linter.style.whitespace false
open alloc.vec
abbrev Materials15 := Vec U8 × Vec U8 × Vec U8
def materials15
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (prefix_with_nodes : Slice Std.U8) (hash : H) :
  Result (core.result.Result Materials15 verifier.Error)
  := do
  let i := Slice.len prefix_with_nodes
  let i1 ← f5w24_format.OFF_CERTIFICATE
  if i != i1
  then ok (core.result.Result.Err verifier.Error.Parse)
  else
    let g := Array.repeat 30#usize aspis_core.field.decic.Decic.ZERO
    let i2 ← f5w24_format.PROOF_BYTES
    let buf := alloc.vec.Vec.with_capacity Std.U8 i2
    let buf1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buf prefix_with_nodes
    let buf2 ← alloc.vec.Vec.resize core.clone.CloneU8 buf1 i2 0#u8
    let s := alloc.vec.Vec.deref buf2
    let (r, g1) ←
      f5w24_verify.PreparedF5W24.from_proof aspis_coredigestDigest32Inst
        «public» s hash g
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ← f5w24_one_tx.compute_geometry_hints_f5 val.queries
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s1 := alloc.vec.Vec.deref val1
        let r2 ← f5w24_one_tx.checked_geometry_f5 val.queries s1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let w ← f5w24_weights.powers_f 21#usize val.rho
          let i3 ← f5w24_format.OFF_OPENINGS
          let i4 ← f5w24_format.OFF_NODES
          let openings ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U8) buf2 { start := i3, «end» := i4 }
          let r3 ← f5w24_one_tx.projected_f5 w val2
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let r4 ← f5w24_one_tx.joint_base_g openings g1 val3.circle
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let s2 := alloc.vec.Vec.deref val3.line
              let (lhs1, rhs1, rhs2) ←
                f5w24_one_tx.line_sums_and_cubic_g openings val.queries val2 w
                  s2 val.alpha val4
              let b ←
                core.cmp.PartialEq.ne.trait_default
                  aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic lhs1
                  rhs1
              if b
              then ok (core.result.Result.Err verifier.Error.Query)
              else
                let i5 ← f5w24_format.OFF_ROUND0
                let i6 ← f5w24_format.OFF_FOLDED_ROOT
                let s3 ←
                  alloc.vec.Vec.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) buf2
                    { start := i5, «end» := i6 }
                let d ← Array.index_usize val.alpha 0#usize
                let r5 ← f5w24_one_tx.finish_relation_round_g s3 d val.claim
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  let i7 ← f5w24_format.OFF_ROUND1
                  let i8 ← f5w24_format.OFF_FINAL
                  let s4 ←
                    alloc.vec.Vec.index
                      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) buf2
                      { start := i7, «end» := i8 }
                  let d1 ← Array.index_usize val.alpha 1#usize
                  let r6 ← f5w24_one_tx.finish_relation_round_g s4 d1 val5
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue val6 =>
                    let r7 ←
                      f5w24_weights.PointWeightsF5W24.new val.point_alpha val.z
                    let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                    match cf7 with
                    | core.ops.control_flow.ControlFlow.Continue val7 =>
                      let kp ← f5w24_weights.powers_f 8#usize val.kappa
                      let final_msg ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                          buf2 { start := i8, «end» := i3 }
                      let f :=
                        alloc.vec.Vec.with_capacity
                          aspis_core.field.decic.Decic 64#usize
                      let f1 ←
                        f5w24_one_tx.build_certificate_and_hints_f5_loop0
                          { start := 0#usize, «end» := 64#usize } final_msg f
                      let relation :=
                        alloc.vec.Vec.with_capacity
                          aspis_core.field.decic.Decic 64#usize
                      let relation1 ←
                        f5w24_one_tx.build_certificate_and_hints_f5_loop1
                          { start := 0#usize, «end» := 64#usize } val.alpha
                          val7 kp relation
                      let query ←
                        alloc.vec.from_elem
                          aspis_core.field.quintic.Quintic.Insts.CoreCloneClone
                          aspis_core.field.quintic.Quintic.ZERO 64#usize
                      let query1 ←
                        f5w24_one_tx.build_certificate_and_hints_f5_loop2
                          { start := 0#usize, «end» := f5w24_format.QUERIES }
                          val2 w query
                      let t ←
                        f5w24_verify.TranscriptF5.resume
                          aspis_coredigestDigest32Inst hash val.state
                      let a ← f5w24_one_tx.claims_bytes_g val6 rhs2
                      let s5 ← lift (Array.to_slice a)
                      let (lambda, t1) ←
                        f5w24_verify.TranscriptF5.scalar_f
                          aspis_coredigestDigest32Inst t
                          f5w24_one_tx.ROW_CLAIMS s5 false
                      let u :=
                        alloc.vec.Vec.with_capacity
                          aspis_core.field.decic.Decic 64#usize
                      let u1 ←
                        f5w24_one_tx.build_certificate_and_hints_f5_loop3
                          { start := 0#usize, «end» := 64#usize } relation1
                          query1 lambda u
                      let i9 ← lift (Std.U32.wrapping_shl 1#u32 30#u32)
                      let i10 ← f5w24_format.CERTIFICATE_BYTES
                      let cert := alloc.vec.Vec.with_capacity Std.U8 i10
                      let cert1 ←
                        f5w24_one_tx.build_certificate_and_hints_f5_loop4
                          aspis_coredigestDigest32Inst
                          { start := 0#usize, «end» := 6#usize } f1 t1 u1 i9
                          cert
                      ok (core.result.Result.Ok (buf2, cert1, val1))
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        Materials15 (core.convert.FromSame
                        verifier.Error) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      Materials15 (core.convert.FromSame
                      verifier.Error) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Materials15 (core.convert.FromSame
                    verifier.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Materials15 (core.convert.FromSame verifier.Error)
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Materials15 (core.convert.FromSame verifier.Error)
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Materials15 (core.convert.FromSame verifier.Error)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Materials15 (core.convert.FromSame verifier.Error)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Materials15 (core.convert.FromSame verifier.Error) residual

def write15 (i1 : Usize) (buf2 cert1 val1 : Vec U8) :
    Result (core.result.Result (Vec U8) verifier.Error) := do
  let i11 ← f5w24_format.OFF_GEOMETRY
  let (s6, index_mut_back) ←
    alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      buf2 { start := i1, «end» := i11 }
  let s7 := alloc.vec.Vec.deref cert1
  let s8 ←
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s6
      s7
  let buf3 := index_mut_back s8
  let (s9, index_mut_back1) ←
    alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U8) buf3 { start := i11 }
  let s10 := alloc.vec.Vec.deref val1
  let s11 ←
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s9
      s10
  let buf4 := index_mut_back1 s11
  ok (core.result.Result.Ok buf4)

end AspisV2ProverPin8
