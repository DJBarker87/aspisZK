import ClientTable
open Aeneas Aeneas.Std Result ControlFlow Error
noncomputable section
namespace AspisV2Client
def f5w24_prover.WorkerScratch24.new
  :
  Result (core.result.Result f5w24_prover.WorkerScratch24 verifier.Error)
  := do
  let r ← f5w24_prover.SharedLoPoints.new f5w24_prover.STREAM_BLOCK
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← f5w24_prover.BlockDomainF5.new f5w24_prover.STREAM_BLOCK
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← f5w24_format.C1_LEAF_BYTES
      let i1 ← lift (Std.Usize.wrapping_mul f5w24_prover.STREAM_BLOCK i)
      let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
      let i2 ← f5w24_format.C2_LEAF_BYTES
      let i3 ← lift (Std.Usize.wrapping_mul f5w24_prover.STREAM_BLOCK i2)
      let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
      let i4 ← f5w24_prover.SUBTREE_LEAVES
      let i5 ← f5w24_format.FOLDED_LEAF_BYTES
      let i6 ← lift (Std.Usize.wrapping_mul i4 i5)
      let v2 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i6
      let mx ← speed_kernels.m31_simd.M31x4.zero
      let v3 ←
        alloc.vec.from_elem speed_kernels.m31_simd.M31x4.Insts.CoreCloneClone
          mx f5w24_prover.STREAM_BLOCK
      let v4 ←
        alloc.vec.from_elem speed_kernels.m31_simd.M31x4.Insts.CoreCloneClone
          mx f5w24_prover.STREAM_BLOCK
      let v5 ←
        alloc.vec.from_elem speed_kernels.m31_simd.M31x4.Insts.CoreCloneClone
          mx f5w24_prover.STREAM_BLOCK
      let v6 ←
        alloc.vec.from_elem speed_kernels.m31_simd.M31x4.Insts.CoreCloneClone
          mx f5w24_prover.STREAM_BLOCK
      let v7 ←
        alloc.vec.from_elem speed_kernels.m31_simd.M31x4.Insts.CoreCloneClone
          mx f5w24_prover.STREAM_BLOCK
      let a := Array.repeat 32#usize 0#u8
      let v8 ←
        alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8)
          a f5w24_prover.STREAM_BLOCK
      let a1 := Array.repeat 32#usize 0#u8
      let v9 ←
        alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8)
          a1 i4
      ok (core.result.Result.Ok
        {
          shared1024 := val,
          dom := val1,
          c1_leaf_bufs := v,
          c2_leaf_bufs := v1,
          folded_leaf_bufs := v2,
          ch := (Array.make 4#usize [ v3, v4, v5, v6 ]),
          scratch := v7,
          block_leaves := v8,
          sub_buf := v9
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        f5w24_prover.WorkerScratch24 (core.convert.FromSame verifier.Error)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      f5w24_prover.WorkerScratch24 (core.convert.FromSame verifier.Error)
      residual

end AspisV2Client

noncomputable section
namespace V2.ClientProof.Workspace
open AspisV2Client f5w24_prover aspis_core.field
open V2.ClientProof.Interval (returned ended)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

theorem zeroArgument :
    SharedLoPoints.new 0#usize = .ok (.Ok ⟨0#usize,alloc.vec.Vec.with_capacity CM31 0#usize⟩) := by
  unfold SharedLoPoints.new SharedLoPoints.new_loop
  simp only [CM31.new,bind_ok]
  rw [loop.eq_1]
  simp only [SharedLoPoints.new_loop.body,ended,uncurry,bind_ok]

theorem workerTable (w : WorkerScratch24) (h : WorkerScratch24.new = .ok (.Ok w)) :
    SharedLoPoints.new STREAM_BLOCK = .ok (.Ok w.shared1024) ∧
    w.shared1024.len = 1024#usize ∧ w.shared1024.lo_pts.val.length = 1024 := by
  unfold WorkerScratch24.new at h
  obtain ⟨s,start,h⟩ := returned h
  cases s with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    obtain ⟨d,_,h⟩ := returned h
    cases d with
    | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok d =>
      simp only [bind_ok,lift] at h
      iterate 15
        obtain ⟨_,_,h⟩ := returned h
      cases core.result.Result.Ok.inj (Result.ok_injective h)
      unfold STREAM_BLOCK at start ⊢
      exact ⟨start,sharedSize _ _ start⟩

#print axioms zeroArgument
#print axioms workerTable
end V2.ClientProof.Workspace
