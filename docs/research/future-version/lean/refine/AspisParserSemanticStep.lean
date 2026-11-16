import AspisParserSemanticWrites

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe

/-- One pinned outer-loop row, factored through the proved mutable writes. -/
def semanticStep (encoded out : Slice U8) (row : U8)
    (iter : core.ops.range.Range U8) (src dst : Usize) :
    Result (ControlFlow (core.ops.range.Range U8 × Slice U8 × Usize × Usize)
      (core.result.Result Unit compact.CodecError × Slice U8)) := do
  let shape ← r1_wire.row_shape row
  match shape with
  | none => .ok (.done (.Err compact.CodecError.Length,out))
  | some (_,size) => do
    let src1 := Usize.wrapping_add src 5#usize
    let dst1 := Usize.wrapping_add dst 5#usize
    let out1 ← copyRange encoded out src src1 dst dst1
    let c ← compact.compact_row row
    if c then
      let stored ← size / 2#usize
      let src2 := Usize.wrapping_add src1 stored
      let dst2 := Usize.wrapping_add dst1 size
      let (r,out2) ← expandRange encoded out1 src1 src2 dst1 dst2
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => .ok (.cont (iter,out2,src2,dst2))
      | core.ops.control_flow.ControlFlow.Break residual => do
        let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame compact.CodecError) residual
        .ok (.done (e,out2))
    else
      let src2 := Usize.wrapping_add src1 size
      let dst2 := Usize.wrapping_add dst1 size
      let out2 ← copyRange encoded out1 src1 src2 dst1 dst2
      .ok (.cont (iter,out2,src2,dst2))

/-- Exact equality with the emitted body, not a replacement implementation
assumed by a refinement theorem. No byte or shape hypotheses. -/
theorem expand_semantic_body_factor (encoded out : Slice U8)
    (iter : core.ops.range.Range U8) (src dst : Usize) :
    compact.expand_semantic_loop.body encoded iter out src dst =
      (do let (o,iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
          match o with
          | none =>
            if src != Slice.len encoded then .ok (.done (.Err compact.CodecError.Length,out))
            else if dst != Slice.len out then .ok (.done (.Err compact.CodecError.Length,out))
            else .ok (.done (.Ok (),out))
          | some row => semanticStep encoded out row iter1 src dst) := by
  simp only [compact.expand_semantic_loop.body, semanticStep, copyRange, expandRange,
    lift, bind_ok, Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind _)
  funext p
  rcases p with ⟨o,iter1⟩
  cases o with
  | none => rfl
  | some row =>
    apply congrArg (Aeneas.Std.bind _)
    funext shape
    cases shape with
    | none => rfl
    | some p =>
      rcases p with ⟨tag,size⟩
      apply congrArg (Aeneas.Std.bind _)
      funext p
      rcases p with ⟨s,back⟩
      simp [Bind.bind,Aeneas.Std.bind_assoc]
      apply congrArg (Aeneas.Std.bind _)
      funext c
      apply congrArg (Aeneas.Std.bind _)
      funext h
      apply congrArg (Aeneas.Std.bind _)
      funext b
      cases b <;> simp [Bind.bind,Aeneas.Std.bind_assoc]
      · apply congrArg (Aeneas.Std.bind _)
        funext p
        rcases p with ⟨s,back⟩
        simp [Bind.bind,Aeneas.Std.bind_assoc]
      · apply congrArg (Aeneas.Std.bind _)
        funext stored
        apply congrArg (Aeneas.Std.bind _)
        funext payload
        apply congrArg (Aeneas.Std.bind _)
        funext p
        rcases p with ⟨s,back⟩
        simp [Bind.bind,Aeneas.Std.bind_assoc]
        apply congrArg (Aeneas.Std.bind _)
        funext p
        rcases p with ⟨r,v⟩
        simp [Bind.bind,Aeneas.Std.bind_assoc]
        rfl

#print axioms expand_semantic_body_factor
end AspisRefine.Parser
