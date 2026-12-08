import R2LMaterialQM31

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- The loop increment cannot wrap while index is strictly before count.
This holds at the selected machine width without a 64-bit premise. -/
theorem advance_before_end (index count : Usize) (h : index < count) :
    (Usize.wrapping_add index 1#usize).val = index.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  change (index.val + 1) % UScalar.size .Usize = index.val + 1
  have hc := UScalar.hSize count
  have hi : index.val < count.val := h
  exact Nat.mod_eq_of_lt (by omega)

/-- Finite source-vector sampling, preserving the initial prefix, every
allocation callback outcome, the first Rust error and the updated expander. -/
def sampleValues {H : Type} (dg : aspis_core.digest.Digest32 H) : Nat →
    Profile21SourceExpander H → alloc.vec.Vec aspis_core.field.QM31 →
    Result ((core.result.Result Unit StateOnlyMaskBuildError) ×
      Profile21SourceExpander H × alloc.vec.Vec aspis_core.field.QM31)
  | 0, self, values => ok (.Ok (), self, values)
  | n+1, self, values => do
    let (r, next) ← sampleQM31 dg self
    match r with
    | .Err e => ok (.Err e, next, values)
    | .Ok value =>
      let appended ← alloc.vec.Vec.push values value
      sampleValues dg n next appended

/-- Exact body, including the unchanged accumulated vector on a sampler error.
The wrapping increment is retained until the loop invariant rules out wrap. -/
theorem source_d_body {H : Type} (dg : aspis_core.digest.Digest32 H)
    (count index : Usize) (self : Profile21SourceExpander H)
    (values : alloc.vec.Vec aspis_core.field.QM31) :
    sample_source_d_loop.body dg count self values index =
      if index < count then (do
        let (r, next) ← sampleQM31 dg self
        match r with
        | .Err e => ok (ControlFlow.done (core.result.Result.Err e, next, values))
        | .Ok value => do
          let appended ← alloc.vec.Vec.push values value
          ok (ControlFlow.cont (next, appended, Usize.wrapping_add index 1#usize)))
      else ok (ControlFlow.done (core.result.Result.Ok (), self, values)) := by
  unfold sample_source_d_loop.body
  split <;> simp only [qm31, bind_tc_eq]
  · apply congrArg (fun k => Aeneas.Std.bind (sampleQM31 dg self) k)
    funext pair
    rcases pair with ⟨r, next⟩
    simp only [uncurry_apply_pair]
    cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, lift]

#print axioms advance_before_end
#print axioms source_d_body
end PTOP.R2L.Material
end
