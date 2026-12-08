import R2LMaterialPaddingRow

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- Finite padding traversal, preserving any initial prefix, sampler state,
checked active-row read, append failures and all short-circuiting outcomes. -/
def paddingValues {H : Type} (dg : aspis_core.digest.Digest32 H)
    (active : Aeneas.Std.Array Bool 1024#usize) (dependent : Usize) : Nat →
    SeedExpander H → alloc.vec.Vec aspis_core.field.QM31 → Usize →
    Result ((core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) ×
      SeedExpander H)
  | 0, self, values, _ => ok (.Ok values, self)
  | n+1, self, values, row => do
    let isActive ← Aeneas.Std.Array.index_usize active row
    sampleThen (if isActive then ok (.Ok aspis_core.field.QM31.ZERO, self) else
      if row != dependent then maskSampleQM31 dg self else
        ok (.Ok aspis_core.field.QM31.ZERO, self)) fun value next => do
      let appended ← alloc.vec.Vec.push values value
      paddingValues dg active dependent n next appended (Usize.wrapping_add row 1#usize)

/-- Complete partial-fixpoint equation on its caller invariant row+n=1024.
The proof unfolds one recursive step; it never executes a 1024-row term. -/
theorem padding_from {H : Type} (platform : I1.PlatformWord64)
    (dg : aspis_core.digest.Digest32 H)
    (active : Aeneas.Std.Array Bool 1024#usize) (dependent : Usize) (n : Nat) :
    ∀ (self : SeedExpander H) (values : alloc.vec.Vec aspis_core.field.QM31) (row : Usize),
    row.val + n = 1024 →
    sample_mask_h1_padding_from dg self values row active dependent =
      paddingValues dg active dependent n self values row := by
  induction n with
  | zero =>
    intro self values row hn
    have hge : row >= 1024#usize := by change 1024 ≤ row.val; omega
    rw [sample_mask_h1_padding_from]
    simp only [trace_rows platform, bind_tc_eq, bind_ok, if_pos hge, paddingValues]
  | succ n ih =>
    intro self values row hn
    have hnot : ¬row >= 1024#usize := by change ¬1024 ≤ row.val; omega
    have hlt : row < 1024#usize := by change row.val < 1024; omega
    have hnxt := advance_before_end row 1024#usize hlt
    rw [sample_mask_h1_padding_from]
    simp only [trace_rows platform, bind_tc_eq, bind_ok, if_neg hnot,
      padding_row, paddingValues, sampleThen_match]
    apply congrArg (fun k => Aeneas.Std.bind (Aeneas.Std.Array.index_usize active row) k)
    funext isActive
    apply congrArg (fun k => Aeneas.Std.bind _ k)
    funext pair
    rcases pair with ⟨r, next⟩
    simp only [uncurry_apply_pair]
    cases r with
    | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, lift]
      apply congrArg (fun k => Aeneas.Std.bind (alloc.vec.Vec.push values value) k)
      funext appended
      exact ih next appended (Usize.wrapping_add row 1#usize) (by rw [hnxt]; omega)

#print axioms padding_from
end PTOP.R2L.Material
end
