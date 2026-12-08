import R2LMaterialSourceD

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- All-outcome finite-loop equation. The invariant index+n=count prevents
wrapping and decreases once per successful append, with no allocation law. -/
theorem source_d_loop {H : Type} (dg : aspis_core.digest.Digest32 H) (n : Nat) :
    ∀ (count index : Usize) (self : Profile21SourceExpander H)
      (values : alloc.vec.Vec aspis_core.field.QM31),
    index.val + n = count.val →
    sample_source_d_loop dg self values count index = sampleValues dg n self values := by
  induction n with
  | zero =>
    intro count index self values hn
    have hnot : ¬index < count := by change ¬index.val < count.val; omega
    unfold sample_source_d_loop
    rw [loop]
    simp only [uncurry_apply_pair]
    rw [source_d_body, if_neg hnot]
    simp only [bind_tc_eq, bind_ok, sampleValues]
  | succ n ih =>
    intro count index self values hn
    have hlt : index < count := by change index.val < count.val; omega
    have hnxt := advance_before_end index count hlt
    unfold sample_source_d_loop
    rw [loop]
    simp only [uncurry_apply_pair]
    rw [source_d_body, if_pos hlt]
    simp only [sampleValues, bind_tc_eq, Aeneas.Std.bind_assoc]
    apply congrArg (fun k => Aeneas.Std.bind (sampleQM31 dg self) k)
    funext pair
    rcases pair with ⟨r, next⟩
    simp only [uncurry_apply_pair]
    cases r with
    | Err error => simp only [bind_tc_eq, bind_ok]
    | Ok value =>
      simp only [bind_tc_eq, Aeneas.Std.bind_assoc]
      apply congrArg (fun k => Aeneas.Std.bind (alloc.vec.Vec.push values value) k)
      funext appended
      simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
      exact ih count (Usize.wrapping_add index 1#usize) next appended (by rw [hnxt]; omega)

/-- Source entry starts at zero, so its complete specification admits count.val
QM31 samples, preserving any pre-existing prefix and every failure outcome. -/
theorem source_d {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : Profile21SourceExpander H) (values : alloc.vec.Vec aspis_core.field.QM31)
    (count : Usize) :
    sample_source_d dg self values count = sampleValues dg count.val self values := by
  exact source_d_loop dg count.val count 0#usize self values (by simp)

#print axioms source_d_loop
#print axioms source_d
end PTOP.R2L.Material
end
