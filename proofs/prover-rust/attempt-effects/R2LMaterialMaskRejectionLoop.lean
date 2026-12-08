import R2LMaterialMaskRejection

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

/-- Complete finite rejection loop, for arbitrary range endpoints. The invariant
start+n=end both supplies the library range step and decreases on each reject. -/
theorem mask_rejection_loop {H : Type} (dg : aspis_core.digest.Digest32 H) (n : Nat) :
    ∀ (it : core.ops.range.Range Usize) (self : SeedExpander H),
    it.start.val + n = it.end.val →
    SeedExpander.m31_loop dg it self = rejectMaskM31 dg n self := by
  induction n with
  | zero =>
    intro it self hn
    have hnext := PVQM31.usize_range_next_ge it.start it.end (by omega)
    unfold SeedExpander.m31_loop
    rw [loop]
    simp only [uncurry_apply_pair]
    rw [mask_rejection_body_none dg it self hnext]
    simp only [bind_tc_eq, bind_ok, rejectMaskM31]
  | succ n ih =>
    intro it self hn
    obtain ⟨t, ht, hnext⟩ := PVQM31.usize_range_next_lt it.start it.end (by omega)
    let it' : core.ops.range.Range Usize := ⟨t, it.end⟩
    unfold SeedExpander.m31_loop
    rw [loop]
    simp only [uncurry_apply_pair]
    rw [mask_rejection_body_some dg it it' self hnext]
    simp only [bind_tc_eq, Aeneas.Std.bind_assoc, rejectMaskM31]
    apply congrArg (fun k => Aeneas.Std.bind (SeedExpander.next_word dg self) k)
    funext pair
    rcases pair with ⟨word, next⟩
    have tail := ih it' next (by change t.val + n = it.end.val; omega)
    let candidate := word &&& 2147483647#u32
    let accepts : Prop := candidate < aspis_core.field.P
    have joined := (reject_branch accepts
      (core.result.Result.Ok candidate, next) (it', next)
      (fun x => loop (fun x => SeedExpander.m31_loop.body dg x.1 x.2) x)).trans
      (congrArg (fun rest => if accepts
        then ok (core.result.Result.Ok candidate, next) else rest) tail)
    convert joined using 1 <;> with_unfolding_all
      (congr 1 <;> first | rfl | (funext cf; cases cf <;> rfl))

/-- Exactly sixteen attempts at the source entry; no success premise. -/
theorem mask_m31 {H : Type} (dg : aspis_core.digest.Digest32 H) (self : SeedExpander H) :
    SeedExpander.m31 dg self = rejectMaskM31 dg 16 self := by
  unfold SeedExpander.m31 MASK_SAMPLE_RETRY_LIMIT
  exact mask_rejection_loop dg 16 ⟨0#usize,16#usize⟩ self (by simp)

#print axioms mask_rejection_loop
#print axioms mask_m31
end PTOP.R2L.Material
end
