import AspisGeometryNoWrap

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- The three actual extension-lane byte layouts. -/
def firstExtensionOffset (which s : Nat) : Nat :=
  if which = 2 then s*120+104 else 480+s*32+which*16

/-- S1 extension_lane address sites: every multiplication and addition is
width-generically nonwrapping on the actual three lanes and four slots.
The sixteen-byte reader is entirely inside the 608-byte view. -/
theorem first_extension_address (which s : Usize)
    (hw : which.val < 3) (hs : s.val < 4) :
    ∃ addr,
      aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsize.call
        which s = Result.ok addr ∧
      addr.val = firstExtensionOffset which.val s.val ∧ addr.val+15 < 608 := by
  by_cases h : which = 2#usize
  · subst which
    have hm : (Usize.wrapping_mul s 120#usize).val = s.val*120 := by
      apply geometry_small_mul
      change s.val*120 < 4294967296
      omega
    have ha : (Usize.wrapping_add (Usize.wrapping_mul s 120#usize) 104#usize).val =
        s.val*120+104 := by
      rw [geometry_small_add,hm,UScalar.ofNatCore_val_eq]
      rw [hm]
      change s.val*120+104 < 4294967296
      omega
    refine ⟨Usize.wrapping_add (Usize.wrapping_mul s 120#usize) 104#usize,?_,?_,?_⟩
    · simp only [aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsize.call,
        ite_true,bind_lift,bind_ok]
    · simpa only [firstExtensionOffset,UScalar.ofNatCore_val_eq,ite_true] using ha
    · rw [ha]; omega
  · have hw2 : which.val ≠ 2 := by
      intro he
      apply h
      apply UScalar.val_eq_imp
      exact he
    have hm : (Usize.wrapping_mul s 32#usize).val = s.val*32 := by
      apply geometry_small_mul
      change s.val*32 < 4294967296
      omega
    have ha : (Usize.wrapping_add 480#usize (Usize.wrapping_mul s 32#usize)).val =
        480+s.val*32 := by
      rw [geometry_small_add,hm,UScalar.ofNatCore_val_eq]
      rw [hm]
      change 480+s.val*32 < 4294967296
      omega
    have hw16 : (Usize.wrapping_mul which 16#usize).val = which.val*16 := by
      apply geometry_small_mul
      change which.val*16 < 4294967296
      omega
    have hb : (Usize.wrapping_add
        (Usize.wrapping_add 480#usize (Usize.wrapping_mul s 32#usize))
        (Usize.wrapping_mul which 16#usize)).val = 480+s.val*32+which.val*16 := by
      rw [geometry_small_add,ha,hw16]
      rw [ha,hw16]
      omega
    refine ⟨Usize.wrapping_add (Usize.wrapping_add 480#usize (Usize.wrapping_mul s 32#usize)) (Usize.wrapping_mul which 16#usize),?_,?_,?_⟩
    · simp only [aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsize.call,
        h,ite_false,bind_lift,bind_ok]
    · simpa only [firstExtensionOffset,hw2,ite_false] using hb
    · rw [hb]; omega

#print axioms first_extension_address
end AspisRefine
