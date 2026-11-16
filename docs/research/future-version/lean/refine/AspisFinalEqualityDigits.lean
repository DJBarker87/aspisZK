import AspisFinalEqualityStep
import AspisFinalEqualityAlgebra

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisFuture.StageD
open aspis_r1_cost_probe.verifier.candidate.one_tx

/-- Actual digit closure, including its two wrapping addresses. -/
theorem final_equality_digit (r : FinalChallenges) (d : Usize) (hd : d.val < 3)
    (cr : ∀ k : Fin 6, CanonQM31 (finalChallengeAt r k.val)) :
    ∃ a, equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314.call_mut r d =
        Result.ok (a,r) ∧
      ∀ k : Fin 4, CanonQM31 (a.val[k.val]'(by simp)) ∧
        absQM31 (a.val[k.val]'(by simp)) =
          eqw (RingHom.id QM31Exact)
            [absQM31 (finalChallengeAt r (2*d.val)),
             absQM31 (finalChallengeAt r (2*d.val+1))] k.val := by
  let i := Usize.wrapping_mul 2#usize d
  let j := Usize.wrapping_add i 1#usize
  have ei : i.val = 2*d.val := by apply geometry_small_mul; change 2*d.val < 4294967296; omega
  have ej : j.val = 2*d.val+1 := by
    have bound : i.val+(1#usize).val < 4294967296 := by rw [ei]; change 2*d.val+1 < 4294967296; omega
    simpa only [ei,UScalar.ofNatCore_val_eq] using geometry_small_add i 1#usize bound
  let x := finalChallengeAt r (2*d.val)
  let y := finalChallengeAt r (2*d.val+1)
  have cx : CanonQM31 x := cr ⟨_,by omega⟩
  have cy : CanonQM31 y := cr ⟨_,by omega⟩
  have hx : Array.index_usize r i = Result.ok x := by
    simp [Array.index_usize,finalChallengeAt,List.getD,ei,x,show 2*d.val < 6 by omega]
  have hy : Array.index_usize r j = Result.ok y := by
    simp [Array.index_usize,finalChallengeAt,List.getD,ej,y,show 2*d.val+1 < 6 by omega]
  obtain ⟨ab,hab,cab,eab⟩ := qm31_mul_refines x y cx cy
  obtain ⟨u,hu,cu,eu⟩ := qm31_sub_refines aspis_core.field.QM31.ONE x qm31_one_canon cx
  obtain ⟨v,hv,cv,ev⟩ := qm31_sub_refines u y cu cy
  obtain ⟨w,hw,cw,ew⟩ := qm31_add_refines v ab cv cab
  obtain ⟨l,hl,cl,el⟩ := qm31_sub_refines x ab cx cab
  obtain ⟨h,hh,ch,eh⟩ := qm31_sub_refines y ab cy cab
  refine ⟨Array.make 4#usize [w,l,h,ab],?_,?_⟩
  · simp only [equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314.call_mut,
      bind_lift]
    change (do let a ← Array.index_usize r i
               let b ← Array.index_usize r j
               let ab ← aspis_core.field.QM31.mul a b
               let u ← aspis_core.field.QM31.sub aspis_core.field.QM31.ONE a
               let v ← aspis_core.field.QM31.sub u b
               let w ← aspis_core.field.QM31.add v ab
               let l ← aspis_core.field.QM31.sub a ab
               let h ← aspis_core.field.QM31.sub b ab
               Result.ok (Array.make 4#usize [w,l,h,ab],r)) = _
    simp only [hx,hy,hab,hu,hv,hw,hl,hh,bind_tc_ok]
  · intro ⟨k,hk⟩
    interval_cases k
    all_goals constructor
    all_goals first
      | exact cw
      | exact cl
      | exact ch
      | exact cab
      | (simp [eqw,ew,ev,eu,el,eh,eab,absQM31_one,x,y] <;> ring)

/-- The actual from_fn digit table succeeds; all twelve entries have the
pairwise equality-weight interpretation. -/
theorem final_equality_digits (r : FinalChallenges)
    (cr : ∀ k : Fin 6, CanonQM31 (finalChallengeAt r k.val)) :
    ∃ digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize, core.array.from_fn 3#usize
        equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314 r = Result.ok digits ∧
      ∀ (d : Fin 3) (k : Fin 4),
        CanonQM31 ((digits.val[d.val]'(by simp)).val[k.val]'(by simp)) ∧
        absQM31 ((digits.val[d.val]'(by simp)).val[k.val]'(by simp)) =
          eqw (RingHom.id QM31Exact)
            [absQM31 (finalChallengeAt r (2*d.val)),
             absQM31 (finalChallengeAt r (2*d.val+1))] k.val := by
  let post := fun (d : Nat) (a : Array aspis_core.field.QM31 4#usize) =>
    ∀ k : Fin 4, CanonQM31 (a.val[k.val]'(by simp)) ∧ absQM31 (a.val[k.val]'(by simp)) =
      eqw (RingHom.id QM31Exact)
        [absQM31 (finalChallengeAt r (2*d)),absQM31 (finalChallengeAt r (2*d+1))] k.val
  have h := core.array.from_fn.spec_stateless 3#usize
    equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314 r
    (post := fun d v => post d v.1 ∧ v.2 = r)
    (by intro i hi; obtain ⟨a,ha,ea⟩ := final_equality_digit r i hi cr
        simp only [ha,WP.spec_ok]; exact ⟨ea,True.intro⟩)
    (by intro i v hv; exact hv.2)
  obtain ⟨out,ho,eo⟩ := Final.result_of_spec _ _ h
  exact ⟨out,ho,fun d k => (eo d.val (by simpa using d.isLt)).1 k⟩

#print axioms final_equality_digit
#print axioms final_equality_digits
end AspisRefine
