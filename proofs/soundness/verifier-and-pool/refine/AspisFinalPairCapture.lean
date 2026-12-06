import AspisFinalPairArithmetic
import AspisFinalEqualityStep

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe.verifier.candidate.one_tx

abbrev PairRow := Array (Array U64 4#usize) 3#usize
abbrev PairTable := Array PairRow 3#usize

def finalPairRow (r : FinalChallenges) (d : Nat) (row : PairRow) : Prop :=
  ∃ xy : aspis_core.field.QM31, CanonQM31 xy ∧
    absQM31 xy = absQM31 (finalChallengeAt r (2*d))*absQM31 (finalChallengeAt r (2*d+1)) ∧
    row = Array.make 3#usize [finalPairLimbs (finalChallengeAt r (2*d)),
      finalPairLimbs (finalChallengeAt r (2*d+1)),finalPairLimbs xy]

theorem final_pair_widen (x : aspis_core.field.QM31) :
    query_weight_mle_pairs.closure.Insts.CoreOpsFunctionFnTupleQM31ArrayU644.call () x =
      Result.ok (finalPairLimbs x) := by
  simp [query_weight_mle_pairs.closure.Insts.CoreOpsFunctionFnTupleQM31ArrayU644.call,finalPairLimbs,bind_lift]

/-- The actual hoisted pair-product capture, including both wrapping addresses. -/
theorem final_pair_capture_cell (r : FinalChallenges) (d : Usize) (hd : d.val < 3)
    (cr : ∀ k : Fin 6, CanonQM31 (finalChallengeAt r k.val)) :
    ∃ row, query_weight_mle_pairs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6443.call_mut
        ((),r) d = Result.ok (row,((),r)) ∧ finalPairRow r d.val row := by
  let i := Usize.wrapping_mul 2#usize d
  let j := Usize.wrapping_add i 1#usize
  have ei : i.val = 2*d.val := by
    apply geometry_small_mul; change 2*d.val < 4294967296; omega
  have ej : j.val = 2*d.val+1 := by
    have hb : i.val+(1#usize).val < 4294967296 := by rw [ei]; change 2*d.val+1 < 4294967296; omega
    simpa only [ei,UScalar.ofNatCore_val_eq] using geometry_small_add i 1#usize hb
  let x := finalChallengeAt r (2*d.val)
  let y := finalChallengeAt r (2*d.val+1)
  have hx : Array.index_usize r i = Result.ok x := by
    simp [Array.index_usize,finalChallengeAt,List.getD,ei,x,show 2*d.val < 6 by omega]
  have hy : Array.index_usize r j = Result.ok y := by
    simp [Array.index_usize,finalChallengeAt,List.getD,ej,y,show 2*d.val+1 < 6 by omega]
  obtain ⟨xy,hxy,cxy,exy⟩ := qm31_mul_refines x y (cr ⟨_,by omega⟩) (cr ⟨_,by omega⟩)
  let row := Array.make 3#usize [finalPairLimbs x,finalPairLimbs y,finalPairLimbs xy]
  refine ⟨row,?_,xy,cxy,exy,rfl⟩
  simp [query_weight_mle_pairs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6443.call_mut,
    bind_lift,show Usize.wrapping_mul 2#usize d = i by rfl,
    show Usize.wrapping_add i 1#usize = j by rfl,hx,hy,final_pair_widen,hxy,row] <;> rfl

/-- Complete emitted from_fn constructor. No product-coherence invariant is
left as a premise: the actual three QM31 multiplications establish it. -/
theorem final_pair_capture (r : FinalChallenges)
    (cr : ∀ k : Fin 6, CanonQM31 (finalChallengeAt r k.val)) :
    ∃ pairs : PairTable, core.array.from_fn 3#usize
        query_weight_mle_pairs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6443 ((),r) =
      Result.ok pairs ∧ ∀ d : Fin 3, finalPairRow r d.val (pairs.val[d.val]'(by simp)) := by
  have h := core.array.from_fn.spec_stateless 3#usize
    query_weight_mle_pairs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6443 ((),r)
    (post := fun j v => finalPairRow r j v.1 ∧ v.2 = ((),r))
    (by
      intro i hi
      obtain ⟨row,hr,er⟩ := final_pair_capture_cell r i hi cr
      change WP.spec (query_weight_mle_pairs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6443.call_mut ((),r) i)
        (fun v => finalPairRow r i.val v.1 ∧ v.2 = ((),r))
      rw [hr]
      apply (WP.spec_ok _).mpr
      exact ⟨er,rfl⟩)
    (by intro i v hv; exact hv.2)
  obtain ⟨pairs,hp,ep⟩ := Final.result_of_spec _ _ h
  exact ⟨pairs,hp,fun d => (ep d.val (by simpa using d.isLt)).1⟩

#print axioms final_pair_widen
#print axioms final_pair_capture_cell
#print axioms final_pair_capture
end AspisRefine
