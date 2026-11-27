import AspisWeightsPointConstructor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisRefine.Relation
noncomputable section

theorem weights_point_fill_five (p : Fin 10 → QM31Exact) (k : Fin 5) (f : WeightsFactorModel) :
    weightsPointFill p k 5 0 f = Function.update f k (AspisWeightsFactors.pointFactor p) := by
  funext a d m
  by_cases ha : a = k
  · subst a
    fin_cases d <;> simp [weightsPointFill]
  · simp [weightsPointFill,ha]

def weightsPointRows
    (points : Array (Array aspis_core.field.QM31 10#usize) 3#usize) :
    Nat → Nat → WeightsFactorModel → WeightsFactorModel
  | 0,_,f => f
  | n+1,i,f => if h : i < 3 then weightsPointRows points n (i+1)
      (Function.update f ⟨i,by omega⟩
        (AspisWeightsFactors.pointFactor (fun j => absQM31 (arrayAt (arrayAt points ⟨i,h⟩) j))))
    else f

theorem weights_new_point_rows_loop_refines
    (points : Array (Array aspis_core.field.QM31 10#usize) 3#usize)
    (hp : ∀ k j, CanonQM31 (arrayAt (arrayAt points k) j))
    (n : Nat) (i : Usize) (hi : i.val+n = 3)
    (f : WeightsFactorArray) (hf : weightsFactorCanon f) :
    ∃ out, weights.Weights.new_loop0 {start := i, «end» := 3#usize} points f = .ok out ∧
      weightsFactorCanon out ∧ weightsFactorAbs out = weightsPointRows points n i.val (weightsFactorAbs f) := by
  induction n generalizing i f with
  | zero =>
    refine ⟨f,?_,hf,rfl⟩
    have hn := usize_range_next_ge i 3#usize (by scalar_tac)
    unfold weights.Weights.new_loop0
    rw [loop]
    simp [weights.Weights.new_loop0.body,hn,uncurry]
  | succ n ih =>
    have hil : i.val < 3 := by omega
    obtain ⟨f1,hf1,cf1,ef1⟩ := weights_new_point_loop_refines points hp i hil 5 0#usize
      (by scalar_tac) f hf
    rw [show (0#usize).val = 0 from by scalar_tac,weights_point_fill_five] at ef1
    obtain ⟨out,hout,cout,eout⟩ := ih (Usize.wrapping_add i 1#usize)
      (by have := small_increment i (by omega); omega) f1 cf1
    refine ⟨out,?_,cout,?_⟩
    · have hn := small_range_next i 3#usize (by scalar_tac) (by scalar_tac)
      unfold weights.Weights.new_loop0 at hout ⊢
      rw [loop]
      simpa only [weights.Weights.new_loop0.body,hn,bind_ok,uncurry,hf1] using hout
    · rw [eout,ef1]
      simp only [weightsPointRows,dite_eq_left hil,small_increment i (by omega)]

theorem weights_new_point_rows_refines
    (points : Array (Array aspis_core.field.QM31 10#usize) 3#usize)
    (hp : ∀ k j, CanonQM31 (arrayAt (arrayAt points k) j))
    (f : WeightsFactorArray) (hf : weightsFactorCanon f) :
    ∃ out, weights.Weights.new_loop0 {start := 0#usize, «end» := 3#usize} points f = .ok out ∧
      weightsFactorCanon out ∧ ∀ k d m,
      weightsFactorAbs out k d m = if h : k.val < 3 then
        AspisWeightsFactors.pointFactor (fun j => absQM31 (arrayAt (arrayAt points ⟨k.val,h⟩) j)) d m
      else weightsFactorAbs f k d m := by
  obtain ⟨out,hout,cout,eout⟩ := weights_new_point_rows_loop_refines points hp 3 0#usize (by scalar_tac) f hf
  refine ⟨out,hout,cout,?_⟩
  intro k d m
  rw [eout]
  fin_cases k <;> simp [weightsPointRows]

#print axioms weights_point_fill_five
#print axioms weights_new_point_rows_loop_refines
#print axioms weights_new_point_rows_refines
end
end AspisRefine
