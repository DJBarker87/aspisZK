import AspisWeightsCircleConstructor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisRefine.Relation
noncomputable section

def weightsCircleRows (z : Array aspis_core.circle.SecureCirclePoint 2#usize) :
    Nat → Nat → WeightsFactorModel → WeightsFactorModel
  | 0,_,f => f
  | n+1,i,f => if h : i < 2 then weightsCircleRows z n (i+1)
      (Function.update f ⟨3+i,by omega⟩ (weightsCircleFactor
        (absQM31 (arrayAt z ⟨i,h⟩).x) (absQM31 (arrayAt z ⟨i,h⟩).y)))
    else f

theorem weights_new_circle_rows_loop_refines
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (hz : ∀ k, CanonQM31 (arrayAt z k).x ∧ CanonQM31 (arrayAt z k).y)
    (n : Nat) (i : Usize) (hi : i.val+n = 2)
    (f : WeightsFactorArray) (hf : weightsFactorCanon f) :
    ∃ out, weights.Weights.new_loop1 {start := i, «end» := 2#usize} z f = .ok out ∧
      weightsFactorCanon out ∧ weightsFactorAbs out = weightsCircleRows z n i.val (weightsFactorAbs f) := by
  induction n generalizing i f with
  | zero =>
    refine ⟨f,?_,hf,rfl⟩
    have hn := usize_range_next_ge i 2#usize (by scalar_tac)
    unfold weights.Weights.new_loop1
    rw [loop]
    simp [weights.Weights.new_loop1.body,hn,uncurry]
  | succ n ih =>
    have hil : i.val < 2 := by omega
    obtain ⟨f1,hf1,cf1,ef1⟩ := weights_new_circle_body_refines z hz i hil f hf
    obtain ⟨out,hout,cout,eout⟩ := ih (Usize.wrapping_add i 1#usize)
      (by have := small_increment i (by omega); omega) f1 cf1
    refine ⟨out,?_,cout,?_⟩
    · unfold weights.Weights.new_loop1 at hout ⊢
      rw [loop]
      simpa only [hf1,bind_ok] using hout
    · rw [eout,ef1]
      simp only [weightsCircleRows,dite_eq_left hil,small_increment i (by omega)]

theorem weights_new_circle_rows_refines
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (hz : ∀ k, CanonQM31 (arrayAt z k).x ∧ CanonQM31 (arrayAt z k).y)
    (f : WeightsFactorArray) (hf : weightsFactorCanon f) :
    ∃ out, weights.Weights.new_loop1 {start := 0#usize, «end» := 2#usize} z f = .ok out ∧
      weightsFactorCanon out ∧ ∀ k d m,
      weightsFactorAbs out k d m = if h : k.val < 3 then weightsFactorAbs f k d m
      else weightsCircleFactor (absQM31 (arrayAt z ⟨k.val-3,by scalar_tac⟩).x)
        (absQM31 (arrayAt z ⟨k.val-3,by scalar_tac⟩).y) d m := by
  obtain ⟨out,hout,cout,eout⟩ := weights_new_circle_rows_loop_refines z hz 2 0#usize (by scalar_tac) f hf
  refine ⟨out,hout,cout,?_⟩
  intro k d m
  rw [eout]
  fin_cases k <;> simp [weightsCircleRows]

#print axioms weights_new_circle_rows_loop_refines
#print axioms weights_new_circle_rows_refines
end
end AspisRefine
