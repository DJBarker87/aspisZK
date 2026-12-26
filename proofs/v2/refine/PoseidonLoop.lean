import PoseidonStep
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential
open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24


-- Induction on the remaining lane count, as in V1 state_full_nonlinear_loop.
theorem nonlinear_loop (s : Lanes Quintic) (a b c : Quintic)
    (hs : valid24 s) (ha : CanonF a) (hb : CanonF b) (hc : CanonF c) (i : Usize) :
    ∃ y, eval_full_24_f_loop0 (Array.make 3#usize [a,b,c]) s i = Result.ok y ∧ valid24 y ∧
      ∀ j, absF (laneAt y j) = if i.val ≤ j.val then
        nonlinear24 (absF (laneAt s j)) (absF a) (absF b) (absF c) j else absF (laneAt s j) := by
  generalize hf : 24-i.val = n
  induction n generalizing s i with
  | zero =>
    have done : ¬ i < 24#usize := by change ¬ i.val < 24; omega
    refine ⟨s,?_,hs,fun j => by rw [ite_eq_right (by omega)]⟩
    unfold eval_full_24_f_loop0
    rw [loop]
    simp only [eval_full_24_f_loop0.body,done,↓reduceIte,bind_ok]
  | succ n ih =>
    have hi : i.val < 24 := by omega
    have next := next_val i 24#usize hi
    obtain ⟨v,ev,cv,rv⟩ := nonlinear_step s a b c hs ha hb hc i hi
    obtain ⟨y,ey,cy,ry⟩ := ih v cv (Usize.wrapping_add i 1#usize) (by omega)
    refine ⟨y,?_,cy,?_⟩
    · unfold eval_full_24_f_loop0 at ey ⊢
      rw [loop]
      simp only [ev,bind_ok]
      exact ey
    · intro j
      rw [ry,rv,next]
      by_cases lt : j.val < i.val
      · simp only [ite_eq_right (show ¬ i.val + 1 ≤ j.val by omega),
          ite_eq_right (show ¬ i.val ≤ j.val by omega),ite_eq_right (show j.val ≠ i.val by omega)]
      by_cases eq : j.val = i.val
      · simp only [ite_eq_right (show ¬ i.val + 1 ≤ j.val by omega),ite_eq_left eq,
          ite_eq_left (show i.val ≤ j.val by omega)]
      · simp only [ite_eq_left (show i.val + 1 ≤ j.val by omega),ite_eq_right eq,
          ite_eq_left (show i.val ≤ j.val by omega)]

theorem nonlinear_layer (s : Lanes Quintic) (a b c : Quintic)
    (hs : valid24 s) (ha : CanonF a) (hb : CanonF b) (hc : CanonF c) :
    ∃ y, eval_full_24_f_loop0 (Array.make 3#usize [a,b,c]) s 0#usize = Result.ok y ∧ valid24 y ∧
      ∀ j, absF (laneAt y j) =
        nonlinear24 (absF (laneAt s j)) (absF a) (absF b) (absF c) j := by
  obtain ⟨y,ey,cy,ry⟩ := nonlinear_loop s a b c hs ha hb hc 0#usize
  exact ⟨y,ey,cy,fun j => (ry j).trans (ite_eq_left (Nat.zero_le _))⟩

#print axioms nonlinear_loop
#print axioms nonlinear_layer
end
end V2.Refine
