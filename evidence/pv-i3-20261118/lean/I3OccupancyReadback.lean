import I3OccupancyLoop
import I3LiftM31
import I3InternalMapCanonical
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem occupancy_lanes_polynomial (platform : I1.PlatformWord64)
    (input output : aspis_core.field.QM31) (expected : aspis_core.field.M31) (opened : SixteenQ)
    (ci : CanonQM31 input) (co : CanonQM31 output) (ce : CanonM31 expected)
    (cz : ∀ q ∈ opened.val, CanonQM31 q) (i o : Polynomial QM31Exact)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ei : absQM31 input=i.eval x) (eo : absQM31 output=o.eval x)
    (ez : ∀ j, j < 16 → (p j).eval x=absQM31 opened[j]!)
    (out : Array aspis_core.field.QM31 12#usize)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal input output expected opened=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 12 →
      (occupancyPolynomial i o (baseToQ (absM31 expected)) p j).eval x=absQM31 out[j]! := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal at success
  obtain ⟨occupied,hoccupied,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨inverse,hinverse,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨one_minus,hone_minus,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨both,hboth,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,hq1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,hq2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨occupancy1,hoccupancy1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q3,hq3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q4,hq4,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q5,hq5,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q6,hq6,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨occupancy2,hoccupancy2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q7,hq7,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q8,hq8,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨a,ha,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨occupancy3,hoccupancy3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q9,hq9,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q10,hq10,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q11,hq11,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q12,hq12,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q13,hq13,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q14,hq14,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q15,hq15,success⟩ := I1.bind_returns _ _ _ success
  have czero : ∀ q ∈ (Array.repeat 12#usize aspis_core.field.QM31.ZERO).val, CanonQM31 q :=
    I1.array_repeat_preserves CanonQM31 _ _ qm31_zero_canon
  have ezero : ∀ j, j < (12#usize).val → (0 : Polynomial QM31Exact).eval x=
      absQM31 (Array.repeat 12#usize aspis_core.field.QM31.ZERO)[j]! := by
    intro j hj
    simp only [Array.getElem!_Nat_eq,Array.repeat_val,List.getElem!_replicate,hj,ite_true,absQM31_zero,Polynomial.eval_zero]
  obtain ⟨coccupied,eoccupied⟩ := array_index_polynomial opened cz p x ez 0#usize (by decide) occupied hoccupied
  obtain ⟨cinverse,einverse⟩ := array_index_polynomial opened cz p x ez 1#usize (by decide) inverse hinverse
  obtain ⟨cone_minus,eone_minus⟩ := qm31_sub_polynomial aspis_core.field.QM31.ONE occupied one_minus qm31_one_canon coccupied (1) (p 0) x (by simp [absQM31_one]) eoccupied hone_minus
  obtain ⟨cboth,eboth⟩ := qm31_add_polynomial input output both ci co (i) (o) x ei eo hboth
  obtain ⟨cq,eq⟩ := qm31_sub_polynomial occupied aspis_core.field.QM31.ONE q coccupied qm31_one_canon (p 0) (1) x eoccupied (by simp [absQM31_one]) hq
  obtain ⟨cq1,eq1⟩ := qm31_mul_polynomial occupied q q1 coccupied cq (p 0) ((p 0-1)) x eoccupied eq hq1
  obtain ⟨cq2,eq2⟩ := qm31_mul_polynomial both q1 q2 cboth cq1 ((i+o)) ((p 0*(p 0-1))) x eboth eq1 hq2
  obtain ⟨coccupancy1,eoccupancy1⟩ := array_update_polynomial (Array.repeat 12#usize aspis_core.field.QM31.ZERO) occupancy1 0#usize (by decide) q2 czero cq2
    (fun _ => 0) (((i+o)*(p 0*(p 0-1)))) x ezero eq2.symm hoccupancy1
  obtain ⟨cq3,eq3⟩ := array_index_polynomial opened cz p x ez 9#usize (by decide) q3 hq3
  obtain ⟨cq4,eq4⟩ := qm31_mul_polynomial q3 inverse q4 cq3 cinverse (p 9) (p 1) x eq3 einverse hq4
  obtain ⟨cq5,eq5⟩ := qm31_sub_polynomial q4 occupied q5 cq4 coccupied ((p 9*p 1)) (p 0) x eq4 eoccupied hq5
  obtain ⟨cq6,eq6⟩ := qm31_mul_polynomial both q5 q6 cboth cq5 ((i+o)) (((p 9*p 1)-p 0)) x eboth eq5 hq6
  obtain ⟨coccupancy2,eoccupancy2⟩ := array_update_polynomial occupancy1 occupancy2 1#usize (by decide) q6 coccupancy1 cq6
    (updatePolynomial (fun _ => 0) 0 (((i+o)*(p 0*(p 0-1))))) (((i+o)*((p 9*p 1)-p 0))) x eoccupancy1 eq6.symm hoccupancy2
  obtain ⟨cq7,eq7⟩ := qm31_mul_polynomial one_minus inverse q7 cone_minus cinverse ((1-p 0)) (p 1) x eone_minus einverse hq7
  obtain ⟨cq8,eq8⟩ := qm31_mul_polynomial both q7 q8 cboth cq7 ((i+o)) (((1-p 0)*p 1)) x eboth eq7 hq8
  obtain ⟨ca,ea⟩ := array_update_polynomial occupancy2 a 2#usize (by decide) q8 coccupancy2 cq8
    (updatePolynomial (updatePolynomial (fun _ => 0) 0 (((i+o)*(p 0*(p 0-1))))) 1 (((i+o)*((p 9*p 1)-p 0)))) (((i+o)*((1-p 0)*p 1))) x eoccupancy2 eq8.symm ha
  obtain ⟨cloop,eloop⟩ := occupancy_loop_polynomial platform opened one_minus both cz cone_minus cboth
    (occupancyInitialPolynomial i o p) p (1-p 0) (i+o) x ez eone_minus eboth a occupancy3 ca ea
    (by simpa only [aspis_statement.poseidon2.DIGEST_ELEMS] using hoccupancy3)
  obtain ⟨cq9,eq9⟩ := array_index_polynomial opened cz p x ez 10#usize (by decide) q9 hq9
  obtain ⟨cq10,eq10⟩ := qm31_mul_polynomial q9 one_minus q10 cq9 cone_minus (p 10) ((1-p 0)) x eq9 eone_minus hq10
  obtain ⟨cq11,eq11⟩ := qm31_mul_polynomial input q10 q11 ci cq10 (i) ((p 10*(1-p 0))) x ei eq10 hq11
  have eq12 : q12=nativeLiftM31 expected := Result.ok_injective (hq12.symm.trans (semantic_lift_m31 expected))
  have cq12 : CanonQM31 q12 := by rw [eq12]; exact nativeLiftM31_canonical expected ce
  have eq12p : absQM31 q12=(C (baseToQ (absM31 expected))).eval x := by rw [eq12,nativeLiftM31_decode,Polynomial.eval_C]
  obtain ⟨cq13,eq13⟩ := qm31_sub_polynomial occupied q12 q13 coccupied cq12 (p 0) (C (baseToQ (absM31 expected))) x eoccupied eq12p hq13
  obtain ⟨cq14,eq14⟩ := qm31_mul_polynomial output q13 q14 co cq13 (o) ((p 0-C (baseToQ (absM31 expected)))) x eo eq13 hq14
  obtain ⟨cq15,eq15⟩ := qm31_add_polynomial q11 q14 q15 cq11 cq14 ((i*(p 10*(1-p 0)))) ((o*(p 0-C (baseToQ (absM31 expected))))) x eq11 eq14 hq15
  exact array_update_polynomial occupancy3 out 11#usize (by decide) q15 cloop cq15
    (occupancyPrefixPolynomial (occupancyInitialPolynomial i o p) p (1-p 0) (i+o) 8)
    (i*(p 10*(1-p 0))+o*(p 0-C (baseToQ (absM31 expected)))) x eloop eq15.symm success

#print axioms occupancy_lanes_polynomial
end I3
