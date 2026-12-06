import I3BooleanLoop0
import I3BooleanLoop1
import I3BooleanLoop2
import I3ValueRangeModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def nativeValueBooleans (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) := do
  let (openings1,range1) ← aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0 openings
    (Array.repeat 33#usize aspis_core.field.QM31.ZERO) 0#usize
  let (openings2,range2) ← aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1 openings1 range1 0#usize
  aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2 openings2 range2 0#usize

theorem value_booleans_polynomial (platform : I1.PlatformWord64)
    (openings openingsOut : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (cz : ∀ q ∈ openings.z.val, CanonQM31 q) (cs : ∀ q ∈ openings.succ_z.val, CanonQM31 q)
    (cx : ∀ q ∈ openings.xor12_z.val, CanonQM31 q)
    (z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ez : ∀ j, j < 16 → (z j).eval x=absQM31 openings.z[j]!)
    (es : ∀ j, j < 16 → (succ j).eval x=absQM31 openings.succ_z[j]!)
    (ex : ∀ j, j < 16 → (xor j).eval x=absQM31 openings.xor12_z[j]!)
    (out : Array aspis_core.field.QM31 33#usize) (success : nativeValueBooleans openings=ok (openingsOut,out)) :
    openingsOut=openings ∧ (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 33 →
      (valueBooleanPolynomial z succ xor j).eval x=absQM31 out[j]! := by
  unfold nativeValueBooleans at success
  obtain ⟨⟨o1,r1⟩,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨⟨o2,r2⟩,h2,success⟩ := I1.bind_returns _ _ _ success
  have czero : ∀ q ∈ (Array.repeat 33#usize aspis_core.field.QM31.ZERO).val, CanonQM31 q :=
    I1.array_repeat_preserves CanonQM31 _ _ qm31_zero_canon
  have ezero : ∀ j, j < 33 → (0 : Polynomial QM31Exact).eval x=
      absQM31 (Array.repeat 33#usize aspis_core.field.QM31.ZERO)[j]! := by
    intro j hj
    simp only [Array.getElem!_Nat_eq,Array.repeat_val,show (33#usize).val=33 from rfl,List.getElem!_replicate,hj,ite_true,absQM31_zero,Polynomial.eval_zero]
  obtain ⟨eo1,c1,e1⟩ := boolean_loop0_polynomial platform openings cz (fun _ => 0) z x ez _ r1 o1 czero ezero h1
  subst o1
  obtain ⟨eo2,c2,e2⟩ := boolean_loop1_polynomial platform openings cs (booleanPrefixPolynomial (fun _ => 0) z 0 10) succ x es r1 r2 o2 c1 e1 h2
  subst o2
  exact boolean_loop2_polynomial platform openings cx
    (booleanPrefixPolynomial (booleanPrefixPolynomial (fun _ => 0) z 0 10) succ 10 10) xor x ex r2 out openingsOut c2 e2 success

#print axioms value_booleans_polynomial
end I3
