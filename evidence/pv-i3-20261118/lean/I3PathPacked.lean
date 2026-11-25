import I3PreweightedReadback
import I3PathReadback
import I3HighRangesReadback
import I3ArrayIndexPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def pathSelectorPolynomial (high low : Nat → Polynomial QM31Exact) :=
  highRangePolynomial high 57 6*(low 1+low 5+low 9+low 13)

def pathPackedPolynomial (high low p ps old : Nat → Polynomial QM31Exact) :=
  preweightedPolynomial old (pathPrefixPolynomial (pathSelectorPolynomial high low) (p 0) p ps 8) 32 17

theorem path_packed_polynomial (platform : I1.PlatformWord64) (cloneRow : StdRangeCloneUsize19)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (before out : Array aspis_core.field.QM31 24#usize)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (cz : ∀ q ∈ openings.z.val, CanonQM31 q) (ct : ∀ q ∈ openings.succ_z.val, CanonQM31 q)
    (cb : ∀ q ∈ before.val, CanonQM31 q) (high low p ps old : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ j, j < 64 → (high j).eval x=absQM31 selectors.high[j]!)
    (el : ∀ j, j < 16 → (low j).eval x=absQM31 selectors.low[j]!)
    (ez : ∀ j, j < 16 → (p j).eval x=absQM31 openings.z[j]!)
    (et : ∀ j, j < 16 → (ps j).eval x=absQM31 openings.succ_z[j]!)
    (eo : ∀ j, j < 24 → (old j).eval x=absQM31 before[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_path_lanes before openings selectors=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 24 → (pathPackedPolynomial high low p ps old j).eval x=absQM31 out[j]! := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_path_lanes at success
  simp only [lift,bind_ok] at success
  obtain ⟨highSum,hhighSum,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,hq1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q5,hq5,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨s0,hs0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q9,hq9,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨s1,hs1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q13,hq13,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨s2,hs2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨selector,hselector,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨path,hpath,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨cHigh,eHigh0⟩ := sum_high_polynomial cloneRow selectors _ highSum ch (by
    intro r hr
    simp only [Array.to_slice,Slice.from_val,Array.make_val,List.mem_cons,List.not_mem_nil,or_false] at hr
    subst r
    decide +kernel) high x eh hhighSum
  have eHigh : absQM31 highSum=(highRangePolynomial high 57 6).eval x := by
    simpa [highRangesPolynomial,rangeAt,Array.to_slice,Slice.from_val,Finset.sum_range_succ] using eHigh0
  obtain ⟨c1,e1⟩ := selector_index_polynomial selectors.low cl low x el 1#usize (by decide) q1 hq1
  obtain ⟨c5,e5⟩ := selector_index_polynomial selectors.low cl low x el 5#usize (by decide) q5 hq5
  obtain ⟨c9,e9⟩ := selector_index_polynomial selectors.low cl low x el 9#usize (by decide) q9 hq9
  obtain ⟨c13,e13⟩ := selector_index_polynomial selectors.low cl low x el 13#usize (by decide) q13 hq13
  obtain ⟨cs0,es0⟩ := qm31_add_polynomial q1 q5 s0 c1 c5 (low 1) (low 5) x e1 e5 hs0
  obtain ⟨cs1,es1⟩ := qm31_add_polynomial s0 q9 s1 cs0 c9 (low 1+low 5) (low 9) x es0 e9 hs1
  obtain ⟨cs2,es2⟩ := qm31_add_polynomial s1 q13 s2 cs1 c13 (low 1+low 5+low 9) (low 13) x es1 e13 hs2
  obtain ⟨csel,esel⟩ := qm31_mul_polynomial highSum s2 selector cHigh cs2 (highRangePolynomial high 57 6)
    (low 1+low 5+low 9+low 13) x eHigh es2 hselector
  obtain ⟨cp,ep⟩ := path_lanes_polynomial platform selector openings csel cz ct (pathSelectorPolynomial high low) p ps x esel ez et path hpath
  exact add_preweighted_polynomial platform before out 32#usize path (by decide) (by decide) cp cb
    (pathPrefixPolynomial (pathSelectorPolynomial high low) (p 0) p ps 8) old x ep eo success

theorem pathSelectorPolynomial_degree (high low : Nat → Polynomial QM31Exact)
    (hh : ∀ j, (high j).natDegree ≤ 1) (hl : ∀ j, (low j).natDegree ≤ 1) :
    (pathSelectorPolynomial high low).natDegree ≤ 2 := by
  have h0 := (Polynomial.natDegree_add_le _ _).trans (max_le (hl 1) (hl 5))
  have h1 := (Polynomial.natDegree_add_le _ _).trans (max_le h0 (hl 9))
  have h2 := (Polynomial.natDegree_add_le _ _).trans (max_le h1 (hl 13))
  have hhigh := highRangePolynomial_degree high 57 6 1 hh
  exact Polynomial.natDegree_mul_le.trans (by omega)

theorem pathPackedPolynomial_degree (high low p ps old : Nat → Polynomial QM31Exact)
    (hh : ∀ j, (high j).natDegree ≤ 1) (hl : ∀ j, (low j).natDegree ≤ 1)
    (hp : ∀ j, (p j).natDegree ≤ 1) (hs : ∀ j, (ps j).natDegree ≤ 10)
    (ho : ∀ j, (old j).natDegree ≤ 26) (j : Nat) : (pathPackedPolynomial high low p ps old j).natDegree ≤ 26 := by
  apply preweightedPolynomial_degree
  · exact ho
  · intro k
    exact (pathPrefixPolynomial_degree _ _ _ _ (pathSelectorPolynomial_degree high low hh hl) (hp 0) hp hs 8 k).trans (by decide)

#print axioms path_packed_polynomial
#print axioms pathPackedPolynomial_degree
end I3
