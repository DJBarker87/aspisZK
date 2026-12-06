import I3PreparedProductsReadback
import I3PackGroupPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def projectedPredictedGeneric (pi pl pf : Nat → Polynomial QM31Exact) (group k : Nat) : Polynomial QM31Exact :=
  match k with
  | 0 => pl group
  | 1 => pf group
  | _ => towerPackPolynomial pi (4*group)

def projectedResidualPolynomial (ps pi pl pf w : Nat → Polynomial QM31Exact)
    (block : Polynomial QM31Exact) (group : Nat) : Polynomial QM31Exact :=
  block*preparedProductsPolynomial w (fun k => towerPackPolynomial ps (4*group)-projectedPredictedGeneric pi pl pf group k)

abbrev ProjectedPoseidonClosure := aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure

theorem projected_cell_generic_polynomial (platform : I1.PlatformWord64)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (internal : SixteenQ) (leading full : FourQ) (weights : ThreePrepared)
    (preparedBlock : aspis_core.field.PreparedQm31Multiplier) (group : Usize) (hg : group.val < 4)
    (ci : ∀ q ∈ internal.val, CanonQM31 q) (cs : ∀ q ∈ openings.succ_z.val, CanonQM31 q)
    (cl : ∀ q ∈ leading.val, CanonQM31 q) (cf : ∀ q ∈ full.val, CanonQM31 q)
    (ps pi pl pf w : Nat → Polynomial QM31Exact) (block : Polynomial QM31Exact) (x : QM31Exact)
    (es : ∀ i, i < 16 → (ps i).eval x=absQM31 openings.succ_z[i]!)
    (ei : ∀ i, i < 16 → (pi i).eval x=absQM31 internal[i]!)
    (el : ∀ g : Fin 4, (pl g.val).eval x=absQM31 leading[g.val]!)
    (ef : ∀ g : Fin 4, (pf g.val).eval x=absQM31 full[g.val]!)
    (hw : ∀ k : Fin 3, PreparedQ weights[k.val]! ((w k.val).eval x))
    (hb : PreparedQ preparedBlock (block.eval x)) (out : aspis_core.field.QM31) (capture : ProjectedPoseidonClosure)
    (success : aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      (openings,internal,preparedBlock,weights,leading,full) group=ok (out,capture)) :
    capture=(openings,internal,preparedBlock,weights,leading,full) ∧ CanonQM31 out ∧
      absQM31 out=(projectedResidualPolynomial ps pi pl pf w block group.val).eval x := by
  unfold aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut at success
  simp only [uncurry_apply_pair,lift,bind_ok] at success
  obtain ⟨st,hst,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨target,htarget,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨si,hsi,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨packedInternal,hip,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨ql,hql,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨d0,hd0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨qf,hqf,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨d1,hd1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨d2,hd2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨sum,hsum,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨value,hvalue,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  obtain ⟨ct,et⟩ := pack_group_polynomial platform openings.succ_z group hg st target cs ps x es hst htarget
  obtain ⟨cip,eip⟩ := pack_group_polynomial platform internal group hg si packedInternal ci _ x ei hsi hip
  have cql := I1.array_index_preserves CanonQM31 leading cl group ql hql
  have cqf := I1.array_index_preserves CanonQM31 full cf group qf hqf
  obtain ⟨cd0,ed0⟩ := returned_total (qm31_sub_refines target ql ct cql) hd0
  obtain ⟨cd1,ed1⟩ := returned_total (qm31_sub_refines target qf ct cqf) hd1
  obtain ⟨cd2,ed2⟩ := returned_total (qm31_sub_refines target packedInternal ct cip) hd2
  have eq0 := I2.index_read leading group ql hql
  have eq1 := I2.index_read full group qf hqf
  have cd : ∀ q ∈ (Array.make 3#usize [d0,d1,d2]).val, CanonQM31 q := by
    intro q hq
    simp only [Array.make_val,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have ed : ∀ k : Fin 3,
      (towerPackPolynomial ps (4*group.val)-projectedPredictedGeneric pi pl pf group.val k.val).eval x=
        absQM31 (Array.make 3#usize [d0,d1,d2])[k.val]! := by
    intro k
    fin_cases k
    · simp only [Polynomial.eval_sub,projectedPredictedGeneric,←et,el ⟨group.val,hg⟩,←eq0]
      simpa [Array.getElem!_Nat_eq] using ed0.symm
    · simp only [Polynomial.eval_sub,projectedPredictedGeneric,←et,ef ⟨group.val,hg⟩,←eq1]
      simpa [Array.getElem!_Nat_eq] using ed1.symm
    · simp only [Polynomial.eval_sub,projectedPredictedGeneric,←et,←eip]
      simpa [Array.getElem!_Nat_eq] using ed2.symm
  obtain ⟨csum,esum⟩ := qm31_prepared_products_polynomial weights (Array.make 3#usize [d0,d1,d2])
    (w) (fun k => towerPackPolynomial ps (4*group.val)-projectedPredictedGeneric pi pl pf group.val k)
    x cd hw ed sum hsum
  obtain ⟨co,eo⟩ := returned_total (prepared_qm31_mul preparedBlock (block.eval x) hb sum csum) hvalue
  refine ⟨rfl,co,?_⟩
  rw [eo,esum]
  simp only [projectedResidualPolynomial,Polynomial.eval_mul]

#print axioms projected_cell_generic_polynomial
end I3
