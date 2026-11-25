import I3ProjectedCellGeneric
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem projected_generic_four_groups (platform : I1.PlatformWord64)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (internal : SixteenQ) (leading full : FourQ) (weights : ThreePrepared)
    (preparedBlock : aspis_core.field.PreparedQm31Multiplier)
    (ci : ∀ q ∈ internal.val, CanonQM31 q) (cs : ∀ q ∈ openings.succ_z.val, CanonQM31 q)
    (cl : ∀ q ∈ leading.val, CanonQM31 q) (cf : ∀ q ∈ full.val, CanonQM31 q)
    (ps pi pl pf w : Nat → Polynomial QM31Exact) (block : Polynomial QM31Exact) (x : QM31Exact)
    (es : ∀ i, i < 16 → (ps i).eval x=absQM31 openings.succ_z[i]!)
    (ei : ∀ i, i < 16 → (pi i).eval x=absQM31 internal[i]!)
    (el : ∀ g : Fin 4, (pl g.val).eval x=absQM31 leading[g.val]!)
    (ef : ∀ g : Fin 4, (pf g.val).eval x=absQM31 full[g.val]!)
    (hw : ∀ k : Fin 3, PreparedQ weights[k.val]! ((w k.val).eval x))
    (hb : PreparedQ preparedBlock (block.eval x)) (out : FourQ)
    (success : core.array.from_fn 4#usize
      aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      (openings,internal,preparedBlock,weights,leading,full)=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ g : Fin 4,
      absQM31 out[g.val]! = (projectedResidualPolynomial ps pi pl pf w block g.val).eval x := by
  have read := I2.from_fn_indexed 4#usize
    aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (fun i q => CanonQM31 q ∧ absQM31 q=(projectedResidualPolynomial ps pi pl pf w block i).eval x)
    (fun c => c=(openings,internal,preparedBlock,weights,leading,full))
    (openings,internal,preparedBlock,weights,leading,full) out rfl (by
      intro c i q c' hc hi hcall
      subst c
      obtain ⟨hc',cq,eq⟩ := projected_cell_generic_polynomial platform openings internal leading full weights preparedBlock
        i hi ci cs cl cf ps pi pl pf w block x es ei el ef hw hb q c' hcall
      exact ⟨⟨cq,eq⟩,hc'⟩) success
  refine ⟨?_,fun g => (read g.val g.isLt).2⟩
  apply array_all_from_read out CanonQM31
  intro g
  exact (read g.val g.isLt).1

#print axioms projected_generic_four_groups
end I3
