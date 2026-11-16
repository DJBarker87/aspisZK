import AspisSemanticScheduleModel
import AspisSemanticPoseidonOracle
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.SemSource.selAt

/-- Actual Poseidon selector adapter, retaining the source's 57-high sum. -/
theorem poseidon_selectors_refines (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (s : Selectors) (ch : ∀ j, CanonQM31 (arrayAt s.high j))
    (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ ps, poseidon_selectors s=.ok ps ∧ CanonQM31 ps.block ∧
      (∀ j, CanonQM31 (arrayAt ps.local j)) ∧
      absQM31 ps.block=highSum s 0 57 ∧ ps.local=s.low := by
  obtain ⟨block,hb,cb,eb⟩ := sum_high_one_refines ContractClone s 0#usize 57#usize (by scalar_tac) ch
  refine ⟨⟨block,s.low⟩,?_,cb,cl,?_,rfl⟩
  · simpa only [poseidon_selectors,lift,bind_ok,hb]
  · simpa only [show (0#usize).val=0 from by scalar_tac,
      show (57#usize).val=57 from by scalar_tac,Nat.sub_zero] using eb

#print axioms poseidon_selectors_refines
end AspisRefine.Semantic
