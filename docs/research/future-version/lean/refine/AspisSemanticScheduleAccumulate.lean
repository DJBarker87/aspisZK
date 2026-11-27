import AspisSemanticScheduleSetup
import AspisSemanticPackedWindow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
attribute [local irreducible] scheduleInitialValues scheduleAbsorptionValues

/-- Complete emitted schedule accumulation at the exact two native windows. -/
theorem add_schedule_refines (contract : AspisContracts.TrustedStd.rangeClone)
    (pub : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (packed : Array aspis_core.field.QM31 24#usize)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    ∃ out, add_schedule_lanes packed pub o s = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=
        (absQM31 (arrayAt packed j)+packedWindow (List.ofFn (scheduleInitialValues pub.variant o s)) 0 j.val)+
          packedWindow (List.ofFn (scheduleAbsorptionValues pub.variant o s)) 16 j.val) := by
  have bound0 : (0#usize).val+(16#usize).val≤96 := by scalar_tac
  have bound16 : (16#usize).val+(16#usize).val≤96 := by scalar_tac
  have nonempty : 0<(16#usize).val := by scalar_tac
  obtain ⟨a,b,hab,ca,cb,ea,eb⟩ := initial_absorption_refines contract pub o s ch cl cz
  obtain ⟨packed1,h1,c1,e1⟩ := add_preweighted_refines a packed 0#usize
    bound0 nonempty ca cp
  obtain ⟨out,h2,c2,e2⟩ := add_preweighted_refines b packed1 16#usize
    bound16 nonempty cb c1
  refine ⟨out,?_,c2,?_⟩
  · simp only [add_schedule_lanes,hab,uncurry,h1,h2,bind_ok]
  · intro j
    rw [e2,e1,preweighted_group_window,preweighted_group_window]
    simp only [show (0#usize).val=0 from by scalar_tac,show (16#usize).val=16 from by scalar_tac]
    have ealist := congrArg List.ofFn (funext ea)
    have eblist := congrArg List.ofFn (funext eb)
    exact congrArg₂ (fun xs ys => (absQM31 (arrayAt packed j)+packedWindow xs 0 j.val)+
      packedWindow ys 16 j.val) ealist eblist

#print axioms add_schedule_refines
end AspisRefine.Semantic
