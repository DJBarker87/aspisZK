import AspisPrivacyCertificate63_70gu
import AspisPrivacyCertificate63_70fh

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 semanticProgram35 backbone21 paddingAt14m


/-- Assembly join missing at semantic row14: a reached arithmetic prefix
retains its original fifteen-row semantic rail and its endpoint. -/
theorem arithmetic_entry_rail70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck_added : publicPrecheck21 s = true)
    (k : Nat) (target : Store)
    (reached_added : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (q : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s k target) :
    ∃ p : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma),
      p.attempt = k ∧ p.cap = 15 ∧ q.material.semantic.state =
        railBefore35 (sourceHash35 s store cut u sigma) (semanticRoot36s p) (semanticRail35 p.messages) 15 := by
  let H := sourceHash35 s store cut u sigma
  obtain ⟨ready,sem,accepted,success,material⟩ := arithmetic_material_data35 H s k target q
  obtain ⟨source⟩ := prelude_source35 H _ s.publicInput ready accepted
  have domain_added := source_fixed_semantic_domain35 s store cut u sigma precheck_added
    k target reached_added ready source accepted sem success
  let p : SemanticRail36s H s store (sourceWhole35 s store cut u sigma) :=
    ⟨k,target,reached_added,ready,source,accepted,
      Semantic.payloads sem.c2 ((backbone21 s).maskSum (restrictReady ready) sem.helper),
      15,by omega,fun i ib => semantic_prefix_payload_width35 _ _ i ib,domain_added.1⟩
  exact ⟨p,rfl,rfl,(congrArg (fun m : Material4 => m.semantic.state) material).trans domain_added.2⟩

/-- A semantic advance reaches arithmetic entry only at row14 in the
same attempt. The original endpoint is supplied internally. -/
theorem semantic_advance_arith_entry70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (i : Nat) (bound_added : i < p.cap)
    (k : Nat) (target : Store)
    (reached_added : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (q : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s k target)
    (value_added : sourceHash35 s store cut u sigma
      (advanceInput (sourceHash35 s store cut u sigma (semanticAbsorb36s p i))) = q.material.semantic.state) :
    p.attempt = k ∧ i = 14 := by
  obtain ⟨rail,attempt_added,cap_added,state_added⟩ := arithmetic_entry_rail70 s store cut u sigma precheck_added
    k target reached_added q
  have keys := semantic_advance_successor70 s store cut u sigma guard_added precheck_added safe_added p rail i 15
    bound_added (by omega) (value_added.trans state_added)
  exact ⟨keys.1.trans attempt_added,by omega⟩

#print axioms arithmetic_entry_rail70
#print axioms semantic_advance_arith_entry70
end PTOP.AspisPrivacyCertificate62
