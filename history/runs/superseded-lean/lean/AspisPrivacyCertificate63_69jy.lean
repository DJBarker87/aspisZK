import AspisPrivacyCertificate63_69iz
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62 semanticProgram35 backbone21 paddingAt14m
/-- The ORIGINAL semantic prefix supplies the entry state of every reached
arithmetic prefix, with its exact 15-row rail and attempt attachment. -/
theorem arithmetic_prefix_rail69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck_added : publicPrecheck21 s = true)
    (k : Nat) (target : Store)
    (reached_added : Reached35 (sourceHash35 s store cut tape sigma) s 8 0 store k target)
    (q : ArithmeticPrefix35 (sourceHash35 s store cut tape sigma) s k target) :
    ∃ p : SemanticRail36s (sourceHash35 s store cut tape sigma) s store (sourceWhole35 s store cut tape sigma),
      p.attempt = k ∧ p.cap = 15 ∧
      q.material.semantic.state = railBefore35 (sourceHash35 s store cut tape sigma)
        (semanticRoot36s p) (semanticRail35 p.messages) 15 := by
  let H := sourceHash35 s store cut tape sigma
  obtain ⟨ready,sem,accepted_added,success_added,material_added⟩ := arithmetic_material_data35 H s k target q
  obtain ⟨source⟩ := prelude_source35 H _ s.publicInput ready accepted_added
  let root := sourceSemanticRoot35 H (attemptData7 (backbone21 s).data k target) s.publicInput ready source
  let messages := Semantic.payloads sem.c2 ((backbone21 s).maskSum (restrictReady ready) sem.helper)
  have domain_added : RailDomain35 H (sourceWhole35 s store cut tape sigma) root (semanticRail35 messages) 15 ∧
      sem.state = railBefore35 H root (semanticRail35 messages) 15 := by
    exact source_fixed_semantic_domain35 s store cut tape sigma precheck_added
      k target reached_added ready source accepted_added sem success_added
  let p : SemanticRail36s H s store (sourceWhole35 s store cut tape sigma) :=
    ⟨k,target,reached_added,ready,source,accepted_added,
      Semantic.payloads sem.c2 ((backbone21 s).maskSum (restrictReady ready) sem.helper),
      15,by omega,fun i ib => semantic_prefix_payload_width35 _ _ i ib,domain_added.1⟩
  refine ⟨p,rfl,rfl,?_⟩
  have state_added : q.material.semantic.state = sem.state := congrArg (fun m : Material4 => m.semantic.state) material_added
  exact state_added.trans domain_added.2

#print axioms arithmetic_prefix_rail69
end PTOP.AspisPrivacyCertificate62
