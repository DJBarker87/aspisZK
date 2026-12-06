import AspisPrivacyCertificate63_69ip
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Every prefix semantic row has its exact canonical rail predecessor,
in the original source domain, at all three raw phases. -/
theorem semantic_row_operand_address69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (guard_added : sourcePublicCheck s.publicInput = true)
    (p : SemanticRail36s H s store domain) (i : Nat) (bound_added : i < p.cap) (phase : Fin 3) :
    railOperandAddress69 H (semanticRoot36s p) (semanticRail35 p.messages) i phase ∈ domain ∧
      windows56 s.publicInput.pubBytes.length (rawPhase36s H (semanticAbsorb36s p i) phase) =
        [H (railOperandAddress69 H (semanticRoot36s p) (semanticRail35 p.messages) i phase)] := by
  have core_added := rail_operand_address69 H domain (semanticRoot36s p) (semanticRail35 p.messages)
    p.cap p.reads (semantic_hstate56 p.messages) i bound_added phase
  refine ⟨core_added.1,?_⟩
  have shape_added : Shape35 s.publicInput.pubBytes.length (rawPhaseKind36s (semanticKind35 i) phase)
      (rawPhase36s H (semanticAbsorb36s p i) phase) :=
    prefix_point_shape36s H s store domain (.row p i bound_added phase)
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added,
    winOff_rawPhase56 _ _ (winOff_semanticKind56 _ i) phase]
  simp only [Option.toList_some,List.map_cons,List.map_nil]
  exact congrArg (fun st : State => [st]) core_added.2

/-- Every original opening rail row has its exact canonical predecessor,
including its start at row zero and both nonabsorb phases. -/
theorem opening_row_operand_address69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (guard_added : sourcePublicCheck s.publicInput = true)
    (p : OpeningRowPoint36s H s store domain) :
    railOperandAddress69 H (OpeningFrame5.start s.variant p.rail.source.semanticState).address
      (openingRail35 p.rail.messages) p.row p.phase ∈ domain ∧
      windows56 s.publicInput.pubBytes.length (openingPointAddress36s p) =
        [H (railOperandAddress69 H (OpeningFrame5.start s.variant p.rail.source.semanticState).address
          (openingRail35 p.rail.messages) p.row p.phase)] := by
  have core_added := rail_operand_address69 H domain
    (OpeningFrame5.start s.variant p.rail.source.semanticState).address (openingRail35 p.rail.messages)
    p.rail.cap p.rail.reads (opening_hstate56 p.rail.messages) p.row p.bound p.phase
  refine ⟨core_added.1,?_⟩
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1
    (opening_point_shape36s H s store domain p)]
  unfold openingPointKind36s
  rw [winOff_rawPhase56 _ _ (winOff_openingKind56 _ _) p.phase]
  simp only [Option.toList_some,List.map_cons,List.map_nil]
  exact congrArg (fun st : State => [st]) core_added.2
#print axioms semantic_row_operand_address69
#print axioms opening_row_operand_address69
end PTOP.AspisPrivacyCertificate62
