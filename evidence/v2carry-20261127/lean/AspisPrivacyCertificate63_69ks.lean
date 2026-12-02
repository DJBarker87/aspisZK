import AspisPrivacyCertificate63_69kr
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
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- The ORIGINAL opening START consumes its exact arithmetic final state. -/
theorem opening_start_window69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (guard_added : sourcePublicCheck s.publicInput = true) (p : OpenedAttempt36s H s store) :
    windows56 s.publicInput.pubBytes.length (OpeningFrame5.start s.variant p.semanticState).address = [p.semanticState] := by
  rw [windows_of_kind56 _ _ .openingStart (public_guard35 s.publicInput guard_added).1
    (opening_start_shape35 s.publicInput.pubBytes.length p.semanticState s.variant)]
  simp only [winOff56,Option.toList_some,List.map_cons,List.map_nil]
  exact congrArg (fun st : State => [st]) (opening_start_read56 s.variant p.semanticState)

/-- The ORIGINAL completed arithmetic row 26 supplies opening START's
predecessor point, source domain and exact state equation. -/
theorem opening_start_operand_point69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck_added : publicPrecheck21 s = true)
    (p : OpenedAttempt36s (sourceHash35 s store cut tape sigma) s store) :
    ∃ q : ArithPoint36s (sourceHash35 s store cut tape sigma) s store,
      arithPointAddress36s q ∈ sourceWhole35 s store cut tape sigma ∧
      arithPointSite36s q = (p.attempt,.semantic 26 2) ∧
      p.semanticState = sourceHash35 s store cut tape sigma (arithPointAddress36s q) := by
  let H := sourceHash35 s store cut tape sigma
  obtain ⟨a,complete_added,state_added⟩ := opening_arithmetic_state35 H s p.attempt p.target
    p.material p.context p.seed p.semanticState p.opened
  let rows := arithmeticRows35 H s p.attempt p.target a
  have length_added : rows.length = 12 := arithmetic_rows_complete_length35 H s p.attempt p.target a complete_added
  have bound_added : 11 < rows.length := by omega
  let w := rows[11]'bound_added
  have read_added : rows[11]? = some w := List.getElem?_eq_getElem bound_added
  let q : ArithPoint36s H s store := ⟨p.attempt,p.target,p.reached,a,11,w,read_added,⟨2,by omega⟩⟩
  have member_added := List.mem_of_getElem? read_added
  have domain_added := source_arithmetic_rows_domain35 s store cut tape sigma precheck_added
    p.attempt p.target p.reached a w member_added
  have answers_added := row_chain_answers35 s.publicInput H 15 _ _
    (arithmetic_rows_chain35 H s p.attempt p.target a) w member_added
  have end_added := arithmetic_rows_complete_end35 H s p.attempt p.target a complete_added
  have last_added := row_end_last69 a.material.semantic.state rows 11 w length_added read_added
  exact ⟨q,domain_added.2,rfl,state_added.trans (end_added.symm.trans (last_added.trans answers_added.2.2))⟩
#print axioms opening_start_window69
#print axioms opening_start_operand_point69
end PTOP.AspisPrivacyCertificate62
