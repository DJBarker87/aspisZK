import AspisPrivacyCertificate63_69iq
import AspisPrivacyCertificate63_69ir
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Complete actual producer-coordinate attachment for every original
prefix semantic row and raw phase. Graph, domain and singleton-window
suppliers are discharged internally; no operand equality is assumed. -/
theorem native_semantic_row_window_producer_address69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (p : SemanticRail36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (row : Nat) (bound_added : row < p.cap) (phase : Fin 3)
    (i : Fin 28423216) (e : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some e)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    (u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length
      (rawPhase36s (nativeHash68 s0 store x u) (semanticAbsorb36s p row) phase)) ↔
      e.1.2 = railOperandAddress69 (nativeHash68 s0 store x u) (semanticRoot36s p)
        (semanticRail35 p.messages) row phase := by
  have operand_added := semantic_row_operand_address69 (s := withCoins50 s0 (jointCoins62 u)) guard_added p row bound_added phase
  rw [(withCoins_public50 s0 (jointCoins62 u)).1] at operand_added
  exact native_whole_window_producer_address69 s0 store publish0 x u guard_added good_added
    _ _ operand_added.1 operand_added.2 i e read_added producer_added

/-- Complete actual producer-coordinate attachment for every original
opening rail row and raw phase, with the row-zero start retained. -/
theorem native_opening_row_window_producer_address69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (p : OpeningRowPoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (i : Fin 28423216) (e : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some e)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    (u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length (openingPointAddress36s p)) ↔
      e.1.2 = railOperandAddress69 (nativeHash68 s0 store x u)
        (OpeningFrame5.start (withCoins50 s0 (jointCoins62 u)).variant p.rail.source.semanticState).address
        (openingRail35 p.rail.messages) p.row p.phase := by
  have operand_added := opening_row_operand_address69 (s := withCoins50 s0 (jointCoins62 u)) guard_added p
  rw [(withCoins_public50 s0 (jointCoins62 u)).1] at operand_added
  exact native_whole_window_producer_address69 s0 store publish0 x u guard_added good_added
    _ _ operand_added.1 operand_added.2 i e read_added producer_added
#print axioms native_semantic_row_window_producer_address69
#print axioms native_opening_row_window_producer_address69
end PTOP.AspisPrivacyCertificate62
