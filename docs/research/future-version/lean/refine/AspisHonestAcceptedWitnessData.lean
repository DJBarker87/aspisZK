import AspisHonestFinalPairs
import AspisHonestWitnessPayloads
import AspisDigTransport

/-! Transparent data of the intended accepted model run. No acceptance flag
or check is stored in these definitions. Node slots remain ordinary byte data. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestAcceptedWitnessData
open AspisR1 AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestRestoredFoldChecks HonestRestoredFunctionals
open HonestCausalSchedule
attribute [local instance] Classical.propDecidable
attribute [local irreducible] HonestFrozenRoots.roots

abbrev c1 (d : HonestSpend.Data) := HonestWordPacking.c1 (w1 d)
abbrev c2 (d : HonestSpend.Data) := HonestWordPacking.c2 (w2 d)
abbrev folded (d : HonestSpend.Data) := HonestWordPacking.folded (wV d)
abbrev salts : Nat → Nat → State := fun _ _ => 0
abbrev roots (d : HonestSpend.Data) := HonestFrozenRoots.roots H (c1 d) (c2 d) (folded d) salts
abbrev semantic (d : HonestSpend.Data) :=
  HonestStoredRoots.setRoot (HonestSemanticTerminal.payloads d 0) (roots d 1)
abbrev opening (d : HonestSpend.Data) :=
  HonestStoredRoots.setFoldedRoot (openingData d zeroCS 0) (roots d 2)

abbrev stored (d : HonestSpend.Data)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) :=
  HonestStoredRoots.result (roots d 0) (roots d 1) (roots d 2)
    (HonestSemanticTerminal.payloads d 0) (openingData d zeroCS 0)
    (c1 d) (c2 d) (folded d) salts n0 n1 n2 (HonestFinalPairs.pairs d)

abbrev proof (d : HonestSpend.Data)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) :=
  HonestCausalSchedule.proof (semantic d) (roots d 0) (w1 d) (w2 d) (wV d)
    (HonestCertificate.tail (HonestFinalPairs.pairs d) (HonestStoredAlignment.rowTail (stored d n0 n1 n2)))

/-- Corrected public carrier, full stored bytes, and causal message family. -/
def input (d : HonestSpend.Data)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) : OraclePortStoredExperimentC4.Input :=
  ⟨HonestPublic.protocolPublic d,proof d n0 n1 n2,(stored d n0 n1 n2).wire⟩

abbrev run (D : LiteralByteProtocol.Decoder) (d : HonestSpend.Data)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) :=
  AspisR33.transcriptR33 (AspisR33.pr D) (stored d n0 n1 n2).wire H
    (HonestPublic.protocolPublic d) (proof d n0 n1 n2) 40

abbrev data (d : HonestSpend.Data)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) :=
  HonestRestoredMatching.data (roots d 0) (semantic d) (opening d)
    (c1 d) (c2 d) (folded d) salts n0 n1 n2 (HonestFinalPairs.pairs d) HonestMergedOrder.queries

theorem semantic_eq (d : HonestSpend.Data) : semantic d = HonestSemanticTerminal.payloads d (roots d 1) :=
  HonestWitnessPayloads.semantic_root ..

theorem opening_eq (d : HonestSpend.Data) : opening d = openingData d zeroCS (roots d 2) :=
  HonestWitnessPayloads.folded_root ..

#print axioms semantic_eq
#print axioms opening_eq
end AspisRefine.HonestAcceptedWitnessData
