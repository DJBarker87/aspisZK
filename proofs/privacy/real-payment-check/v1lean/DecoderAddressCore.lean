import EmitPositionAddress
import DecoderRun
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62.AdaptiveDecoder
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeMemo29P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
attribute [local irreducible] gameTree62 guarded33 honestCallGuarded21 Finset.univ Fintype.card S57 fresh
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- All decoder-visible bytes of a fresh local observation belong to AD57. -/
theorem fresh_output_address {C D Pi : Type} (s : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (c : PC50) (u : Fin 28423216 → State)
    (sigma : ↥(S57 s store) → State) :
    ∀ pair : Bytes × State, pair ∈ outputReads62 (runRaw s store publish0 c u sigma).output → pair.1 ∈ AD57 s store := by
  obtain ⟨r,hr,_,hout⟩ := fresh_extended62 s store publish0 c sigma u
  intro pair hp
  unfold runRaw at hp
  rw [hout] at hp
  apply emit_pos_address (withCoins50 s c) publish0 (AD57 s store) (S57 s store)
    (enc57 s store) sigma _ _ _ _ r hr _ pair hp
  rw [erase_honest38]
  exact (source_cover35 (withCoins50 s c) store).trans (sourceAddresses_sub57 s store c)

#print axioms fresh_output_address
end PTOP.AspisPrivacyCertificate62.AdaptiveDecoder
