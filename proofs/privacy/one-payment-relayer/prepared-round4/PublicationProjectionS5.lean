import PublicationProjectionS5Core
import AspisPrivacyCertificate51P
import AspisPrivacyCertificate62m0
import AspisPrivacyCertificate62t0

/-! The old nonce/replay view remains internal. The visible proof observation
is its deterministic projection. Relayer timing/network metadata is outside
these model types; no serializer extraction is asserted here. -/
noncomputable section
set_option autoImplicit false
namespace PTOP.PublicationProjectionS5
open AspisV8R19.MemoizedProgramLaw AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.decEq

def dropNonce51 (o : AspisPrivacyCertificate51P.Obs51) : PVSim.Causal.GamePublication := o.1.1

theorem publication_v2_is_projection
    (H : PVSim.Prelude.Hash) (g : PVSim.Causal.GamePublication)
    (pub : AspisRR.Public) (variant : PVSim.Prelude.Byte)
    (pv nonce : AspisV8R19.SourceDuplexStep.State)
    (paths : List PTOP.AspisPrivacyCertificate39P.PubPath39) :
    dropNonce51 (AspisPrivacyCertificate51P.obs51 H g pub variant pv nonce paths) = g := rfl

/-- The model's finite-law bridge can use this output without publishing the
nonce-bearing replay list. Erasure preserves terminal tags and refusals. -/
def visibleEmit62 {C D Pi : Type} (s : PVSim.Causal.CallInputs21 C D)
    (publish : PVSim.Causal.Publication → Pi)
    (r : PTOP.AspisPrivacyCertificate62.Trace62 × PVSim.Causal.CallResult21) :
    ComposeTerminal31P.Observation31 Pi :=
  dropReplay (AspisPrivacyCertificate62.emit62 s publish r)

/-- The proof-only result also erases the successful attempt index. -/
def proofOnlyEmit62 {C D Pi : Type} (s : PVSim.Causal.CallInputs21 C D)
    (publish : PVSim.Causal.Publication → Pi)
    (r : PTOP.AspisPrivacyCertificate62.Trace62 × PVSim.Causal.CallResult21) :=
  dropIndex (visibleEmit62 s publish r)

/-- Erase both replay data and the successful attempt index from a raw view. -/
def proofObservation {Pi : Type}
    (o : ComposeTerminal31P.Observation31 (Pi × List (AspisV8R19.DuplexFrames.Bytes × AspisV8R19.SourceDuplexStep.State))) :=
  dropIndex (dropReplay o)

/-- Use the image of the already constructed finite support. This avoids any
extra finiteness assumption on terminal tags. -/
def publicationSupport62 {C D Pi : Type} [Fintype Pi] (s : PVSim.Causal.CallInputs21 C D)
    (store : PVSim.Prelude.Store) (publish : PVSim.Causal.Publication → Pi) :=
  (AspisPrivacyCertificate62.observationSupport62 s store publish).image proofObservation

abbrev PublishedObs62 {C D Pi : Type} [Fintype Pi] (s : PVSim.Causal.CallInputs21 C D)
    (store : PVSim.Prelude.Store) (publish : PVSim.Causal.Publication → Pi) :=
  ↥(publicationSupport62 s store publish)

/-- The exact finite observer carrier used in the headline is projected by val. -/
def projectObs62 {C D Pi : Type} [Fintype Pi] (s : PVSim.Causal.CallInputs21 C D)
    (store : PVSim.Prelude.Store) (publish : PVSim.Causal.Publication → Pi)
    (o : AspisPrivacyCertificate62.Obs62 s store publish) : PublishedObs62 s store publish :=
  ⟨proofObservation o.val, Finset.mem_image.mpr ⟨o.val,o.property,rfl⟩⟩

theorem project_encodeObs62 {C D Pi : Type} [Fintype Pi] (s : PVSim.Causal.CallInputs21 C D)
    (store : PVSim.Prelude.Store) (publish : PVSim.Causal.Publication → Pi)
    (o : ComposeTerminal31P.Observation31 (Pi × List (AspisV8R19.DuplexFrames.Bytes × AspisV8R19.SourceDuplexStep.State)))
    (supported : o ∈ AspisPrivacyCertificate62.observationSupport62 s store publish) :
    (projectObs62 s store publish (AspisPrivacyCertificate62.encodeObs62 s store publish o)).val =
      proofObservation o := by
  change proofObservation (AspisPrivacyCertificate62.encodeObs62 s store publish o).val = _
  rw [AspisPrivacyCertificate62.encodeObs_val62 s store publish o supported]

#print axioms projectObs62
#print axioms project_encodeObs62
#print axioms proofOnlyEmit62
#print axioms dropNonce51
#print axioms publication_v2_is_projection
#print axioms visibleEmit62
end PTOP.PublicationProjectionS5
