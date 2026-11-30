import V1PublicView
import V1SubtypeCarrier
import AspisPrivacyCertificate62t0

/- PROVENANCE: mirrors and generalizes the union construction in codex/pv-ms-carriers-20261130,
commit 69f34ad11e92f1aa5d25522caec68ea5141f429a, evidence/ms-carriers-20261130/lean/AdaptiveAspisStatement.lean, sha256 fef4ee8a220414bfbad90cbf1913f8c8c3f35736150d01950cc88f92f56fc985.
No imported object or source module from that branch is used. -/
noncomputable section
open Classical
set_option pp.fullNames true
namespace V1Close
open PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] Finset.univ
attribute [-instance] Subtype.instDecidableEq

variable {C D W : Type} [Fintype W]

/-- `build` is fixed protocol data, enumerating ALL witnesses from the public
view. The selected witness is not an argument to this carrier. Instantiating
build with I52 and proving its normalization remains an explicit obligation. -/
def publicAddressUnion (build : PublicView → W → CallInputs21 C D) (v : PublicView) : Finset Bytes :=
  Finset.univ.biUnion (fun w => AD57 (build v w) v.walletLocal.store)

def publicObservationUnion {Pi : Type} (build : PublicView → W → CallInputs21 C D)
    (v : PublicView) (publish0 : Publication → Pi) :
    Finset (Observation31 (Pi × List (Bytes × State))) :=
  Finset.univ.biUnion (fun w => observationSupport62 (build v w) v.walletLocal.store publish0)

abbrev PublicAddress (build : PublicView → W → CallInputs21 C D) (v : PublicView) :=
  ↥(publicAddressUnion build v)

abbrev PublicObservation {Pi : Type} (build : PublicView → W → CallInputs21 C D)
    (v : PublicView) (publish0 : Publication → Pi) := ↥(publicObservationUnion build v publish0)

def addressIn (build : PublicView → W → CallInputs21 C D) (v : PublicView)
    (w : W) (b : ↥(AD57 (build v w) v.walletLocal.store)) : PublicAddress build v :=
  ⟨b.val, Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, b.property⟩⟩

def observationIn {Pi : Type} (build : PublicView → W → CallInputs21 C D)
    (v : PublicView) (publish0 : Publication → Pi) (w : W)
    (o : Obs62 (build v w) v.walletLocal.store publish0) : PublicObservation build v publish0 :=
  ⟨o.val, Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, o.property⟩⟩

theorem addressIn_value (build : PublicView → W → CallInputs21 C D) (v : PublicView)
    (w : W) (b : ↥(AD57 (build v w) v.walletLocal.store)) :
    (addressIn build v w b).val = b.val :=
  subtype_mk_value b (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, b.property⟩)

theorem observationIn_value {Pi : Type} (build : PublicView → W → CallInputs21 C D)
    (v : PublicView) (publish0 : Publication → Pi) (w : W)
    (o : Obs62 (build v w) v.walletLocal.store publish0) :
    (observationIn build v publish0 w o).val = o.val :=
  subtype_mk_value o (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, o.property⟩)

attribute [local irreducible] addressIn observationIn publicAddressUnion publicObservationUnion

theorem addressIn_injective (build : PublicView → W → CallInputs21 C D) (v : PublicView) (w : W) :
    Function.Injective (addressIn build v w) :=
  value_preserving_injective _ (addressIn_value build v w)

theorem observationIn_injective {Pi : Type} (build : PublicView → W → CallInputs21 C D)
    (v : PublicView) (publish0 : Publication → Pi) (w : W) :
    Function.Injective (observationIn build v publish0 w) :=
  value_preserving_injective _ (observationIn_value build v publish0 w)

theorem anchors_equal (build : PublicView → W → CallInputs21 C D) (v : PublicView)
    (hpublic : ∀ w, (build v w).publicInput = v.publicInput) (w0 w1 : W) :
    addressIn build v w0 (anchor57 (build v w0) v.walletLocal.store) =
      addressIn build v w1 (anchor57 (build v w1) v.walletLocal.store) := by
  apply Subtype.ext
  rw [addressIn_value, addressIn_value]
  change (build v w0).publicInput.pubBytes = (build v w1).publicInput.pubBytes
  rw [hpublic w0, hpublic w1]

def restrictOracle (build : PublicView → W → CallInputs21 C D) (v : PublicView)
    (w : W) (H : PublicAddress build v → State) : ↥(AD57 (build v w) v.walletLocal.store) → State :=
  H ∘ addressIn build v w

#print axioms addressIn_value
#print axioms observationIn_value
#print axioms addressIn_injective
#print axioms observationIn_injective
#print axioms anchors_equal
end V1Close
