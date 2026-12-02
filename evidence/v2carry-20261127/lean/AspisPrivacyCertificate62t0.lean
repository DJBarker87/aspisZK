import AspisPrivacyCertificate62t02

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor38P PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate58cP
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

attribute [local irreducible] treeLeaves62 gameTree62 gm62

/-- Symbolic finite sets are opaque so no concrete call is normalized. -/
@[irreducible] def treeSupport62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Finset (Observation31 (Pi × List (Bytes × State))) :=
  Finset.univ.image (fun z : PC50 × (Cache ↥(AD57 s0 store) State) ×
      (↥(S57 s0 store) → State) × (Fin 28423216 → State) =>
    (fresh (S57 s0 store) (gameTree62 s0 store publish0 z.1) z.2.1 z.2.2.2 z.2.2.1).output)

@[irreducible] def modelSupport62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Finset (Observation31 (Pi × List (Bytes × State))) :=
  Finset.univ.image (fun z : ((↥(AD57 s0 store) → State) × PC50) × Y58 s0 store =>
    gm62 s0 store publish0 z.1 z.2)

/-- Constructed finite support across every coin, table, tape and model fibre. -/
@[irreducible] def observationSupport62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Finset (Observation31 (Pi × List (Bytes × State))) :=
  insert (.inr none) (treeSupport62 s0 store publish0 ∪ modelSupport62 s0 store publish0)

abbrev Obs62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi) :=
  ↥(observationSupport62 s0 store publish0)

def encodeObs62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (o : Observation31 (Pi × List (Bytes × State))) : Obs62 s0 store publish0 :=
  if mem : o ∈ observationSupport62 s0 store publish0 then ⟨o,mem⟩ else
    ⟨.inr none,by unfold observationSupport62; exact Finset.mem_insert_self _ _⟩

/-- ADDED named premise `supported_added` is membership in the constructed
finite support; concrete real/fresh/model statements below supply it. -/
theorem encodeObs_val62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (o : Observation31 (Pi × List (Bytes × State)))
    (supported_added : o ∈ observationSupport62 s0 store publish0) :
    (encodeObs62 s0 store publish0 o).val = o := by
  rw [encodeObs62,dif_pos supported_added]

theorem fresh_supported62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (c : PC50) (cache : Cache ↥(AD57 s0 store) State) (u : Fin 28423216 → State)
    (sigma : ↥(S57 s0 store) → State) :
    (fresh (S57 s0 store) (gameTree62 s0 store publish0 c) cache u sigma).output ∈ observationSupport62 s0 store publish0 := by
  unfold observationSupport62
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_left
  unfold treeSupport62
  convert fresh_mem_family_image62 (S57 s0 store) 28423216 (gameTree62 s0 store publish0) c cache sigma u using 1
  -- Compare finite images extensionally instead of normalizing tape enumerators.
  ext o
  simp only [Finset.mem_image,Finset.mem_univ,true_and]

theorem model_supported62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (pc : (↥(AD57 s0 store) → State) × PC50) (y : Y58 s0 store) :
    gm62 s0 store publish0 pc y ∈ observationSupport62 s0 store publish0 := by
  unfold observationSupport62
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_right
  unfold modelSupport62
  exact Finset.mem_image.mpr ⟨(pc,y),Finset.mem_univ _,rfl⟩

#print axioms fresh_map62
#print axioms fresh_supported62
#print axioms model_supported62
#print axioms encodeObs_val62
end PTOP.AspisPrivacyCertificate62
