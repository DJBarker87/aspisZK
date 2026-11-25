import AspisPrivacyCertificate62t00

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PrivacyGame PrivacyGame.Chain
open PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The finite image fact is symbolic in the slot bound, address carrier and
family; no concrete tree or tape array is normalized. -/
theorem fresh_mem_family_image62 {A C O : Type} [Fintype A] [Fintype C]
    (S : Finset A) (n : Nat) (family : C → Tree A State O n)
    (c : C) (cache : Cache A State) (sigma : ↥S → State) (u : Fin n → State) :
    (fresh S (family c) cache u sigma).output ∈
      Finset.univ.image (fun z : C × Cache A State × (↥S → State) × (Fin n → State) =>
        (fresh S (family z.1) z.2.1 z.2.2.2 z.2.2.1).output) :=
  Finset.mem_image.mpr ⟨(c,cache,sigma,u),Finset.mem_univ _,rfl⟩

#print axioms fresh_mem_family_image62
end PTOP.AspisPrivacyCertificate62
