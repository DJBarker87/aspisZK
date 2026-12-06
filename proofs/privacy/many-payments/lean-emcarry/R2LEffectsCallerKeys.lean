import R2LEffectsProviderSimulation

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
set_option autoImplicit false

/-- Eight caller keys, byte for byte from the nonce coordinates of PC50. This
is a deterministic transport; the wallet product law is a separate premise. -/
def sourceCallerKeys (pc : PC50) : Array (Array U8 32#usize) 8#usize :=
  Array.make 8#usize (List.ofFn (fun k : Fin 8 => sourceState (pc (k,.nonce)))) (by simp)

theorem source_caller_keys_index (pc : PC50) : ProviderKeys (sourceCallerKeys pc) pc := by
  intro ki bound
  obtain ⟨value,run,readback⟩ := I2.spec_return7 _ _
    (Array.index_usize_spec (sourceCallerKeys pc) ki (by
      simpa [Array.length_eq] using bound))
  simpa only [readback,sourceCallerKeys,Array.make_val,List.getElem_ofFn,coinsOf50] using run

def tapePublicationHarness
    (digest : aspis_core.digest.Digest32 Hash)
    (nonceStore : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error) : PublicationHarness CallEntropyState where
  digest := digest
  entropy := callEntropy available failure
  nonceStore := nonceStore
  initialEntropy := initialCallEntropy
  keys := sourceCallerKeys

theorem tape_caller_keys_binding
    (digest : aspis_core.digest.Digest32 Hash)
    (nonceStore : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error) :
    CallerKeysBinding (tapePublicationHarness digest nonceStore available failure) := by
  intro pc k i
  have key : (sourceCallerKeys pc).val[k.val]! = sourceState (pc (k,.nonce)) := by
    simp only [sourceCallerKeys,Array.make_val]
    rw [getElem!_pos _ _ (by simpa only [List.length_ofFn] using k.isLt)]
    simp only [List.getElem_ofFn]
  change (((sourceCallerKeys pc).val[k.val]!).val[i.val]!).val = (pc (k,.nonce) i).val
  rw [key]
  simp only [sourceState,Array.make_val]
  rw [getElem!_pos _ _ (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn,U8.ofNatCore_val_eq]

#print axioms source_caller_keys_index
#print axioms tape_caller_keys_binding
end PTOP.R2L
end
