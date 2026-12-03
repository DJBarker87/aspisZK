import AdaptiveFullPublication

noncomputable section
open Classical
namespace ManySpend.FullPublication
open V1Close ManySpend.PublicSampler ManySpend.PublicProvider
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.DuplexFrames
set_option autoImplicit false
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] Finset.univ guarded33 withCoins50

/-- Relabeling a publisher never changes a native trace or its replay. -/
theorem native_map {C D Pi : Type} (s : CallInputs21 C D)
    (publish : PVSim.Causal.Publication → Pi) (H : Hash) (r : Trace62 × CallResult21) :
    nativeEmitX62 s publish H r = mapRaw publish (nativeEmitX62 s id H r) := by
  unfold nativeEmitX62
  cases r.2.outcome <;> simp only
  case published k p => split <;> rfl
  all_goals rfl

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (P : PublicProtocol pivot F E) (a : I → AspisData pivot F E)

/-- Concrete observer-side reply used in the cut, retaining proof bytes,
public input and the used nonce key. The replay remains in the raw observation. -/
def reply (serialize : Serializer8) (x : AspisRR.Public) (o : RawObservation (Carrier P a)) :=
  observedWireReply serialize x (mapRaw Subtype.val o)

/-- Native finite output, decoded back to the full raw observation. -/
theorem native_decode (i : I) (pc : PC50) (h : AU a → State) :
    let H := fun b => h (addressIn a i (enc57 (a i).s (a i).store b))
    let r := eval (nativeLabelHash36s H) (guarded33 (withCoins50 (a i).s pc) (a i).store)
    mapRaw Subtype.val (nativeEmitX62 (withCoins50 (a i).s pc) (encode P a) H r) =
      nativeEmitX62 (withCoins50 (a i).s pc) id H r := by
  dsimp only
  rw [native_map]
  exact native_union_decode P a i pc h

/-- This is the actual native wire reply on the selected adaptive union table,
not a projection to a smaller observable message. It has no success premise. -/
theorem native_reply (serialize : Serializer8) (i : I) (pc : PC50) (h : AU a → State) :
    let H := fun b => h (addressIn a i (enc57 (a i).s (a i).store b))
    let r := eval (nativeLabelHash36s H) (guarded33 (withCoins50 (a i).s pc) (a i).store)
    reply P a serialize (a i).s.publicInput
      (nativeEmitX62 (withCoins50 (a i).s pc) (encode P a) H r) =
      nativeReply serialize (a i).s.publicInput pc r.2 := by
  dsimp only [reply]
  rw [native_decode]
  exact (native_wire_observed (a i).s (a i).store pc _ serialize).symm

end ManySpend.FullPublication
end
#print axioms ManySpend.FullPublication.native_map
#print axioms ManySpend.FullPublication.native_decode
#print axioms ManySpend.FullPublication.native_reply
