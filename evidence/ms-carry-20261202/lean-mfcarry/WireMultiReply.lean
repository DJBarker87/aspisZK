import WireMultiAdapter
import MultiSimReply

noncomputable section
open Classical
namespace ManySpend.WireMulti.FullPub
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.WireMulti
open ManySpend.FullPublication (mapRaw native_map)
open ManySpend.MultiFullPublication (support Carrier encode encode_decode native_decode
  PublicTape draw sim_decode sim_patches)
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.DuplexFrames

set_option autoImplicit false
attribute [-instance] Subtype.instDecidableEq
set_option synthInstance.maxSize 4096
attribute [local irreducible] Finset.univ guarded33 withCoins50 callDraw publicKernel

variable (W : OutputAdapter)
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (P : I → PublicProtocol pivot F E) (a : I → AspisData pivot F E)

/-- Generic observer-side reply used in the cut, parameterized by `W : OutputAdapter`. -/
def reply (serialize : Serializer8) (x : AspisRR.Public) (o : RawObservation (Carrier P a)) :
    HonestCall.Reply W.Wire :=
  W.obsReply serialize x (mapRaw Subtype.val o)

theorem native_reply (serialize : Serializer8) (i : I) (pc : PC50) (h : AU a → State) :
    let H := fun b => h (addressIn a i (enc57 (a i).s (a i).store b))
    let r := eval (nativeLabelHash36s H) (guarded33 (withCoins50 (a i).s pc) (a i).store)
    reply W P a serialize (a i).s.publicInput
      (nativeEmitX62 (withCoins50 (a i).s pc) (encode P a) H r) =
      W.nativeReply serialize (a i).s.publicInput pc r.2 := by
  dsimp only [reply]
  rw [native_decode]
  exact (W.native_compat (a i).s (a i).store pc _ serialize).symm

theorem sim_reply (serialize : Serializer8) (i : I) (pc : PC50) (pv : State) (tape : PublicTape P i) :
    reply W P a serialize (a i).s.publicInput (draw P a i pc pv (encode P a) tape) =
      W.simReply serialize (a i).s.publicInput pc (draw P a i pc pv id tape) := by
  unfold reply
  rw [sim_decode]
  exact (W.sim_compat pivot (P i) (pubView (a i).s (a i).store) pc pv tape serialize).symm

theorem kernel_reply_patches (serialize : Serializer8) (i : I) (pc : PC50) (pv : State)
    (test : HonestCall.Reply W.Wire × HonestCall.Rev2.Patch Bytes State → Prop) :
    publicKernel (P i) (encode P a) (pubView (a i).s (a i).store) pc pv
      (fun o => test (reply W P a serialize (a i).s.publicInput o, outputReads62 o)) =
    publicKernel (P i) id (pubView (a i).s (a i).store) pc pv
      (fun o => test (W.simReply serialize (a i).s.publicInput pc o, outputReads62 o)) := by
  unfold publicKernel
  rw [← callDraw_law, ← callDraw_law]
  apply congrArg (tapeExpect _ _)
  funext tape
  change PTOP.T1AssemblyPivot.indicator (test (reply W P a serialize (a i).s.publicInput
      (draw P a i pc pv (encode P a) tape), outputReads62 (draw P a i pc pv (encode P a) tape))) =
    PTOP.T1AssemblyPivot.indicator (test (W.simReply serialize (a i).s.publicInput pc
      (draw P a i pc pv id tape), outputReads62 (draw P a i pc pv id tape)))
  rw [sim_reply, sim_patches]

end ManySpend.WireMulti.FullPub
end
