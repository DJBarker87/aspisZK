import AspisPublicProvider
import PublicReplayNonce
import NativeFinalChainJoin

noncomputable section
open Classical
namespace ManySpend.PublicProvider
open V1Close ManySpend.PublicSampler
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeReplayX
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false

/-- The native published index is inside the named call horizon. This is a
reachability consequence of the unchanged native guarded call. -/
theorem native_published_index {C D : Type} (s : CallInputs21 C D) (store : Store)
    (H : Hash) (k : Nat) (p : PVSim.Causal.Publication)
    (h : (eval (nativeLabelHash36s H) (guarded33 s store)).2.outcome = .published k p) :
    k < PTOP.CallLawPivot.K := by
  obtain ⟨_,st,reached,_⟩ := native_published_stage63 s store H k p h
  have range := reached_range50 H s PTOP.CallLawPivot.K 0 store k st reached
  omega

/-- The actual native wire receipt is a projection of the raw observation
used by the public one-payment theorem, without disclosing the private coins
to its after-phase observer. All failure branches return the same bottom. -/
theorem native_wire_observed {C D : Type} (s : CallInputs21 C D) (store : Store)
    (pc : PC50) (H : Hash) (serialize : Serializer8) :
    nativeReply serialize s.publicInput pc
      (eval (nativeLabelHash36s H) (guarded33 (withCoins50 s pc) store)).2 =
    observedWireReply serialize s.publicInput
      (nativeEmitX62 (withCoins50 s pc) id H
        (eval (nativeLabelHash36s H) (guarded33 (withCoins50 s pc) store))) := by
  cases branch : (eval (nativeLabelHash36s H) (guarded33 (withCoins50 s pc) store)).2.outcome <;>
    simp only [nativeReply,nativeEmitX62,branch]
  case published k p =>
    have hk := native_published_index (withCoins50 s pc) store H k p branch
    simp only [dif_pos hk,observedWireReply,id_eq,replayNonce_replayLogX]
    rw [withCoins_publicCoins s pc k hk]
  all_goals rfl

end ManySpend.PublicProvider
end
#print axioms ManySpend.PublicProvider.native_published_index
#print axioms ManySpend.PublicProvider.native_wire_observed
