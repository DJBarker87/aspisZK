import AttProvider
import PublicCallPublication
import PublicNativeWire
import AdaptiveNativeFullReply

noncomputable section
open Classical
namespace ManySpend.AttSampler
open ManySpend.PublicSampler
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
set_option autoImplicit false

/-- Public projection of the full observation; it never receives private coins.
The attempt index comes from the SAME observation as the proof and replay. -/
def observedWireReply (serialize : Serializer8) (x : AspisRR.Public) :
    Observation31 (PVSim.Causal.Publication × List (Bytes × State)) → HonestCall.Reply Wire
  | .inr (some (i,p)) => some (ManySpend2.AspisPublication.wire serialize x p.1 (replayNonce p.2),i.val)
  | _ => none

theorem observedWireReply_forget (serialize : Serializer8) (x : AspisRR.Public)
    (obs : Observation31 (PVSim.Causal.Publication × List (Bytes × State))) :
    (observedWireReply serialize x obs).map Prod.fst =
      ManySpend.PublicSampler.observedWireReply serialize x obs := by
  cases obs with
  | inl tag => rfl
  | inr op => cases op <;> rfl

theorem observed_index_lt (serialize : Serializer8) (x : AspisRR.Public)
    (obs : Observation31 (PVSim.Causal.Publication × List (Bytes × State)))
    (pub : ManySpend2.AspisPublication.Publication) (i : Nat)
    (h : observedWireReply serialize x obs = some (pub,i)) : i < PTOP.CallLawPivot.K := by
  cases obs with
  | inl tag => cases h
  | inr op =>
    cases op with
    | none => cases h
    | some z =>
      have he : some z.1.val = some i := congrArg (Option.map Prod.snd) h
      exact (Option.some.inj he) ▸ z.1.isLt

open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate57cP PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open V1Close
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

/-- The attempt-aware simulator reply is the public observation projection,
including its joint index, without a probability approximation. -/
theorem callDraw_wire_observed (v : PublicView) (pc : PC50) (pv : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (serialize : Serializer8) :
    let obs := callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv id tape
    wireReply serialize v.publicInput pc obs = observedWireReply serialize v.publicInput obs := by
  dsimp only
  cases ho : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc pv id tape with
  | inl tag => rfl
  | inr op =>
    cases op with
    | none => rfl
    | some z =>
      obtain ⟨i,p⟩ := z
      simp only [wireReply,observedWireReply,PublicSampler.callDraw_nonce pivot g base words layout tower ext terminal
        queryPoint foldPoint earlyGuard traceGuard guard4 v pc pv tape i p ho]

end ManySpend.AttSampler

namespace ManySpend.AttProvider
open ManySpend.PublicSampler ManySpend.AttSampler
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeReplayX
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false

/-- The successful native index and the simulated index have the same
observation interface used by the existing one-payment theorem. -/
theorem native_wire_observed {C D : Type} (s : CallInputs21 C D) (store : Store)
    (pc : PC50) (H : Hash) (serialize : Serializer8) :
    nativeReply serialize s.publicInput pc
      (eval (nativeLabelHash36s H) (guarded33 (withCoins50 s pc) store)).2 =
    AttSampler.observedWireReply serialize s.publicInput
      (nativeEmitX62 (withCoins50 s pc) id H
        (eval (nativeLabelHash36s H) (guarded33 (withCoins50 s pc) store))) := by
  cases branch : (eval (nativeLabelHash36s H) (guarded33 (withCoins50 s pc) store)).2.outcome <;>
    simp only [nativeReply,nativeEmitX62,branch]
  case published k p =>
    have hk := PublicProvider.native_published_index (withCoins50 s pc) store H k p branch
    simp only [dif_pos hk,AttSampler.observedWireReply,id_eq,replayNonce_replayLogX]
    rw [V1Close.withCoins_publicCoins s pc k hk]
  all_goals rfl

end ManySpend.AttProvider
end
#print axioms ManySpend.AttSampler.observedWireReply_forget
#print axioms ManySpend.AttSampler.observed_index_lt
#print axioms ManySpend.AttSampler.callDraw_wire_observed
#print axioms ManySpend.AttProvider.native_wire_observed
