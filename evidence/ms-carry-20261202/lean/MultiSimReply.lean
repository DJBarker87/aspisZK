import MultiNativeReply
import PublicCallPublication
import PublicCallPublisherMap
import PublicSimFiniteLaw

noncomputable section
open Classical
namespace ManySpend.MultiFullPublication
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic
open ManySpend.FullPublication (mapRaw)
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeArithmetic22P
open AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.DuplexFrames
set_option autoImplicit false
attribute [-instance] Subtype.instDecidableEq
set_option synthInstance.maxSize 4096
attribute [local irreducible] Finset.univ publicFullSupport callDraw publicPublication
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (P : I → PublicProtocol pivot F E) (a : I → AspisData pivot F E)

abbrev PublicTape (i : I) := Tape pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
  (P i).queryPoint (P i).foldPoint

def draw (i : I) (pc : PC50) (pv : State) {Pi : Type} (publish : PVSim.Causal.Publication → Pi)
    (tape : PublicTape P i) :=
  callDraw pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
    (P i).queryPoint (P i).foldPoint (P i).earlyGuard (P i).traceGuard (P i).guard4
    (pubView (a i).s (a i).store) pc pv publish tape

/-- Every publishing public draw lies in the same common finite carrier as
native outputs, even on a candidate that never occurs on the actual path. -/
theorem sim_publication_mem (i : I) (pc : PC50) (pv : State) (tape : PublicTape P i)
    (k : Fin PTOP.CallLawPivot.K) (p : PVSim.Causal.Publication × List (Bytes × State))
    (ho : draw P a i pc pv id tape = .inr (some (k,p))) : p.1 ∈ support P a := by
  unfold draw callDraw callOutcome at ho
  obtain ⟨seed,hs⟩ := runRetry_observed_published _ tape k p ho
  obtain ⟨fields,hp⟩ := attemptDraw_published pivot (P i).g (P i).base (P i).words (protocolLayout (P i))
    (P i).tower (P i).ext (P i).terminal (P i).queryPoint (P i).foldPoint (P i).earlyGuard (P i).traceGuard (P i).guard4
    (pubView (a i).s (a i).store) pc pv k.val seed p hs
  apply public_support_mem P a i
  have decode := simulator_publication_decodes (P i) (pubView (a i).s (a i).store)
    pv (publicCoins pc k.val).1 seed.tc seed.tr fields
  rw [hp] at decode
  exact decode ▸ (publicFullPublish (P i) (pubView (a i).s (a i).store) p.1).property

theorem sim_decode (i : I) (pc : PC50) (pv : State) (tape : PublicTape P i) :
    mapRaw Subtype.val (draw P a i pc pv (encode P a) tape) = draw P a i pc pv id tape := by
  unfold draw
  rw [callDraw_map]
  change mapRaw Subtype.val (mapRaw (encode P a) (draw P a i pc pv id tape)) = draw P a i pc pv id tape
  cases ho : draw P a i pc pv id tape with
  | inl tag => rfl
  | inr op =>
    cases op with
    | none => rfl
    | some z =>
      obtain ⟨k,p,log⟩ := z
      dsimp only [mapRaw]
      rw [encode_decode P a p (sim_publication_mem P a i pc pv tape k (p,log) ho)]

/-- All replay pairs, hence every simulator patch, survive the encoding. -/
theorem sim_patches (i : I) (pc : PC50) (pv : State) (tape : PublicTape P i) :
    outputReads62 (draw P a i pc pv (encode P a) tape) =
      outputReads62 (draw P a i pc pv id tape) := by
  have h := congrArg outputReads62 (sim_decode P a i pc pv tape)
  have keep {Pi : Type} (o : RawObservation Pi) (f : Pi → PVSim.Causal.Publication) :
      outputReads62 (mapRaw f o) = outputReads62 o := by
    cases o with
    | inl tag => rfl
    | inr op => cases op <;> rfl
  exact (keep _ Subtype.val).symm.trans h

theorem sim_reply (serialize : Serializer8) (i : I) (pc : PC50) (pv : State) (tape : PublicTape P i) :
    reply P a serialize (a i).s.publicInput (draw P a i pc pv (encode P a) tape) =
      wireReply serialize (a i).s.publicInput pc (draw P a i pc pv id tape) := by
  unfold reply
  rw [sim_decode]
  exact (callDraw_wire_observed pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext
    (P i).terminal (P i).queryPoint (P i).foldPoint (P i).earlyGuard (P i).traceGuard (P i).guard4
    (pubView (a i).s (a i).store) pc pv tape serialize).symm

end ManySpend.MultiFullPublication
end
#print axioms ManySpend.MultiFullPublication.sim_publication_mem
#print axioms ManySpend.MultiFullPublication.sim_decode
#print axioms ManySpend.MultiFullPublication.sim_patches
#print axioms ManySpend.MultiFullPublication.sim_reply
