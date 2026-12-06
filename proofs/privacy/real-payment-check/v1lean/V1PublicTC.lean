import V1ReplayTC
import V1PublicOutputs

noncomputable section
open Classical
namespace V1Close
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.ComposeFactor33P PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.ComposeStaged32P PTOP.ComposeInstance42P
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem decodePublic_replayTC {O : Type} (p : Code33 O) (hc : CoversReplayTC p)
    (t : TCIndex33 p → State) :
    decodePublic40 (tcReader40 p t) = decodePublic40 (publicTCReader (t ∘ replayTCIn p hc)) := by
  apply decodePublic_reads40
  intro q hq
  exact replayTC_reader_agrees p hc t q
    (Finset.mem_union_left _ (List.mem_toFinset.mpr hq))

/-- Include the scanner's complete list, even on refusal. The finite received
record alone truncates/reduces that list and is insufficient for this equality. -/
def publicTCView (t : ReplayTC → State) :=
  (decodeControl40 (publicTCReader t),decodePublic40 (publicTCReader t),
    transcriptAnswersX (publicTCReader t))

attribute [local irreducible] publicTCReader replayTCIn replayTCReads replayTCPositions
  decodeControl40 decodePublic40 transcriptAnswersX Finset.univ
attribute [-instance] Subtype.instDecidableEq

theorem publicTC_joint_law {O : Type} (p : Code33 O) (hc : CoversReplayTC p) :
    push uniform (fun t : TCIndex33 p → State =>
      (decodeTC40 p t,decodePublic40 (tcReader40 p t),transcriptAnswersX (tcReader40 p t))) =
    push uniform publicTCView := by
  have hf : (fun t : TCIndex33 p → State =>
      (decodeTC40 p t,decodePublic40 (tcReader40 p t),transcriptAnswersX (tcReader40 p t))) =
      (fun t => publicTCView (t ∘ replayTCIn p hc)) := by
    funext t
    unfold publicTCView
    rw [decode_replayTC p hc t,decodePublic_replayTC p hc t,transcript_replayTC p hc t]
  rw [hf]
  exact push_uniform_coordinates (replayTCIn p hc) (replayTCIn_injective p hc) publicTCView

/-- Restriction is valid for any downstream rational-valued kernel which
factors through the public decoder, query list, and retained transcript. -/
theorem average_publicTC {O : Type} (p : Code33 O) (hc : CoversReplayTC p)
    (f : Reader40 → ℚ)
    (hf : ∀ r r', decodeControl40 r = decodeControl40 r' →
      decodePublic40 r = decodePublic40 r' → transcriptAnswersX r = transcriptAnswersX r' → f r = f r') :
    average (fun t : TCIndex33 p → State => f (tcReader40 p t)) =
      average (fun t => f (publicTCReader t)) := by
  have he : (fun t : TCIndex33 p → State => f (tcReader40 p t)) =
      (fun t => f (publicTCReader (t ∘ replayTCIn p hc))) := by
    funext t
    exact hf _ _ (decode_replayTC p hc t) (decodePublic_replayTC p hc t) (transcript_replayTC p hc t)
  rw [he]
  exact average_coordinates (replayTCIn p hc) (replayTCIn_injective p hc) (fun t => f (publicTCReader t))

#print axioms decodePublic_replayTC
#print axioms publicTC_joint_law
#print axioms average_publicTC
end V1Close
