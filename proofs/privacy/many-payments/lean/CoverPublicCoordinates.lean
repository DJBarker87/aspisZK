import V1PublicPublicationLaw

/-! Explicit native slice preimages of public coordinates. The pure extension
step is Mathlib's Function.extend_comp; no new finite-law argument is needed. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ComposeFactor33P PTOP.ComposeChallenge40P
open PTOP.ComposeInstance42P PTOP.ComposeReadback50P PTOP.ComposeReplayX
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.ComposeArithmetic22P PTOP.T1AssemblyPivot
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] replayTCIn publicTCReader finiteReader publicTRPositions
attribute [local irreducible] guarded33 publishX publicPublication

/-- Every public transcript has a native TC slice with the same complete
public decoder and transcript, provided the native coordinate cover holds. -/
theorem publicTC_lift {O : Type} (p : Code33 O) (hc : CoversReplayTC p)
    (t : ReplayTC → State) :
    ∃ u : TCIndex33 p → State,
      u ∘ replayTCIn p hc = t ∧
      decodeTC40 p u = decodeControl40 (publicTCReader t) ∧
      decodePublic40 (tcReader40 p u) = decodePublic40 (publicTCReader t) ∧
      transcriptAnswersX (tcReader40 p u) = transcriptAnswersX (publicTCReader t) := by
  let u := Function.extend (replayTCIn p hc) t (fun _ => 0)
  have hu : u ∘ replayTCIn p hc = t :=
    Function.extend_comp (replayTCIn_injective p hc) t (fun _ => 0)
  refine ⟨u,hu,?_,?_,?_⟩
  · rw [decode_replayTC p hc u,hu]
  · rw [decodePublic_replayTC p hc u,hu]
  · rw [transcript_replayTC p hc u,hu]

/-- Public tree coordinates extend simultaneously, preserving duplicate slots. -/
theorem publicTR_lift {C D : Type} (s : CallInputs21 C D) (st : Store)
    (Q : Finset (Block33 × Nat)) (hc : CoversTR (guarded33 s st) Q) (t : ↥Q → State) :
    ∃ u : TRIndex33 (guarded33 s st) → State,
      ∀ q ∈ Q, trAt50 s st u q.1 q.2 = finiteReader Q t q.1 q.2 := by
  let u := Function.extend (trFootprintIn (guarded33 s st) Q hc) t (fun _ => 0)
  have hu : u ∘ trFootprintIn (guarded33 s st) Q hc = t :=
    Function.extend_comp (trFootprintIn_injective (guarded33 s st) Q hc) t (fun _ => 0)
  refine ⟨u,?_⟩
  intro q hq
  rw [tr_reader_agrees s st Q hc u q hq,hu]

/-- Coordinate coverage gives a pointwise native publisher preimage. This
identifies the complete publication and replay, but does not assert that the
native call reaches that publisher on those slices. -/
theorem publicPublisher_lift {F E C D Pi : Type} [Field F] [Field E] [Fintype F]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (s : CallInputs21 C D) (st : Store) (publish0 : Publication → Pi) (pv nonce : State)
    (t : ReplayTC → State) (fields : URecord F 22 × V F E 10 64 22)
    (r : PublicTR (decodePublic40 (publicTCReader t)).queries → State)
    (hTC : CoversReplayTC (guarded33 s st))
    (hTR : CoversTR (guarded33 s st) (publicTRPositions (decodePublic40 (publicTCReader t)).queries)) :
    ∃ (u : TCs42 s st) (v : TRIndex33 (guarded33 s st) → State),
      decodeTC40 (guarded33 s st) u = decodeControl40 (publicTCReader t) ∧
      publishX g rep ext s st publish0 pv nonce (u,fields) v =
        publicPublication g rep ext (pubView s st) publish0 pv nonce (publicTCReader t) fields r := by
  obtain ⟨u,_,hcontrol,hdecode,htranscript⟩ := publicTC_lift (guarded33 s st) hTC t
  obtain ⟨v,hv⟩ := publicTR_lift s st _ hTR r
  refine ⟨u,v,hcontrol,?_⟩
  rw [publishX_public]
  unfold publicPublication publicPublish
  rw [hdecode]
  apply fullPublication_congr g rep ext _ _ _ _ publish0 _ _ pv nonce _ _ htranscript
  intro q hq
  apply hv q
  unfold publicTRPositions
  exact List.mem_toFinset.mpr hq

end ManySpend.Cover
end
#print axioms ManySpend.Cover.publicTC_lift
#print axioms ManySpend.Cover.publicTR_lift
#print axioms ManySpend.Cover.publicPublisher_lift
