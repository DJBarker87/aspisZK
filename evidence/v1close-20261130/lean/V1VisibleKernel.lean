import V1PublisherKernel

noncomputable section
open Classical
namespace V1Close
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.ComposeReadback50P PTOP.ComposeFactor33P PTOP.ComposeArithmetic22P
open PTOP.ComposeReplayX PTOP.ComposeChallenge40P PTOP.ComposeInstance42P
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
attribute [local irreducible] publicTRPositions finiteReader publicTCReader replayTCIn Finset.univ
attribute [-instance] Subtype.instDecidableEq

/-- One JOINT restriction for control and the complete field-record publisher.
The kernel sees only decoded control in its first input; its second input
retains the full publication and replay, with their correlated tape reads. -/
theorem visible_kernel_public {F E Pi C D : Type} [Field F] [Field E] [Fintype F]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (publish0 : Publication → Pi) (pv nonce : State)
    (s : CallInputs21 C D) (st : Store)
    (hTC : CoversReplayTC (guarded33 s st))
    (hTR : ∀ tc, CoversTR (guarded33 s st) (publicTRPositions (decodePublic40 tc).queries))
    (K : Reader40 → ((URecord F 22 × V F E 10 64 22) → Pi × List (Bytes × State)) → ℚ)
    (hK : ∀ r r', decodeControl40 r = decodeControl40 r' → ∀ emit, K r emit = K r' emit) :
    average (fun t : TCs42 s st => average (fun tr =>
      K (tcReader40 (guarded33 s st) t) (fun fields => publishX g rep ext s st publish0 pv nonce (t,fields) tr))) =
    average (fun t : ReplayTC → State => average (fun tr =>
      K (publicTCReader t) (fun fields => publicPublication g rep ext (pubView s st) publish0 pv nonce
        (publicTCReader t) fields tr))) := by
  have restricted : ∀ t : TCs42 s st,
      average (fun tr => K (tcReader40 (guarded33 s st) t)
        (fun fields => publishX g rep ext s st publish0 pv nonce (t,fields) tr)) =
      average (fun tr => K (publicTCReader (t ∘ replayTCIn (guarded33 s st) hTC))
        (fun fields => publicPublication g rep ext (pubView s st) publish0 pv nonce
          (publicTCReader (t ∘ replayTCIn (guarded33 s st) hTC)) fields tr)) := by
    intro t
    have he := hK _ _ (decode_replayTC (guarded33 s st) hTC t)
    simp_rw [he]
    exact publishX_kernel_average g rep ext publish0 pv nonce s st t hTC (hTR _)
      (K (publicTCReader (t ∘ replayTCIn (guarded33 s st) hTC)))
  simp_rw [restricted]
  exact average_coordinates (B:=State) (replayTCIn (guarded33 s st) hTC)
    (replayTCIn_injective (guarded33 s st) hTC)
    (fun t => average (fun tr => K (publicTCReader t) (fun fields =>
      publicPublication g rep ext (pubView s st) publish0 pv nonce (publicTCReader t) fields tr)))

#print axioms visible_kernel_public
end V1Close
