import V1PublicPublicationLaw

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

attribute [local irreducible] finiteReader trFootprintIn Finset.univ
attribute [-instance] Subtype.instDecidableEq

/-- Footprint restriction for an arbitrary rational kernel, without a finite
output carrier or a normalization hypothesis on that kernel. -/
theorem tr_algorithm_average {C D : Type} (s : CallInputs21 C D) (st : Store)
    (Q : Finset (Block33 × Nat)) (hc : CoversTR (guarded33 s st) Q)
    (f : (Block33 → Nat → State) → ℚ)
    (hf : ∀ r r', (∀ q ∈ Q, r q.1 q.2 = r' q.1 q.2) → f r = f r') :
    average (fun t => f (trAt50 s st t)) =
      average (fun t => f (finiteReader Q t)) := by
  have he : (fun t => f (trAt50 s st t)) =
      (fun t => f (finiteReader Q (t ∘ trFootprintIn (guarded33 s st) Q hc))) := by
    funext t
    exact hf _ _ (tr_reader_agrees s st Q hc t)
  rw [he]
  exact average_coordinates (trFootprintIn (guarded33 s st) Q hc)
    (trFootprintIn_injective (guarded33 s st) Q hc) (fun t => f (finiteReader Q t))

section Publisher
variable {F E Pi : Type} [Field F] [Field E] [Fintype F]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (publish0 : Publication → Pi) (pv nonce : State)

attribute [local irreducible] publicTRPositions finiteReader publicTCReader Finset.univ
attribute [-instance] Subtype.instDecidableEq

/-- Restrict the entire field-record publisher before applying any kernel.
This preserves its joint behavior across all field records and retains raw,
possibly infinite publication outputs. -/
theorem publishX_kernel_average {C D : Type} (s : CallInputs21 C D) (st : Store)
    (t : TCs42 s st) (hTC : CoversReplayTC (guarded33 s st))
    (hTR : CoversTR (guarded33 s st)
      (publicTRPositions (decodePublic40 (publicTCReader (t ∘ replayTCIn (guarded33 s st) hTC))).queries))
    (K : ((URecord F 22 × V F E 10 64 22) → Pi × List (Bytes × State)) → ℚ) :
    average (fun r => K (fun fields => publishX g rep ext s st publish0 pv nonce (t,fields) r)) =
    average (fun r => K (fun fields => publicPublication g rep ext (pubView s st) publish0 pv nonce
      (publicTCReader (t ∘ replayTCIn (guarded33 s st) hTC)) fields r)) := by
  let tc' := publicTCReader (t ∘ replayTCIn (guarded33 s st) hTC)
  have hq : (decodePublic40 (tcReader40 (guarded33 s st) t)).queries = (decodePublic40 tc').queries :=
    congrArg PublicChallenges7.queries (decodePublic_replayTC (guarded33 s st) hTC t)
  have he : (fun r fields => publishX g rep ext s st publish0 pv nonce (t,fields) r) =
      (fun r fields => publicPublish g rep ext (pubView s st) publish0 pv nonce tc' (trAt50 s st r) fields) := by
    funext r fields
    rw [publishX_public]
    unfold publicPublish
    rw [hq]
    apply Prod.ext
    · rfl
    · apply replayLog_congr _ _ _ _ _ _ _ _ _ (transcript_replayTC (guarded33 s st) hTC t)
      intro q hmem
      rfl
  change average (fun r => K ((fun r fields => publishX g rep ext s st publish0 pv nonce (t,fields) r) r)) = _
  rw [he]
  unfold publicPublication
  apply tr_algorithm_average s st _ hTR
    (fun r => K (fun fields => publicPublish g rep ext (pubView s st) publish0 pv nonce tc' r fields))
  intro r r' hr
  apply congrArg K
  funext fields
  apply fullPublication_congr g rep ext _ r r' _ publish0 (pubView s st).publicInput
    (pubView s st).variant pv nonce tc' tc' rfl
  intro q hq
  apply hr q
  unfold publicTRPositions
  exact List.mem_toFinset.mpr hq
end Publisher
#print axioms tr_algorithm_average
#print axioms publishX_kernel_average
end V1Close
