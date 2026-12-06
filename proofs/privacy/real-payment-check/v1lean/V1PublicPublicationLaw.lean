import V1ReplayFootprint
import V1TRCoordinates
import V1PublicTC

noncomputable section
open Classical
namespace V1Close
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.ComposeReadback50P PTOP.ComposeFactor33P PTOP.ComposeArithmetic22P
open PTOP.ComposeReplayX PTOP.ComposeChallenge40P PTOP.ComposeInstance42P
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A public TR tape may depend on the sampled public query list. This type
never contains a witness or a source-derived cover. Duplicated slots coalesce. -/
def publicTRPositions (qs : List Nat) : Finset (Block33 × Nat) :=
  (fullPublicationSlots qs).toFinset
abbrev PublicTR (qs : List Nat) := ↥(publicTRPositions qs)

section Law
variable {F E Pi : Type} [Field F] [Field E] [Fintype F]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (v : PublicView) (publish0 : Publication → Pi) (pv nonce : State)
    (tc : Reader40) (fields : URecord F 22 × V F E 10 64 22)

/-- Entire publication and replay, on a public finite tree tape. -/
def publicPublication (t : PublicTR (decodePublic40 tc).queries → State) : Pi × List (Bytes × State) :=
  publicPublish g rep ext v publish0 pv nonce tc
    (finiteReader (publicTRPositions (decodePublic40 tc).queries) t) fields

attribute [local irreducible] publicTRPositions finiteReader publicTCReader Finset.univ
attribute [-instance] Subtype.instDecidableEq

/-- Complete publisher law for fixed public challenges/field records. Coverage
is explicit and remains to be supplied from visible source reachability. -/
theorem publication_TR_law {C D : Type} (s : CallInputs21 C D) (st : Store)
    (hc : CoversTR (guarded33 s st) (publicTRPositions (decodePublic40 tc).queries)) :
    push uniform (fun t => publicPublish g rep ext v publish0 pv nonce tc (trAt50 s st t) fields) =
    push uniform (publicPublication g rep ext v publish0 pv nonce tc fields) := by
  unfold publicPublication
  refine tr_algorithm_law s st (publicTRPositions (decodePublic40 tc).queries) hc
    (fun r => publicPublish g rep ext v publish0 pv nonce tc r fields) ?_
  intro r r' hr
  apply fullPublication_congr g rep ext _ r r' _ publish0 v.publicInput v.variant pv nonce tc tc rfl
  intro q hq
  apply hr q
  unfold publicTRPositions
  exact List.mem_toFinset.mpr hq

/-- The challenge tape is first restricted, then TR is restricted to the
query-dependent footprint. This preserves the full publication/replay law. -/
theorem publishX_public_law {C D : Type} (s : CallInputs21 C D) (st : Store)
    (t : TCs42 s st) (hTC : CoversReplayTC (guarded33 s st))
    (hTR : CoversTR (guarded33 s st)
      (publicTRPositions (decodePublic40 (publicTCReader (t ∘ replayTCIn (guarded33 s st) hTC))).queries)) :
    push uniform (publishX g rep ext s st publish0 pv nonce (t,fields)) =
    push uniform (publicPublication g rep ext (pubView s st) publish0 pv nonce
      (publicTCReader (t ∘ replayTCIn (guarded33 s st) hTC)) fields) := by
  let tc' := publicTCReader (t ∘ replayTCIn (guarded33 s st) hTC)
  have hq : (decodePublic40 (tcReader40 (guarded33 s st) t)).queries = (decodePublic40 tc').queries :=
    congrArg PublicChallenges7.queries (decodePublic_replayTC (guarded33 s st) hTC t)
  have he : publishX g rep ext s st publish0 pv nonce (t,fields) =
      (fun r => publicPublish g rep ext (pubView s st) publish0 pv nonce tc' (trAt50 s st r) fields) := by
    funext r
    rw [publishX_public]
    unfold publicPublish
    rw [hq]
    apply Prod.ext
    · rfl
    · apply replayLog_congr _ _ _ _ _ _ _ _ _ (transcript_replayTC (guarded33 s st) hTC t)
      intro q hmem
      rfl
  rw [he]
  exact publication_TR_law g rep ext (pubView s st) publish0 pv nonce tc' fields s st hTR

end Law
#print axioms publication_TR_law
#print axioms publishX_public_law
end V1Close
