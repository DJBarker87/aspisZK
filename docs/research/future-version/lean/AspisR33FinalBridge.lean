import AspisR33FinalAddr
import AspisRec40FinalBridge

/-! R33 phase 2c W4 proved pointwise using OLD arbitrary-payload W4. Model
only: deployed packed `verify_hooked`, two-fold schedule; `verify_with_certificate`
and one-fold variants are excluded. Arbitrary prior queries and cached answers
are retained. No probability theorem is instantiated with effectiveProof. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.FinalBridge
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
open CanonicalCutEnrichedTranscript

/-- Exact raw trace equality, including every prior occurrence and duplicate. -/
theorem rawTrace_effective (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (draw : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof)
    (prior : List (Bytes × State)) :
    FinalBridgeStatement.rawTrace40 D stored draw H pub pf prior =
      AspisRec40.FinalBridgeStatement.rawTrace40 D (RawCutTranscriptRun.decisionOnBytes draw)
        H pub (effectiveProof D stored H pub pf) prior := by
  unfold FinalBridgeStatement.rawTrace40 AspisRec40.FinalBridgeStatement.rawTrace40
  rw [starts_effective]

theorem decodes_and_follows40 : FinalBridgeStatement.DecodesAndFollows40 := by
  intro D stored draw H pub pf hvalid hlate htag prior hprior Q hQ hout n hlo hhi raw hfirst W
  dsimp only
  intro hwords
  have hv := FinalLegacy.effective_valid40 D stored H pub pf ⟨hvalid, hlate⟩
  have he := rawTrace_effective D stored draw H pub pf prior
  have hb := AspisRec40.FinalBridge.decodes_and_follows40 D (RawCutTranscriptRun.decisionOnBytes draw)
    H pub (effectiveProof D stored H pub pf) hv.1 hv.2 htag prior hprior Q
    (by rw [← he]; exact hQ) (by rw [← he]; exact hout) n hlo hhi raw
    (by rw [← chain_effective]; exact hfirst) W
    (by rw [← he, ← transcript_effective, ← effectiveMessage_eq]; exact hwords)
  rw [← he, ← transcript_effective, ← effectiveMessage_eq] at hb
  change ∃ own pend g, _ ∧ bfollow g _ own pend _ =
    some (_, _, (eval H ((AspisRows40.Protocol.protocol D).chain H pub
      (effectiveProof D stored H pub pf) n).toProgram).2) at hb
  rw [← chain_effective] at hb
  exact hb

#print axioms rawTrace_effective
#print axioms decodes_and_follows40
end AspisR33.FinalBridge
end
