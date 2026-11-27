import AspisR33FinalLegacy
import AspisRows40FinalByte
import RWireLiteralLegacyDecoderCompletion

/-! R33 phase 2c W4 statement, no assumed fact. Model only: deployed packed
`verify_hooked`, two-fold schedule; `verify_with_certificate` and one-fold
variants are excluded. The prior is unrestricted and the decoder sees the table
BEFORE the earliest occurrence, including an occurrence in the prover's trace. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.FinalBridgeStatement
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
open CanonicalCutEnrichedTranscript (Words enrichPrefix enrichMessage)

def rawTrace40 (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (draw : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof)
    (prior : List (Bytes × State)) : List (Bytes × State) :=
  prior ++ (eval H (Starts.verifier D stored draw pub pf)).1

def DecodesAndFollows40 : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (draw : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof),
    (∀ i < 33, LiteralTranscript.valid i (pf i)) →
    (∀ i, 34 ≤ i → i < 40 → ∃ b, pf i = .payload b) →
    pub.tag = 2 →
    ∀ (prior : List (Bytes × State)), (∀ q ∈ prior, q.2 = H q.1) →
    ∀ (Q : Nat),
    firstReads emptyTable (rawTrace40 D stored draw H pub pf prior) ≤ Q →
    ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
        BinRawByteCollisionTargets.pred Q) emptyTable (rawTrace40 D stored draw H pub pf prior) →
    ∀ (n : Nat), 33 ≤ n → n < 40 →
    ∀ (raw : Bytes), firstCell (chainR33 (pr D) stored H pub pf n) = some raw →
    ∀ (W : Words),
      let tr := rawTrace40 D stored draw H pub pf prior
      let T := tableBefore emptyTable tr raw
      LiteralTableWordChoiceBin.choose raw T
          (LiteralTranscript.erasePrefix (transcriptR33 (pr D) stored H pub pf n))
          (LiteralTranscript.erase (effectiveMessage D stored H pub pf n)) = W →
      ∃ own pend g, AspisRows40.FinalByte.fin n raw T = some (own, pend, g) ∧
        bfollow g (traceFrom tr raw) own pend T =
          some (enrichPrefix W (transcriptR33 (pr D) stored H pub pf n),
            enrichMessage W (effectiveMessage D stored H pub pf n),
            (eval H (chainR33 (pr D) stored H pub pf n).toProgram).2)
end AspisR33.FinalBridgeStatement
end
