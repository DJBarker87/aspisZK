import AspisR33FinalBefore
import AspisRec40FinalAddr

/-! R33 phase 2c pointwise address follow. Model only: deployed packed
`verify_hooked`, two-fold schedule; `verify_with_certificate` and one-fold
variants are excluded. The prior is arbitrary, including early and repeated
prover queries. OLD generic lemmas retain every premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.FinalAddr
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
open FinalRun (L p hD addressProof)
/-- Reuses the complete OLD context/list/prefix/follow/select proof chain on
actual effective payloads. No empty-prior specialization is made. -/
theorem decodes_and_follows {W : Type}
    (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W)
    (decision : UnifiedSampler.Prefix LiteralTranscript.BytesMessage AspisWideTower.WideExact L →
      TranscriptView.Message LiteralTranscript.BytesMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof)
    (prior : List (Addr L × State)) (hprior : ∀ q ∈ prior, q.2 = H q.1.toBytes)
    (hpub : pub.pubBytes.length < 2^32) (htag : pub.tag = 2)
    (Q : Nat)
    (hQ : firstReads emptyTable (FinalRun.trace D stored extract decision H pub pf prior) ≤ Q)
    (hold : ¬ hitsBad (badColl p Q) emptyTable
      (FinalRun.trace D stored extract decision H pub pf prior))
    (htail : ¬ hitsBad (ParsedStateCollision.bad TrailingStateFrame.tailState Q) emptyTable
      (FinalRun.trace D stored extract decision H pub pf prior))
    (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40) :
    let π := addressProof D stored H pub pf
    let Hb := fun a : Addr L => H a.toBytes
    let tr := FinalRun.trace D stored extract decision H pub pf prior
    let a := UnifiedSteps.address p hD Hb pub π.1 π.2 n
    AspisRows40.FinalByte.select n a (tableBefore emptyTable tr a) = some pub ∧
    ∃ own pend g,
      AspisRows40.Final.component p pub n a (tableBefore emptyTable tr a) = some (own, pend, g) ∧
      bfollow g (traceFrom tr a) own pend (tableBefore emptyTable tr a) =
        some (UnifiedRun.transcript p hD Hb pub π.1 π.2 n,
          UnifiedRun.message π.1 π.2 n, UnifiedRun.challenge p hD Hb pub π.1 π.2 n) :=
  AspisRec40.FinalAddr.decodes_and_follows extract decision (fun a => H a.toBytes) pub
    (addressProof D stored H pub pf).1 (addressProof D stored H pub pf).2 prior hprior
    hpub htag Q hQ hold htail n hlo hhi

#print axioms decodes_and_follows
end AspisR33.FinalAddr
end
