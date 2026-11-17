import AspisRR32VerifierReduction
import AspisRRFinalTranscriptClassifier

/-! Exact transcript attachment on the NEW recovered-prefix route. Decodes40
is a library interface, not a FreshKS probability premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.Round33
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33 AspisRR.FinalTranscriptClassifier AspisRR.KSSelectedScan
attribute [local irreducible] GenericNoHit.hitFrom AspisAcceptance.bad
  AspisRows40.Protocol.protocol transcriptR33 effectiveProof LiteralByteProtocol.protocol
  FS2.Protocol.transcript

/-- No independently chosen final transcript: its challenges are recovered
from this oracle and this charged run's effective proof. -/
theorem prefix_attached (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (v : RawCutProverCompiler.RunView)
    (reads : ∀ n a, n < 40 → firstCell (chainR33 (pr D) s H v.2.1.1 v.2.1.2 n) = some a →
      a ∈ v.1.map Prod.fst)
    (decodes : CleanRun.Decodes40 D s H v)
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS) v.2.1.1 []
      (transcriptR33 (pr D) s H v.2.1.1 v.2.1.2 40).rounds) :
    ∃ site ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable v.1,
      siteHit AspisRows40.FinalStarts.decFinal
        (attached (AspisAcceptance.bad AspisOneTx.decodePairS) v.2.1.1
          (transcriptR33 (pr D) s H v.2.1.1 v.2.1.2 40).rounds) site := by
  let e : RawCutProverCompiler.RunView :=
    (v.1, ((v.2.1.1, effectiveProof D s H v.2.1.1 v.2.1.2), true))
  rw [transcript_effective] at hit ⊢
  have connected := hit_reaches_attached_scan (AspisRows40.Protocol.protocol D)
    (AspisAcceptance.bad AspisOneTx.decodePairS) AspisRows40.FinalStarts.decFinal H e
    (by
      intro n a hn hf
      exact reads n a (by simpa only [AspisRows40.Protocol.protocol_r] using hn)
        (by rw [chain_effective]; exact hf))
    (AspisRec40.CleanRun.chains_read D)
    (by
      intro n a hn hf
      have h := decodes n a (by simpa only [AspisRows40.Protocol.protocol_r] using hn)
        (by rw [chain_effective]; exact hf)
      rw [transcript_effective, effectiveMessage_eq, chain_effective] at h
      simpa only [e, AspisRows40.Protocol.protocol_msg, LiteralByteProtocol.protocol, FS2.Protocol.chal] using h)
    (by simpa only [AspisRows40.Protocol.protocol_r] using hit)
  simpa only [AspisRows40.Protocol.protocol_r] using connected

#print axioms prefix_attached
#check @prefix_attached
end AspisRR.Round33
end
