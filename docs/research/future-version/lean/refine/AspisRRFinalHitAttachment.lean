import AspisRRParsedClassifierAttachment
import AspisRec40CleanRun
set_option autoImplicit false
noncomputable section
namespace AspisRR.ParsedClassifierAttachment
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
attribute [local irreducible] AspisRows40.Protocol.protocol AspisRec40.ChargePrefix.charged
  GenericNoHit.hitFrom AspisAcceptance.bad
/-- Specialization to the actual OLD charged-run final transcript. The
existing Decodes40 library contract is retained, not replaced by coverage. -/
theorem final_hit_selected (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (decodes : AspisRec40.CleanRun.Decodes40 D H
      (eval H (AspisRec40.ChargePrefix.charged D P)))
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (AspisRec40.ChargePrefix.charged D P)).2.1.1 []
      ((AspisRows40.Protocol.protocol D).transcript H
        (eval H (AspisRec40.ChargePrefix.charged D P)).2.1.1
        (eval H (AspisRec40.ChargePrefix.charged D P)).2.1.2 40).rounds) :
    ∃ s ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable
        (eval H (AspisRec40.ChargePrefix.charged D P)).1,
      siteHit AspisRows40.FinalStarts.decFinal
        (attached (AspisAcceptance.bad AspisOneTx.decodePairS)
          (eval H (AspisRec40.ChargePrefix.charged D P)).2.1.1
          ((AspisRows40.Protocol.protocol D).transcript H
            (eval H (AspisRec40.ChargePrefix.charged D P)).2.1.1
            (eval H (AspisRec40.ChargePrefix.charged D P)).2.1.2 40).rounds) s := by
  have connected := hit_reaches_attached_scan (AspisRows40.Protocol.protocol D)
    (AspisAcceptance.bad AspisOneTx.decodePairS) AspisRows40.FinalStarts.decFinal H
    (eval H (AspisRec40.ChargePrefix.charged D P))
    (fun n a hn hf => AspisRec40.CleanRun.charged_reads D P H n a (by simpa only [AspisRows40.Protocol.protocol_r] using hn) hf)
    (AspisRec40.CleanRun.chains_read D)
    (fun n a hn hf => decodes n a (by simpa only [AspisRows40.Protocol.protocol_r] using hn) hf)
    (by simpa only [AspisRows40.Protocol.protocol_r] using hit)
  simpa only [AspisRows40.Protocol.protocol_r] using connected

#check @final_hit_selected
#print axioms final_hit_selected
end AspisRR.ParsedClassifierAttachment
end
