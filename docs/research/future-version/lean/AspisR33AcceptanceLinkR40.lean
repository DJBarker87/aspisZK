import AspisR33Effective
import AspisAcceptanceLink

/-! Causal acceptance-to-R1 prefix link. Model only: packed verify_hooked,
two-fold; external-certificate and one-fold variants excluded. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.AcceptanceLink
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem transcript_take33 (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    (transcriptR33 (pr D) s H pub pf 40).rounds.take 33 =
      ((LiteralByteProtocol.protocol D).transcript H pub pf 33).rounds := by
  rw [transcript_take (pr D) s H pub pf 7 33, transcript_first33 D _ s H pub pf 33 (by omega)]
  rfl

theorem aspis_relation (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (c : AspisChecksR33 pub (transcriptR33 (pr D) s H pub pf 40).rounds)
    (hno : ¬ GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS) pub []
      (transcriptR33 (pr D) s H pub pf 40).rounds) :
    ∃ w, LiteralProtocol.relation pub w :=
  AspisAcceptance.aspis_relation_of_checks AspisOneTx.decodePairS D H pub pf _
    (transcript_take33 D s H pub pf) c.toAspisChecks hno

#print axioms transcript_take33
#print axioms aspis_relation
end AspisR33.AcceptanceLink
end
