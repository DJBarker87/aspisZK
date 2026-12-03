import PublicRecordAlignment
import V1PublicPublicationLaw
import AspisPublicationPublicReplay

noncomputable section
namespace ManySpend.PublicSampler
open V1Close PTOP.LateRowsPivot
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ProtocolRecords PTOP.ComposeReplayX PTOP.ComposeChallenge40P
open PTOP.SpecAttemptPivot PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
set_option autoImplicit false

/-- Every replay address output by the public publisher is outside the public
anchor grammar of every valid request. -/
theorem publicPublication_no_public {F E Pi : Type} [Field F] [Field E] [Fintype F]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (v : PublicView) (publish0 : Publication → Pi) (pv nonce : State)
    (tc : Reader40) (fields : URecord F 22 × V F E 10 64 22)
    (tr : PublicTR (decodePublic40 tc).queries → State)
    (guard : sourcePublicCheck v.publicInput = true) :
    ∀ e ∈ (publicPublication g rep ext v publish0 pv nonce tc fields tr).2,
      ¬ ManySpend2.AspisPublication.PublicShape e.1 := by
  unfold publicPublication publicPublish
  exact ManySpend2.AspisPublication.replay_not_public v.publicInput guard _ v.variant pv nonce tc _
    (recordsOf50_aligned g rep ext _ _)

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.recordsOf50_aligned
#print axioms ManySpend.PublicSampler.publicPublication_no_public
