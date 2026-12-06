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

/-- Alignment follows from the public encoders' length types, including the
root prefix. No native success, witness, or source-coverage premise is needed. -/
theorem recordsOf50_aligned {F E : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (fields : Full F E 10 64 22) (root : State) :
    ∀ r ∈ recordsOf50 g rep ext fields root, r.payload.length % 4 = 0 := by
  intro r hr
  simp only [recordsOf50,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ofFn] at hr
  rcases hr with (rfl | ⟨i,rfl⟩) | hr
  · exact fixed_payload_aligned69 _ (by decide)
  · exact fixed_payload_aligned69 _ (by decide)
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact fixed_payload_aligned69 _ (by decide)
      | exact state_prefix_aligned69 _ _ (by decide)

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.recordsOf50_aligned
