import AspisR33CleanFactsCore

/-! Accepted causal checks, syntax and extractor word alignment. Model only:
packed verify_hooked, two-fold; external-certificate and one-fold excluded. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisR33.CleanFacts
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open CanonicalCutEnrichedTranscript (Words enrichMessage)
open RawCutWordsFromView (frame frameFromView)
attribute [local irreducible] transcriptR33 AspisAcceptance.bad GenericNoHit.hitFrom
  R0C.V3.hitsChain3 dV_aspisR33 exp HitMass.original HitMass.recorded HitMass.compiled
  ChargePrefix.charged LiteralByteProtocol.protocol effectiveProof
theorem erased_transcript_tag (p : ProtocolR33) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat) :
    (LiteralTranscript.erasePrefix (transcriptR33 p s H pub pf n)).statement.tag = pub.tag := by
  change (transcriptR33 p s H pub pf n).statement.tag = pub.tag
  rw [transcript_statement]

theorem decision_tag (s : Bytes) (tr : RawCutTranscriptRun.ErasedPrefix)
    (m : RawCutTranscriptRun.ErasedMessage) (H : Bytes → State)
    (ha : (eval H (dV_aspisR33 s tr m)).2 = true) : tr.statement.tag = 2 :=
  (accepted_detailsSR33 s tr m H ha).1.1

theorem verifier_tag (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (ha : (eval H (Decision.verifier D s (dV_aspisR33 s) pub pf)).2 = true) : pub.tag = 2 := by
  rw [Decision.verifier_eval] at ha
  have ht := decision_tag s (LiteralTranscript.erasePrefix (transcriptR33 (pr D) s H pub pf 40))
    (LiteralTranscript.erase (pf 40)) H ha
  rw [erased_transcript_tag] at ht
  exact ht

#print axioms erased_transcript_tag
#print axioms decision_tag
#print axioms verifier_tag
end AspisR33.CleanFacts
end
