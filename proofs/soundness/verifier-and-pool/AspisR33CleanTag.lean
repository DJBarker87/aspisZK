import AspisR33CleanTagVerifier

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
theorem accepted_tag (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (eval H (exp D P)).2.2 = true) :
    (eval H (ChargePrefix.base D P)).2.1.1.tag = 2 := by
  have accept : (eval H (HitMass.original D dV_aspisR33 (canon P))).2.2 = true :=
    (accepts_eq D P H).symm.trans ha
  rw [HitMass.original_eval] at accept
  have tag := verifier_tag D (eval H (canon P)).2.stored H
    (eval H (canon P)).2.statement (eval H (canon P)).2.proof accept
  rw [ChargePrefix.base_eval]
  exact tag

#print axioms accepted_tag
end AspisR33.CleanFacts
end
