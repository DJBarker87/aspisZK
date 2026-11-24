import AspisRRKS87Clean
import AspisRRKS83Failure
import AspisRR258Bank

/-! Extraction from arbitrary recovered words on a clean enriched transcript. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKS88
open FS FS2 R0C.V3 AspisR1
open AspisPool.AlgorithmicCircleDecoderV7 AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open CanonicalCutEnrichedTranscript LiteralFreshBankAbortComposition
attribute [local instance] Classical.propDecidable

theorem extract_clean (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (words : Words)
    (checks : LiteralAcceptanceTerminal.Checks pub
      ((LiteralByteProtocol.protocol D).transcript H pub (RawCutTranscriptRun.proof words pf) 33).rounds)
    (hno : ¬ GenericNoHit.hitFrom LiteralClassifier.bad pub []
      ((LiteralByteProtocol.protocol D).transcript H pub (RawCutTranscriptRun.proof words pf) 33).rounds) :
    AspisRR.RoundKS83.failureObservable pub words true ≤ 1/(2:ℚ)^126 := by
  let W := LiteralTypedWords.word ExactBaseProjection.embed (algebraMap QM31Exact AspisWideTower.WideExact) words.c1 words.c2
  let V := fun _ : Fin 5 => words.final
  let rs := ((LiteralByteProtocol.protocol D).transcript H pub pf 33).rounds
  have ht := RawCutTranscriptRun.transcript_eq D words H pub pf 33
  have hrs : ((LiteralByteProtocol.protocol D).transcript H pub
      (RawCutTranscriptRun.proof words pf) 33).rounds = enrichRounds words rs := by
    have hp := congrArg (fun P : LiteralTranscript.Prefix => P.rounds) ht
    simpa [CanonicalCutEnrichedTranscript.enrichPrefix, rs] using hp
  have hread : LiteralOpeningView.read (enrichRounds words rs) = some checks.view := by
    simpa [hrs] using checks.openingRead
  have hf := RawEnrichedOpeningWordIdentity.enriched_read_word_eq_fields words rs checks.view hread
  have hW : W = LiteralTypedWords.word ExactBaseProjection.embed (algebraMap QM31Exact AspisWideTower.WideExact)
      checks.view.c1 checks.view.c2 := by
    dsimp only [W]
    rw [← hf.1, ← hf.2.1]
  apply le_trans (b := bankAbortMass (AspisWide.GSConcreteReceivedWordInputs.fromWords W V))
  · unfold AspisRR.RoundKS83.failureObservable
    apply mean_mono
    intro coins
    apply indicator_mono
    rintro ⟨_, hfail⟩
    by_contra hbank
    have ⟨w, hw, _⟩ := LiteralCheckedByteSpendExtractor.extract_of_checks_noHit_bank
      D H pub (RawCutTranscriptRun.proof words pf) checks hno W hW V coins hbank
    have he : AspisRR.RoundKS83.extractWords pub words coins = some w := by
      change (SemanticPublicWire.parsePublic pub.pubBytes).bind
        (fun decoded => GSByteJointSpendExtractor.extract decoded W V coins) = some w
      rw [checks.publicParsed, Option.bind_some]
      exact hw
    rw [hfail] at he
    cases he
  · exact bankAbortMass_le _

#print axioms extract_clean
end AspisRR.RoundKS88
end
