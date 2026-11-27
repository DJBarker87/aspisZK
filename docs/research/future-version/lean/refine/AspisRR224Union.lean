import AspisRR224Prover
import AspisRR221Domain
import AspisCollisionFailureBound
import AspisRR190Single
import AspisRR218Hit
import AspisRR216Ks

/-! Round 224, item 4 (first part): the failure-or-collision mass of the single-pass experiment with
the restricted hit.

`badG` is the event `binaryCollision (Q+1111)`, or the paid-start hit `prefixHitAdv` of the recovered charged
trace, or `DomainPrefixAnswer`, or the failure of the route predicate `N`.
`union_at_G` is `AspisRefine.Collision.union_at` with `bad40` replaced by `badG`, at an oracle `H` for
which the freshness predicate `Fr` holds whenever `DomainPrefixAnswer` and the route are absent
(`hFr`), and `HitInPrefix40Adv D Pm Q Fr` replaces `HitInPrefix40`.  `clean40G_at` is `clean40_at` with
the same replacement.  The statements of `union_at` and `clean40_at` are not changed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.Round224
open FS FS2 R0C.V3 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open OraclePortStoredExperimentC4 RawRecordedOracleExtractionMassBin
open RawCutWordsFromRunExecutableBin LiteralFreshBankAbortComposition
open AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts
open AspisR33 AspisR33.FailureBound AspisRefine.Collision
open AspisRR.Round218
attribute [local instance] Classical.propDecidable
attribute [local irreducible] RawRecordedPublicSpendExtractorBin.extract
  R0C.V3.hitsChain3 GenericNoHit.hitFrom LiteralClassifier.bad AspisAcceptance.bad
  AspisR33.exp AspisR33.transcriptR33

def badG (D : LiteralByteProtocol.Decoder) (Pm : MarkedMass.Marked Bytes State Input) (Q : Nat)
    (N : List (Bytes × State) → Prop) (run : RawCutProverCompiler.RunView) : Prop :=
  RecordedBinaryExperimentBin.binaryCollision (Q+1111) run ∨
    prefixHitAdv AspisOneTx.decodePairS D Pm
      (AspisR33.HitMass.recovered D (MarkedMass.erase Pm) run).1 ∨
    AspisRR.Round220.DomainPrefixAnswer run.1 ∨ ¬ N run.1

theorem clean40G_at (D : LiteralByteProtocol.Decoder) (Pm : MarkedMass.Marked Bytes State Input)
    (Q : Nat) (Fr : RawCutProverCompiler.RunView → Prop)
    (g1 : AcceptedChecks40 D (MarkedMass.erase Pm) Q) (g2 : WordAlignment40 D (MarkedMass.erase Pm) Q)
    (g3 : AspisRR.Round218.HitInPrefix40Adv D Pm Q Fr) (H : Bytes → State) :
    (eval H (expE D (MarkedMass.erase Pm))).2.2 = true →
    ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (expE D (MarkedMass.erase Pm))) →
    ¬ prefixHitAdv AspisOneTx.decodePairS D Pm
        (eval H (AspisR33.ChargePrefix.charged D (MarkedMass.erase Pm))).1 →
    Fr (eval H (expE D (MarkedMass.erase Pm))) →
      ∃ _checks : LiteralAcceptanceTerminal.Checks (eval H (expE D (MarkedMass.erase Pm))).2.1.1
          ((LiteralByteProtocol.protocol D).transcript H (eval H (expE D (MarkedMass.erase Pm))).2.1.1
            (RawCutTranscriptRun.proof (RawCutWordsFromRunExecutableBin.wordsFromRun
              (eval H (expE D (MarkedMass.erase Pm)))) (eval H (expE D (MarkedMass.erase Pm))).2.1.2) 33).rounds,
        ¬ GenericNoHit.hitFrom LiteralClassifier.bad (eval H (expE D (MarkedMass.erase Pm))).2.1.1 []
          ((LiteralByteProtocol.protocol D).transcript H (eval H (expE D (MarkedMass.erase Pm))).2.1.1
            (RawCutTranscriptRun.proof (RawCutWordsFromRunExecutableBin.wordsFromRun
              (eval H (expE D (MarkedMass.erase Pm)))) (eval H (expE D (MarkedMass.erase Pm))).2.1.2) 33).rounds := by
  have h1 := g1 H
  have h2 := g2 H
  have h3 := g3 H
  unfold rounds40 CleanFacts.rounds40 at h1 h3
  generalize eval H (expE D (MarkedMass.erase Pm)) = run at h1 h2 h3 ⊢
  intro ha hc hh hf
  obtain ⟨c⟩ := h1 ha hc
  exact clean_core D (CleanFacts.stored (MarkedMass.erase Pm) H) H run.2.1.1 run.2.1.2 _ (h2 ha hc) c
    (fun hit => hh (h3 ha hc hf hit))

theorem union_at_G (D : LiteralByteProtocol.Decoder) (Pm : MarkedMass.Marked Bytes State Input)
    (Q : Nat) (N : List (Bytes × State) → Prop) (Fr : RawCutProverCompiler.RunView → Prop)
    (hq : ∀ H : Bytes → State, (eval H (MarkedMass.erase Pm)).1.length ≤ Q)
    (g3 : AspisRR.Round218.HitInPrefix40Adv D Pm Q Fr) (H : Bytes → State)
    (hFr : ¬ AspisRR.Round220.DomainPrefixAnswer (eval H (AspisR33.exp D (MarkedMass.erase Pm))).1 →
      N (eval H (AspisR33.exp D (MarkedMass.erase Pm))).1 →
      Fr (eval H (AspisR33.exp D (MarkedMass.erase Pm)))) :
    failureOrCollisionMass (Q+1111) (eval H (AspisR33.exp D (MarkedMass.erase Pm))) ≤
      indicator (badG D Pm Q N (eval H (AspisR33.exp D (MarkedMass.erase Pm)))) + 1/(2:ℚ)^126 := by
  let run := eval H (AspisR33.exp D (MarkedMass.erase Pm))
  change failureOrCollisionMass (Q+1111) run ≤ indicator (badG D Pm Q N run) + 1/(2:ℚ)^126
  by_cases hb : badG D Pm Q N run
  · have hle : failureOrCollisionMass (Q+1111) run ≤ 1 := by
      unfold failureOrCollisionMass
      apply le_trans (mean_mono ?_) (by rw [mean_const])
      intro coins
      unfold indicator
      split <;> norm_num
    simpa only [indicator, if_pos hb] using
      hle.trans (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(2:ℚ)^126))
  · have hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111) run :=
      fun h => hb (Or.inl h)
    have hh : ¬ prefixHitAdv AspisOneTx.decodePairS D Pm
        (AspisR33.HitMass.recovered D (MarkedMass.erase Pm) run).1 :=
      fun h => hb (Or.inr (Or.inl h))
    have hdpa : ¬ AspisRR.Round220.DomainPrefixAnswer run.1 :=
      fun h => hb (Or.inr (Or.inr (Or.inl h)))
    have hn : N run.1 := not_not.mp (fun h => hb (Or.inr (Or.inr (Or.inr h))))
    have he : failureOrCollisionMass (Q+1111) run = failureMass run := by
      simp only [failureOrCollisionMass, failureMass, hc, or_false]
    rw [he, indicator, if_neg hb, zero_add]
    by_cases ha : run.2.2 = true
    · have hrec : AspisR33.HitMass.recovered D (MarkedMass.erase Pm) run =
          eval H (AspisR33.ChargePrefix.charged D (MarkedMass.erase Pm)) := by
        have hexp : AspisR33.exp D (MarkedMass.erase Pm) =
            AspisR33.HitMass.projected D AspisR33.dV_aspisR33 (MarkedMass.erase Pm) := by
          unfold AspisR33.exp; rfl
        have := AspisR33.HitMass.recovered_eval D AspisR33.dV_aspisR33 (MarkedMass.erase Pm) H
        rw [← hexp] at this
        exact this
      rw [hrec] at hh
      obtain ⟨checks,hno⟩ := clean40G_at D Pm Q Fr
        (AspisR33.CleanJoin.accepted_checks40 D (MarkedMass.erase Pm) Q hq)
        (AspisR33.CleanJoin.word_alignment40 D (MarkedMass.erase Pm) Q hq) g3 H ha hc hh
        (hFr hdpa hn)
      apply le_trans (b := bankAbortMass
        (AspisWide.GSConcreteReceivedWordInputs.fromWords (initialWordsFromRun run)
          (fun _ => finalWordFromRun run)))
      · unfold failureMass
        apply mean_mono
        intro coins
        apply indicator_mono
        rintro ⟨_,hf⟩
        by_contra hn'
        obtain ⟨w,hw,_⟩ := RawRecordedPublicSpendExtractorBin.extract_of_checks_noHit_bank
          D H run checks hno coins hn'
        rw [hf] at hw
        cases hw
      · exact bankAbortMass_le _
    · have hz : failureMass run = 0 := by
        simp [failureMass, ha, indicator, mean_const]
      rw [hz]
      positivity

#print axioms clean40G_at
#print axioms union_at_G

end AspisRR.Round224
end
