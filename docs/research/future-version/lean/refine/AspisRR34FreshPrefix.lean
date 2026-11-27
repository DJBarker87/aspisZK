import AspisRR34ExtractorTransport
import AspisRR27ClassifierResiduals

/-! The SAME complete-log RR failure reaches the exact final transcript on
the recovered charged prefix, or the existing private bank abort. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round34
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33 AspisRR.FinalTranscriptClassifier AspisRR.KSSelectedScan
attribute [local irreducible] transcriptR33 GenericNoHit.hitFrom AspisAcceptance.bad
  ChargePrefix.charged FS2.Protocol.transcript RawRecordedPublicSpendExtractorBin.extract

/-- An exact FinalWhole at this completed oracle execution, not an independently
chosen transcript. The H index is explicit: FinalWhole alone has only output,
whereas the actual challenges also depend on the complete oracle log. -/
def finalWholeAt (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    VisitTrace.FinalWhole := fun _ =>
  (transcriptR33 (pr D) (eval H (canon P)).2.stored H
    (eval H (ChargePrefix.charged D P)).2.1.1
    (eval H (ChargePrefix.charged D P)).2.1.2 40).rounds

def AttachedPrefixAt (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) : Prop :=
  ∃ site ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable
      (eval H (ChargePrefix.charged D P)).1,
    siteHit AspisRows40.FinalStarts.decFinal
      (attached (AspisAcceptance.bad AspisOneTx.decodePairS)
        (eval H (ChargePrefix.charged D P)).2.1.1
        (finalWholeAt D P H (⟨(eval H P).2,[],[],0,0⟩,true))) site

/-- No hit assertion is made for a private bank abort. The root-fresh conjunct
is preserved verbatim alongside the attached hit; no event is weakened. -/
theorem freshKS_prefix_or_bank (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Outcome) (B : Nat)
    (budget : ∀ H : Bytes → State, (eval H P).1.length ≤ B)
    (produced : Run → List State) (H : Bytes → State) (c : HonestIdeal.Coins)
    (fresh : RootSplit.FreshKS produced
      (eval H (AspisRR.experiment D dV_aspisR33 P)) c)
    (clean : ¬ RecordedBinaryExperimentBin.binaryCollision (B+1111)
      (eval H (AspisR33.exp D (forgeryProver P)))) :
    (¬ RootSplit.Reused produced (eval H (AspisRR.experiment D dV_aspisR33 P)) ∧
      AttachedPrefixAt D (forgeryProver P) H) ∨
    GSConcreteByteDecoderBank.failed
      (AspisWide.GSConcreteReceivedWordInputs.fromWords
        (RawCutWordsFromRunExecutableBin.initialWordsFromRun
          (eval H (AspisR33.exp D (forgeryProver P))))
        (fun _ => RawCutWordsFromRunExecutableBin.finalWordFromRun
          (eval H (AspisR33.exp D (forgeryProver P))))) c := by
  classical
  let A := forgeryProver P
  have cap : ∀ H : Bytes → State, (eval H A).1.length ≤ B := by
    intro H'
    simpa only [A, forgeryProver, eval_bind, eval, List.append_nil] using budget H'
  obtain ⟨accept,failed⟩ := freshKS_transport D P produced H c fresh
  have checks := CleanJoin.accepted_checks40 D A B cap H accept clean
  by_cases hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (FailureBound.expE D A)).2.1.1 []
      (FailureBound.rounds40 D A H (eval H (FailureBound.expE D A)))
  · have attachedHit := Round33.accepted_prefix_attached D A B cap H accept clean
    have hh := hit
    unfold FailureBound.rounds40 CleanFacts.rounds40 at hh
    rw [CleanFacts.same_transcript] at hh
    exact Or.inl ⟨fresh.2, attachedHit hh⟩
  · obtain ⟨ck⟩ := checks
    obtain ⟨old,nohit⟩ := FailureBound.clean_core D (CleanFacts.stored A H) H _ _ _
      (CleanJoin.word_alignment40 D A B cap H accept clean) ck hit
    apply Or.inr
    by_contra bank
    obtain ⟨w,hw,_⟩ := RawRecordedPublicSpendExtractorBin.extract_of_checks_noHit_bank
      D H _ old nohit c bank
    rw [failed] at hw
    cases hw

#print axioms finalWholeAt
#print axioms freshKS_prefix_or_bank
#check @freshKS_prefix_or_bank
end AspisRR.Round34
end
