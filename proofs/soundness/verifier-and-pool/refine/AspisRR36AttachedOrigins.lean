import AspisRR36PrefixOrigins

/-! Apply the index-preserving join to the actual recovered RR row prefix.
No root-observer association or verifier-score comparison is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round36
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33 AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
open AspisRR.VisitTrace
variable {Tape : Type}

/-- The witness remains a site of the recovered prefix. In each origin arm,
the full-log completion starts at that site's SAME index, table and address.
In particular the verifier arm does not quantify over suffix-only starts. -/
theorem attached_prefix_indexed (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State AspisRR.Outcome) (T : Trace Tape (AspisRR.Outcome × Bool))
    (same : erase T = AspisRR.experiment D dV_aspisR33 P) (H : Bytes → State)
    (hit : Round34.AttachedPrefixAt D (Round34.forgeryProver P) H) :
    let pre := (eval H (ChargePrefix.charged D (Round34.forgeryProver P))).1
    let cls := FinalClassifier
      (fun _ => Round35.exactWhole D (Round34.forgeryProver P) (snapshot H T)) (snapshot H T).output
    ∃ s ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable pre,
      siteHit AspisRows40.FinalStarts.decFinal cls s ∧ s.index < pre.length ∧
      ∃ after, (run H T).1 = pre ++ after ∧
        extendSite s after ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable (run H T).1 ∧
        siteHit AspisRows40.FinalStarts.decFinal cls (extendSite s after) ∧
        ((run H T).2.2.1[s.index]? = some .adversary ∧
          LoggedHit .adversary AspisRows40.FinalStarts.decFinal cls (run H T).2.2.1 emptyTable (run H T).1 ∨
         (run H T).2.2.1[s.index]? = some .sampler ∧
          LoggedHit .sampler AspisRows40.FinalStarts.decFinal cls (run H T).2.2.1 emptyTable (run H T).1 ∨
         (run H T).2.2.1[s.index]? = some .simulator ∧
          LoggedHit .simulator AspisRows40.FinalStarts.decFinal cls (run H T).2.2.1 emptyTable (run H T).1 ∨
         (run H T).2.2.1[s.index]? = some .verifier ∧
          LoggedHit .verifier AspisRows40.FinalStarts.decFinal cls (run H T).2.2.1 emptyTable (run H T).1) := by
  intro pre cls
  have classifier := Round35.classifier_at D P T same H
  obtain ⟨s,member,hitS⟩ := hit
  change siteHit AspisRows40.FinalStarts.decFinal
    (attached (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (ChargePrefix.charged D (Round34.forgeryProver P))).2.1.1
      (Round34.finalWholeAt D (Round34.forgeryProver P) H (run H T).2.1)) s at hitS
  rw [classifier] at hitS
  change siteHit AspisRows40.FinalStarts.decFinal cls s at hitS
  have logs := congrArg Prod.fst (Round34.original_view D dV_aspisR33 P H)
  change (eval H (AspisRR.experiment D dV_aspisR33 P)).1 =
    (eval H (HitMass.original D dV_aspisR33 (Round34.forgeryProver P))).1 at logs
  have trace := congrArg Prod.fst (run_projection H T)
  rw [same] at trace
  obtain ⟨after,eq⟩ := Round34.row_prefix_original D (Round34.forgeryProver P) H
  rw [Round32.rowCampaign_trace] at eq
  have full : (run H T).1 = pre ++ after := trace.trans (logs.trans eq)
  have aligned : (run H T).2.2.1.length = (pre ++ after).length := by
    rw [← full]; exact origins_length H T
  obtain ⟨origin,atOrigin,selected,idx,bound,extended,logged⟩ :=
    prefix_site_origin AspisRows40.FinalStarts.decFinal cls pre after (run H T).2.2.1
      aligned emptyTable s member hitS
  rw [← full] at selected logged
  refine ⟨s,member,hitS,bound,after,full,selected,extended,?_⟩
  cases origin with
  | adversary => exact Or.inl ⟨atOrigin,logged⟩
  | sampler => exact Or.inr (Or.inl ⟨atOrigin,logged⟩)
  | simulator => exact Or.inr (Or.inr (Or.inl ⟨atOrigin,logged⟩))
  | verifier => exact Or.inr (Or.inr (Or.inr ⟨atOrigin,logged⟩))

#print axioms attached_prefix_indexed
#check @attached_prefix_indexed
end AspisRR.Round36
end
