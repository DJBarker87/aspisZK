import AspisRR27FinalSimulatorMass
import AspisRR26PaidAttachment

/-! Join the proved paid and simulator-origin bounds, retaining the exact
sampler and verifier residual events. This is NOT a KSFailure bound. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
open AspisR1 OraclePortStoredExperimentC4
variable {Tape O X M C Y : Type}
attribute [local instance] Classical.propDecidable

theorem loggedHit_mono (origin : Origin) (dec : Dec X M C Bytes State Y)
    (bad good : Prefix X M C → M → Table Bytes State → C → Prop)
    (implies : ∀ p m t c, bad p m t c → good p m t c)
    (origins : List Origin) (t : Table Bytes State) (log : List (Bytes × State)) :
    LoggedHit origin dec bad origins t log → LoggedHit origin dec good origins t log := by
  induction origins generalizing t log with
  | nil => exact False.elim
  | cons actual rest ih =>
      cases log with
      | nil => exact False.elim
      | cons av log =>
          rcases av with ⟨a,v⟩
          rintro (⟨eq,fresh,own,pend,g,p,m,c,decoded,follow,hit⟩ | tail)
          · exact Or.inl ⟨eq,fresh,own,pend,g,p,m,c,decoded,follow,implies p m t c hit⟩
          · exact Or.inr (ih _ _ tail)

/-- Same four-way partition for the ACTUAL final classifier, with no
replacement by hits on unrelated successfully decoded transcripts. -/
theorem final_four_way (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (H : Bytes → State) (P : Trace Tape O) :
    (∃ site ∈ scan dec 0 emptyTable (run H P).1, siteHit dec bad site) ↔
      LoggedHit .adversary dec bad (run H P).2.2.1 emptyTable (run H P).1 ∨
      LoggedHit .sampler dec bad (run H P).2.2.1 emptyTable (run H P).1 ∨
      LoggedHit .simulator dec bad (run H P).2.2.1 emptyTable (run H P).1 ∨
      LoggedHit .verifier dec bad (run H P).2.2.1 emptyTable (run H P).1 := by
  rw [← hit_iff]
  rw [loggedHit_eq, loggedHit_eq, loggedHit_eq, loggedHit_eq]
  simp only [OriginHit, List.append_nil]
  rw [congrArg Prod.fst (run_projection H P)]
  exact hit_four_way dec bad P H emptyTable

abbrev FinalWhole := (Outcome × Bool) →
  List (LiteralTranscript.Message × LiteralTranscript.Challenge)

def FinalClassifier (whole : FinalWhole) (o : Outcome × Bool) : AspisRec40.HitMass.Classifier :=
  attached (AspisAcceptance.bad AspisOneTx.decodePairS) o.1.forgery.statement (whole o)

def FinalOriginHit (origin : Origin) (whole : FinalWhole)
    (s : Snapshot Tape (Outcome × Bool)) : Prop :=
  LoggedHit origin AspisRows40.FinalStarts.decFinal (FinalClassifier whole s.output)
    s.origins emptyTable s.log

def FreshFinalHit (drawn : DrawsObserver Tape) (whole : FinalWhole)
    (s : Snapshot Tape (Outcome × Bool)) : Prop :=
  (∀ v ∈ s.visits, ∀ root ∈ ParsedAttachment.parsedRoots s.output.1.forgery.stored,
    root ∉ (drawn v.publicInput v.history v.call).roots) ∧
  ∃ site ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable s.log,
    siteHit AspisRows40.FinalStarts.decFinal (FinalClassifier whole s.output) site

def PaidHit (s : Snapshot Tape (Outcome × Bool)) : Prop :=
  LoggedHit .adversary AspisRows40.FinalStarts.decFinal
    (AspisCharge40.classifier40 AspisOneTx.decodePairS) s.origins emptyTable s.log

/-- The final-adaptive filter is used only as a subevent of the causal paid
classifier; it is never supplied as the classifier in a paid mass premise. -/
theorem final_adversary_sub_paid (whole : FinalWhole) (s : Snapshot Tape (Outcome × Bool)) :
    FinalOriginHit .adversary whole s → PaidHit s :=
  loggedHit_mono _ _ _ _ (fun _ _ _ _ hit => hit.1) _ _ _

theorem final_residual_score (drawn : DrawsObserver Tape) (whole : FinalWhole)
    (H : Bytes → State) (P : Trace Tape (Outcome × Bool)) :
    indicator (FreshFinalHit drawn whole (snapshot H P)) ≤
      indicator (PaidHit (snapshot H P)) +
        (indicator (FinalOriginHit .sampler whole (snapshot H P)) +
          (indicator (FreshSimulatorStart drawn whole (snapshot H P)) +
            indicator (FinalOriginHit .verifier whole (snapshot H P)))) := by
  have partition := final_four_way AspisRows40.FinalStarts.decFinal
    (FinalClassifier whole (run H P).2.1) H P
  have inclusion : FreshFinalHit drawn whole (snapshot H P) →
      PaidHit (snapshot H P) ∨ FinalOriginHit .sampler whole (snapshot H P) ∨
        FreshSimulatorStart drawn whole (snapshot H P) ∨ FinalOriginHit .verifier whole (snapshot H P) := by
    rintro ⟨fresh,hit⟩
    rcases partition.mp hit with adv | sample | sim | ver
    · exact Or.inl (final_adversary_sub_paid whole _ adv)
    · exact Or.inr (Or.inl sample)
    · exact Or.inr (Or.inr (Or.inl ⟨fresh,sim⟩))
    · exact Or.inr (Or.inr (Or.inr ver))
  exact (indicator_mono inclusion).trans
    ((indicator_or_le _ _).trans (add_le_add (le_refl _) ((indicator_or_le _ _).trans
      (add_le_add (le_refl _) (indicator_or_le _ _)))))

theorem operational_paid_observed_mass {n : Nat}
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Fin n) (adv : Adversary) (Q_H : Nat)
    (limit : AspisRR.OperationalOrigins.HashLimit adv Q_H)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    lazyMean (observe P) emptyTable (fun r => indicator (PaidHit r.2)) ≤
      (Q_H : ℚ) * AspisPerStep.RowStarts.capMax := by
  intro P
  have equality : lazyMean (observe P) emptyTable (fun r => indicator (PaidHit r.2)) =
      lazyMean (AspisRR.MarkedMass.erase (mark (choose .adversary) P)) emptyTable
        (fun r => indicator (AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
          (AspisCharge40.classifier40 AspisOneTx.decodePairS) (mark (choose .adversary) P) emptyTable r.1)) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    rw [eval_observe]
    apply indicator_iff
    simp only [PaidHit, snapshot]
    rw [loggedHit_eq]
    simp only [OriginHit, List.append_nil, erase_mark]
  rw [equality]
  apply AspisRR.MarkedMass.paid_hit_count_mass _ _ _ AspisPerStep.RowStarts.capMax_nonneg
  · intro a T own pend g decoded
    exact (AspisCharge40.decFinal_le_charge40 AspisOneTx.decodePairS a T own pend g decoded).trans
      (AspisRowStarts40.charge40_le_capMax a T)
  · exact paid_count sample code nc pc adv Q_H limit D d

/-- Quantitative join of the proved arms. Sampler and verifier terms are
EXACT residual masses; no KS or reuse estimate is hidden in a hypothesis. -/
theorem final_classifier_mass_with_residuals (iv : State) (Q Q_H n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (S : AspisRR.Repaired.Simulator Tape)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code) (law : ConditionalTableLawFixed S n code)
    (drawn : DrawsObserver Tape) (path : PathsObserver Tape) (source : SourcePathsFixed S drawn path)
    (nc pc : Nat → Fin n) (adv : Adversary)
    (limit : AspisRR.OperationalOrigins.HashLimit adv Q_H)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) :
    let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H : Bytes → State, firstReads emptyTable (eval H (erase P)).1 ≤ Q) →
    (∀ H : Bytes → State, ∀ v ∈ (run H P).2.2.2,
      DecoderPathsFixed H (run H P).1 v.history v.call (path v.publicInput v.history v.call)
        (ParsedAttachment.finalObserver (run H P).2.1.1.forgery (whole (run H P).2.1) v.history v.after)) →
    lazyMean (observe P) emptyTable (fun r => indicator (FreshFinalHit drawn whole r.2)) ≤
      (Q_H : ℚ) * AspisPerStep.RowStarts.capMax +
        (lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .sampler whole r.2)) +
          (BinCombinedMerkleCollision.kappa Q +
            lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .verifier whole r.2)))) := by
  intro P budget decoder
  have split : lazyMean (observe P) emptyTable (fun r => indicator (FreshFinalHit drawn whole r.2)) ≤
      lazyMean (observe P) emptyTable (fun r => indicator (PaidHit r.2)) +
        (lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .sampler whole r.2)) +
          (lazyMean (observe P) emptyTable (fun r => indicator (FreshSimulatorStart drawn whole r.2)) +
            lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .verifier whole r.2)))) := by
    rw [← lazyMean_add, ← lazyMean_add, ← lazyMean_add]
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    rw [eval_observe]
    exact final_residual_score drawn whole H P
  exact split.trans (add_le_add
    (operational_paid_observed_mass sample code nc pc adv Q_H limit D d)
    (add_le_add (le_refl _) (add_le_add
      (operational_fresh_simulator_start_mass iv Q n c sample S code provider law drawn path source
        nc pc adv D d whole budget decoder) (le_refl _))))

#check @loggedHit_mono
#print axioms loggedHit_mono
#check @final_four_way
#print axioms final_four_way
#check @final_adversary_sub_paid
#print axioms final_adversary_sub_paid
#check @final_residual_score
#print axioms final_residual_score
#check @operational_paid_observed_mass
#print axioms operational_paid_observed_mass
#check @final_classifier_mass_with_residuals
#print axioms final_classifier_mass_with_residuals
end AspisRR.VisitTrace
end
