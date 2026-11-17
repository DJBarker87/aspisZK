import AspisRR29VerifierLocalization
import AspisR33Experiment

/-! Complete verifier charge. Both row-prefix starts (with the entire
terminal suffix) and terminal starts are charged. This conservative reduction
uses the proved 975 issued-call terminal bound; it does not assert that the
terminal decoder charge vanishes. Model result, not emitted refinement. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.AdaptiveFirstReadLaw
open AspisRR.LazyContext
open AspisPerStep.WeightedFirstRead
open AspisR1 OraclePortStoredExperimentC4 DecodedFirstReadUnionBound
open AspisRR.Repaired AspisRR.Operational
variable {Tape Seed O X M C Y : Type}
attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisR33.dV_aspisR33 AspisRowStarts40.verifierCharge40
  AspisPerStep.RowStarts.capMax

/-- Explicit conservative terminal allowance, kept separate from row charge. -/
def verifierFullCharge : ℚ := AspisRowStarts40.verifierCharge40 +
  975 * AspisPerStep.RowStarts.capMax

theorem verifier_full_weight (D : LiteralByteProtocol.Decoder) (input : Input)
    (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1 ≤
      verifierFullCharge := by
  let row := eval H (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
    ⟨input.statement,[]⟩)
  let tail := (eval H (AspisR33.dV_aspisR33 input.stored
    (LiteralTranscript.erasePrefix row.2) (LiteralTranscript.erase (input.proof 40)))).1
  have rows : decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      row.1 ≤ AspisRowStarts40.verifierCharge40 := by
    simpa only [AspisR33.Starts.verifier, eval_bind, eval, List.append_nil] using
      AspisR33.RowStarts40.verifier_weight40 D input.stored (fun _ _ => true) H
        input.statement input.proof T
  have tailCount := DecoderQueryAccounting.starts_le_queries AspisRows40.FinalStarts.decFinal
    (applyTrace T row.1) tail
  have tailLength : tail.length ≤ 975 := AspisR33.decision_budgetSR33 input.stored H
    (LiteralTranscript.erasePrefix row.2) (LiteralTranscript.erase (input.proof 40))
  have tailWeight := decoderFirstWeight_le_count_mul AspisRows40.FinalStarts.decFinal
    AspisCharge40.charge40 AspisPerStep.RowStarts.capMax
    AspisRowStarts40.charge40_le_capMax (applyTrace T row.1) tail
  have count : (DecodedFirstReadUnionBound.decoderFirstReads AspisRows40.FinalStarts.decFinal
      (applyTrace T row.1) tail : ℚ) ≤ 975 := by exact_mod_cast tailCount.trans tailLength
  rw [AspisR33.HitMass.verifier, AspisR33.Decision.verifier, eval_bind]
  change decoderFirstWeight _ _ T (row.1 ++ tail) ≤ _
  rw [decoderFirstWeight_append]
  unfold verifierFullCharge
  exact add_le_add rows (tailWeight.trans
    (mul_le_mul_of_nonneg_right count AspisPerStep.RowStarts.capMax_nonneg))

def fullVerifier (D : LiteralByteProtocol.Decoder) (input : Input) :
    Program Bytes State (Unit × Bool) :=
  bind (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input) (fun ok => .done ((),ok))

/-- Whole-block causal event; terminal starts are included by the library
hitsChain3 on the FULL log, not removed at the row boundary. -/
theorem verifier_full_mass (D : LiteralByteProtocol.Decoder) (input : Input)
    (T : Table Bytes State) :
    lazyMean (fullVerifier D input) T
      (fun r => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) T r.1)) ≤ verifierFullCharge := by
  apply weighted_decoded_first_read_bound _ _ AspisCharge40.charge40
  · exact AspisCharge40.decFinal_le_charge40 AspisOneTx.decodePairS
  · apply weightedReadsBound_of_traces
    intro H
    simpa only [fullVerifier, eval_bind, eval, List.append_nil] using
      verifier_full_weight D input (complete T H) T

/-- Track the incoming table and full verifier log, under an adaptive prior. -/
def verifierCampaign (D : LiteralByteProtocol.Decoder) (P : Program Bytes State Input) :
    Program Bytes State (Table Bytes State × List (Bytes × State)) :=
  bind (track P ⟨emptyTable,[],[]⟩) fun ih =>
    bind (track (fullVerifier D ih.1)
      ⟨ih.2.table,[],[]⟩) fun vh => .done (ih.2.table,vh.2.log)

theorem verifier_campaign_mass (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Input) :
    lazyMean (verifierCampaign D P) emptyTable (fun r => AspisRR.VerifierPrefix.score r.2) ≤
      verifierFullCharge := by
  unfold verifierCampaign
  rw [AspisRR.LazyContext.bind_law]
  have bound : lazyMean (track P ⟨emptyTable,[],[]⟩) emptyTable
      (fun r => lazyMean
        (bind (track (fullVerifier D r.2.1)
          ⟨r.2.2.table,[],[]⟩) fun vh => .done (r.2.2.table,vh.2.log))
        (finalTable emptyTable r.1) (fun s => AspisRR.VerifierPrefix.score s.2)) ≤
      lazyMean (track P ⟨emptyTable,[],[]⟩) emptyTable (fun _ => verifierFullCharge) := by
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    rw [track_eval]
    simp only [AspisRR.LazyContext.bind_law, lazyMean]
    have law := AspisRR.VerifierPrefix.track_output_law
      (fullVerifier D (eval H P).2)
      ⟨finalTable emptyTable (eval H P).1,[],[]⟩
      (finalTable emptyTable (eval H P).1)
      (fun vh => AspisRR.VerifierPrefix.score (finalTable emptyTable (eval H P).1,vh.2.log))
    dsimp only [finalTable] at law ⊢
    rw [law]
    simpa only [AspisRR.VerifierPrefix.score, List.nil_append, finalTable] using
      verifier_full_mass D (eval H P).2 (finalTable emptyTable (eval H P).1)
  simpa only [lazyMean_const] using bound

theorem hits_mono (dec : Dec X M C Bytes State Y)
    (bad good : Prefix X M C → M → Table Bytes State → C → Prop)
    (imp : ∀ p m t c, bad p m t c → good p m t c)
    (t : Table Bytes State) (log : List (Bytes × State)) :
    hitsChain3 dec bad t log → hitsChain3 dec good t log := by
  induction log generalizing t with
  | nil => exact False.elim
  | cons av rest ih =>
      rcases av with ⟨a,v⟩
      rintro (⟨fresh,own,pend,g,p,m,c,hd,hf,hb⟩ | tail)
      · exact Or.inl ⟨fresh,own,pend,g,p,m,c,hd,hf,imp p m t c hb⟩
      · exact Or.inr (ih _ tail)

theorem verifier_block_generic
    (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    let G := game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let E := experiment D d G
    LoggedHit .verifier dec bad (snapshot H E).origins emptyTable (snapshot H E).log ↔
      hitsChain3 dec bad
        (advance emptyTable (eval H (erase G)).1)
        (eval H (AspisR33.HitMass.verifier D d (eval H (erase G)).2.forgery)).1 := by
  intro G E
  change LoggedHit .verifier _ _ (run H E).2.2.1 emptyTable (run H E).1 ↔ _
  rw [loggedHit_eq]
  change OriginHit .verifier _ _ H (seq G _) emptyTable [] ↔ _
  rw [originHit_seq]
  have absent := game_no_verifier_start dec bad sample code nc pc adv H
    0 [] [] 0 ⟨emptyTable,[],[]⟩ emptyTable
    ((eval H (erase (seq (lift (Tape := Tape) .verifier (AspisR33.HitMass.verifier D d
      (eval H (erase G)).2.forgery)) (fun ok => .done ((eval H (erase G)).2,ok))))).1 ++ [])
  rw [or_iff_right absent, originHit_seq, originHit_lift]
  simp only [OriginHit, mark, AspisRR.MarkedMass.Hit, true_and, or_false,
    erase, eval, List.append_nil]
  have exactHit := hits_append_exact dec bad
    (advance emptyTable (eval H (erase G)).1)
    (eval H (AspisR33.HitMass.verifier D d (eval H (erase G)).2.forgery)).1 []
  simpa only [List.append_nil, hitsChain3, or_false] using exactHit.symm

/-- Charged reduction of BOTH arms of final_verifier_rows_terminal for the
actual model terminal decision. No condition on the sampler/code/prior work. -/
theorem final_verifier_charged
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (whole : FinalWhole) :
    let G := game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let P := experiment D AspisR33.dV_aspisR33 G
    lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .verifier whole r.2)) ≤
      verifierFullCharge := by
  intro G P
  let prior := bind (erase G) (fun o => .done o.forgery)
  have transport : lazyMean (verifierCampaign D prior) emptyTable
      (fun r => AspisRR.VerifierPrefix.score r.2) =
      lazyMean (observe P) emptyTable (fun r => indicator
        (LoggedHit .verifier AspisRows40.FinalStarts.decFinal
          (AspisCharge40.classifier40 AspisOneTx.decodePairS) r.2.origins emptyTable r.2.log)) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    rw [eval_observe]
    have block := verifier_block_generic AspisRows40.FinalStarts.decFinal
      (AspisCharge40.classifier40 AspisOneTx.decodePairS) sample code nc pc adv D
      AspisR33.dV_aspisR33 H
    dsimp only at block
    dsimp only [Prod.fst, Prod.snd]
    change AspisRR.VerifierPrefix.score (eval H (verifierCampaign D prior)).2 =
      indicator (LoggedHit .verifier AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) (snapshot H P).origins
        emptyTable (snapshot H P).log)
    rw [block]
    simp only [verifierCampaign, prior, eval_bind, track_eval, eval, List.append_nil,
      AspisRR.VerifierPrefix.score, advance, finalTable, List.nil_append, fullVerifier]
    rfl
  have bound := verifier_campaign_mass D prior
  rw [transport] at bound
  apply le_trans _ bound
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  rw [eval_observe]
  apply indicator_mono
  exact loggedHit_mono .verifier _ _ _ (fun _ _ _ _ h => h.1) _ _ _

#print axioms verifier_full_weight
#print axioms verifier_full_mass
#print axioms verifier_campaign_mass
#print axioms hits_mono
#print axioms verifier_block_generic
#check @final_verifier_charged
#print axioms final_verifier_charged
end AspisRR.VisitTrace
end
