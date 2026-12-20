import E2EPortHG1MorningLabelledBound

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisR1 OraclePortStoredExperimentC4
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.OracleFiniteSupport AspisRefine.Extension AspisV8PairedCommitment
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustBad AspisBlitzRustFinal
open AspisE2E.PortH.G1.ReplyCut

attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean R0C.V3.hitsChain3 GenericNoHit.hitFrom
  LiteralClassifier.bad AspisAcceptance.bad AspisR33.exp AspisR33.transcriptR33

variable {I A C F : Type} [DecidableEq I]

theorem model_verdict
    (V : C → Program I A Bool) (label : Decorate I A C F) (adv : Driver I A C F)
    (H : I → A) (n : Nat) (history : History I A C F) (r : Record I A C F)
    (member : r ∈ (eval H (simulate V label adv n history)).2) :
    r.reply.1 = (eval H (V r.context)).2 := by
  induction n generalizing history with
  | zero => exact False.elim (List.not_mem_nil member)
  | succ n ih =>
    simp only [simulate, eval_bind, eval_modelStep, eval] at member
    rcases List.mem_cons.mp member with first | rest
    · subst r
      rfl
    · exact ih _ rest

private theorem coincide_prefix
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (P : Prover) (c : EntryContext) (H : Bytes → State) (limit : Nat)
    (bound : ∀ H', (eval H' P).1.length ≤ limit)
    (image : EntryImage c (eval H P).2)
    (accepts : Transport.ModelAccepts D H (eval H P).2)
    (coincide : CirclePointsCoincide H (eval H P).2) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (limit+1111)
      ((eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1, ()) ∨
    AspisR33.HitMass.prefixHit (AspisCharge40.classifier40 AspisOneTx.decodePairS) D P
      (eval H (AspisR33.exp D P)) := by
  have accepted := (Transport.experiment_acceptance D P H).mpr accepts
  have hit := coincide_gives_hitFrom D X P c H image accepts coincide
  by_cases hc : RecordedBinaryExperimentBin.binaryCollision (limit+1111)
      (eval H (AspisR33.FailureBound.expE D P))
  · left
    change hitsBad _ emptyTable (eval H (AspisR33.exp D P)).1 at hc
    rw [AspisRR.Round190.exp_log, AspisRR.Round224.verifier_canonInput,
      AspisR33.HitMass.original_eval] at hc
    change hitsBad _ emptyTable (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1
    rw [AspisR33.HitMass.original_eval]
    exact AspisRR.RoundKS3.hitsBad_dup _ _ _ _ hc
  · exact Or.inr ((AspisR33.CleanJoin.no_third_route D P limit bound).1 H accepted hc hit)

/-- The accepted coincident-point witness belongs to the same bounded
model trace with verdict-labelled histories. -/
theorem labelled_coincide_run_covered (S : EntryContext → Bool)
    (hsub : ∀ c, S c = false → callerFilter c = false)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (label : Decorate Bytes State EntryContext F)
    (adv : Driver Bytes State EntryContext F) (k Q : Nat)
    (budget : ∀ H, ownReads (paddedModelF S D d) label adv H k History.empty ≤ Q)
    (H : Bytes → State) (r : Record Bytes State EntryContext F)
    (hr : r ∈ (eval H (simulate (paddedModelF S D d) label adv k History.empty)).2)
    (hS : S r.context = false) (hrep : r.reply.1 = true)
    (hcoinc : AspisBlitzRustBad.CirclePointsCoincide H (callerImage d r.context)) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+k*1111) (r.log, ()) ∨
      R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
        (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
          (embed (paddedModelF S D d) label adv (callerImage d)) k [] [])).1 := by
  obtain ⟨hruns, _⟩ := camp_embed_zero D AspisR33.dV_aspisR33 (paddedModelF S D d) label adv
    (callerImage d) H (paddedModelF_log S D d H) k
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  have hcamp : (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
      (embed (paddedModelF S D d) label adv (callerImage d)) k [] [])).2[i]? =
        some (toRun D AspisR33.dV_aspisR33 (callerImage d) H r) := by
    simp only [hruns, List.getElem?_map, hi, Option.map_some]
  have hik : i < k := by
    have within := (List.getElem?_eq_some_iff.mp hcamp).1
    rwa [AspisRR.RoundKS2.camp_length] at within
  have heq := Option.some.inj (hcamp.symm.trans (AspisRR.RoundKS2.camp_get D AspisR33.dV_aspisR33
    (embed (paddedModelF S D d) label adv (callerImage d)) H k [] [] i hik))
  let P := AspisRR.RoundKS2.pre D AspisR33.dV_aspisR33
    (embed (paddedModelF S D d) label adv (callerImage d)) i [] []
  have hlog : r.log = (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1 := by
    have h1 := congrArg (fun view : RunView => view.1) heq
    simpa only [toRun, AspisBlitzRustEmb.toRun, Record.verdict, List.nil_append, P] using h1
  have himgP : callerImage d r.context = (eval H P).2 := by
    have h1 := congrArg (fun v : RunView => v.2.1) heq
    simpa only [toRun, AspisBlitzRustEmb.toRun, Record.verdict, AspisR33.HitMass.original_eval, P] using h1
  have hq : ∀ H' : Bytes → State, (eval H' P).1.length ≤ Q + i*1111 := by
    intro H'
    have h1 := AspisBlitzRustCampW3.model_prefix_reads D
      (embed (paddedModelF S D d) label adv (callerImage d)) H' k [] [] i hik
    rw [AspisBlitzRustCamp.separatedDecision_eq_transportDecision] at h1
    have h2 := (camp_embed_zero D AspisR33.dV_aspisR33 (paddedModelF S D d) label adv
      (callerImage d) H' (paddedModelF_log S D d H') k).2
    have h3 := budget H'
    dsimp only [P]
    omega
  have pre_eq : P = AspisRR.RoundKS2.pre D AspisR33.dV_aspisR33
      (embed (paddedModelF S D d) label adv (callerImage d)) i [] [] := rfl
  clear_value P
  have spec := callerImage_spec d r.context (hsub r.context hS)
  rw [himgP] at spec hcoinc
  have hreply := model_verdict (paddedModelF S D d) label adv H k History.empty r hr
  rw [paddedModelF_admitted S D d r.context hS] at hreply
  unfold modelOnImage at hreply
  rw [himgP] at hreply
  have hm : Transport.ModelAccepts D H (eval H P).2 := by
    unfold Transport.ModelAccepts
    rw [← hreply, hrep]
  rcases coincide_prefix D X P r.context H (Q+i*1111) hq spec hm hcoinc with collision | hit
  · left
    rw [hlog]
    exact AspisBlitzRustEmb.coll_mono _ (by omega) _ _ collision
  · right
    rw [pre_eq] at hit
    exact AspisRR.RoundKS3.hit_transport D (embed (paddedModelF S D d) label adv (callerImage d)) k H i hik hit

/-- The original hit allowance on the actual rich-feedback embedding.
The original whole-log collision allowance covers the other route. -/
theorem labelled_F1_coincide_hit_mass
    (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Driver Bytes State EntryContext FeedbackSymbol) (Q B : Nat)
    (budget : ∀ H,
      ownReads (paddedModelF S D d) sourceLabel adv H B History.empty ≤ Q + 11*B) :
    lazyMean (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
      (embed (paddedModelF S D d) sourceLabel adv (callerImage d)) B [] []) emptyTable
      (fun v => indicator (R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      ((Q + 11*B : Nat) : ℚ) * AspisPerStep.RowStarts.capMax +
        (B : ℚ) * AspisRowStarts40.verifierCharge40 := by
  rw [← AspisBlitzRustCamp.separatedDecision_eq_transportDecision]
  apply AspisRR.RoundKS16.nodeC_hit_mass
  intro H
  rw [AspisBlitzRustCamp.separatedDecision_eq_transportDecision,
    (camp_embed_zero D AspisR33.dV_aspisR33 (paddedModelF S D d) sourceLabel adv
      (callerImage d) H (paddedModelF_log S D d H) B).2]
  exact budget H

#print axioms labelled_coincide_run_covered
#print axioms labelled_F1_coincide_hit_mass
end AspisE2E.PortH.G1.Labelled
