import AspisRR256PaidReader
import AspisRR251Charge

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round257
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisRR.Operational AspisRR.VisitTrace OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round216 AspisRR.Round222 AspisRR.Round223
open AspisRR.Round224 AspisRR.Round226 AspisRR.Round228
attribute [local instance] Classical.propDecidable

/-- A forged row answer is included in the paid-address union, for every
accepted submission in the canonical block decomposition. -/
theorem forged_row_answer_union {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (hit : Bytes → State → Prop) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      GoodK tape D H bs 0 ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
      bs = pre ++ KBlk.sub L inp true V :: post →
      let before := pre.flatMap KBlk.log ++ L
      ∀ (a : Bytes) (T : Table Bytes State),
      (∀ b z, T b = some z → (b,z) ∈ before ++ V) →
      AspisRows40.FinalStarts.decFinal a T ≠ none → NodeInert (before ++ V) →
      FS.firstReads (fun _ => none) (before ++ V) ≤ Q →
      ∀ (j : Nat) (u : State),
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,u) →
      ¬ Round243.ReusedK bs (pre.filter KBlk.isSub).length →
      ¬ BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) →
      ¬ AspisRR.Round220.DomainPrefixAnswer (before ++ V) →
      indicator (hit a u) ≤
        ∑ x ∈ (Round255.paidAddresses ((run H (genNK tape C D)).1.zip
          (run H (genNK tape C D)).2.2.1)).toFinset, indicator (hit x (H x)) := by
  obtain ⟨bs, lg, og, good, charged⟩ :=
    Round251.forged_start_charged_once tape C D H iv Q 0 0 (le_refl 0) (le_refl 0)
  refine ⟨bs, lg, og, good, ?_⟩
  intro pre post L V inp eq before a T hT dec inert budget j u hj noreuse nocoll nodomain
  obtain ⟨root, hroot, row, first, classified⟩ :=
    charged pre post L V inp eq a T hT dec inert budget j u hj noreuse nocoll nodomain
  have full : (run H (genNK tape C D)).1 = (before ++ V) ++ post.flatMap KBlk.log := by
    rw [lg, eq]
    simp [before, KBlk.log, List.flatMap_append, List.append_assoc]
  have hu : u = H a := by
    have hv := good_sub_splitK tape D H pre post L inp true V 0 (by rw [← eq]; exact good)
    have hv1 : V = (eval H (AspisR33.Decision.verifier D inp.stored
      (AspisR33.dV_aspisR33 inp.stored) inp.statement inp.proof)).1 := congrArg Prod.fst hv
    have ha : (eval H (AspisR33.Decision.verifier D inp.stored
      (AspisR33.dV_aspisR33 inp.stored) inp.statement inp.proof)).2 = true := (congrArg Prod.snd hv).symm
    obtain ⟨_, _, _, hV, _, _, _, _⟩ := accepted_verifier_chained D inp.stored H inp.statement inp.proof ha before
    have hm : (a,u) ∈ (run H (genNK tape C D)).1 := by
      rw [full]
      apply List.mem_append_left
      apply List.mem_append_right
      rw [hv1, hV]
      exact List.mem_append_left _ (List.mem_of_getElem? hj)
    have hc := FS.eval_consistent H (erase (genNK tape C D))
    rw [← run_projection H (genNK tape C D)] at hc
    exact hc (a,u) hm
  apply le_trans (b := indicator (∃ (before rest : List (Bytes × State)) (a : Bytes) (i : Nat)
      (u : State) (o : Origin),
      (run H (genNK tape C D)).1 = before ++ rest ∧
      before[i]? = some (a,u) ∧
      (run H (genNK tape C D)).2.2.1[i]? = some o ∧
      (∀ j, j < i → ∀ v, before[j]? ≠ some (a,v)) ∧
      (o = Origin.adversary ∨ o = Origin.verifier) ∧ hit a u))
  · apply indicator_mono
    intro hh
    rcases classified with ⟨i, u', o, rd, ori, least, paid, score⟩ | ⟨_, i, u', rd, ori, least, score⟩
    · have prefeq : (run H (genNK tape C D)).1 = before ++ (V ++ post.flatMap KBlk.log) := by
        simpa [List.append_assoc] using full
      have consistent : u' = H a := by
        have hc := FS.eval_consistent H (erase (genNK tape C D))
        rw [← run_projection H (genNK tape C D)] at hc
        apply hc (a,u')
        rw [prefeq]
        exact List.mem_append_left _ (List.mem_of_getElem? rd)
      exact ⟨before, _, a, i, u', o, prefeq, rd, ori, least,
        paid.imp_right (fun h => h.1), by simpa [hu, consistent] using hh⟩
    · have consistent : u' = H a := by
        have hc := FS.eval_consistent H (erase (genNK tape C D))
        rw [← run_projection H (genNK tape C D)] at hc
        apply hc (a,u')
        rw [full]
        exact List.mem_append_left _ (List.mem_of_getElem? rd)
      exact ⟨before ++ V, _, a, i, u', Origin.verifier, full, rd, ori, least,
        Or.inr rfl, by simpa [hu, consistent] using hh⟩
  · exact Round256.classified_answer_hit_union tape C D H hit

#print axioms forged_row_answer_union
end AspisRR.Round257
end
