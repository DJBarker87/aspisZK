import AspisRR244Binding
import AspisRR238Prefix
import AspisRR239First

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round244
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216 AspisRR.Round222 AspisRR.Round223
open AspisRR.Round224 AspisRR.Round226 AspisRR.Round228 AspisRR.Round229 AspisRR.Round230 AspisRR.Round236 AspisRR.Round238
attribute [local instance] Classical.propDecidable

theorem prefix_read_classified_good {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      GoodK tape D H bs 0 ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
      bs = pre ++ KBlk.sub L inp true V :: post →
      let before := pre.flatMap KBlk.log ++ L
      ∀ (i : Nat) (a : Bytes) (u : State) (o : VisitTrace.Origin), i < before.length →
      before[i]? = some (a,u) →
      (run H (genNK tape C D)).2.2.1[i]? = some o →
      ∀ (T : Table Bytes State), (∀ b z, T b = some z → (b,z) ∈ before ++ V) →
      AspisRows40.FinalStarts.decFinal a T ≠ none → NodeInert (before ++ V) →
      FS.firstReads (fun _ => none) (before ++ V) ≤ Q →
      ∀ (j : Nat) (u' : State),
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,u') →
      o = VisitTrace.Origin.adversary ∨ o = VisitTrace.Origin.verifier ∨
      ∃ root : State, LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root ∧
        ((∃ w : Invocation SRun, w ∈ pre.flatMap KBlk.vis ∧
          root ∈ (Round47.drawn w.publicInput w.history w.call).roots) ∨
          BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) ∨
          AspisRR.Round220.DomainPrefixAnswer (before ++ V)) := by
  obtain ⟨bs, lg, og, vs, _, _, _, good⟩ := genNK_blocks tape C D H
  have binding := prefix_honest_forged_binding_good tape C D H iv Q bs lg og vs good
  refine ⟨bs, lg, og, good, ?_⟩
  intro pre post L V inp eq before i a u o hi read hor T hT dec inert budget j u' hj
  cases o with
  | adversary => exact Or.inl rfl
  | verifier => exact Or.inr (Or.inl rfl)
  | simulator => exact Or.inr (Or.inr (binding pre post L V inp eq i a u hi read hor T hT dec inert budget j u' hj))
  | sampler =>
    exfalso
    apply sampler_prefix_impossible tape C D H i a u _ hor (before ++ V) T hT dec inert
    have full : (run H (genNK tape C D)).1 = before ++ (V ++ post.flatMap KBlk.log) := by
      rw [lg, eq]
      simp [before, List.flatMap_append, KBlk.log, List.append_assoc]
    rw [full, List.getElem?_append_left hi]
    exact read


theorem prefix_first_read_classified_good {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      GoodK tape D H bs 0 ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
      bs = pre ++ KBlk.sub L inp true V :: post →
      let before := pre.flatMap KBlk.log ++ L
      ∀ (a : Bytes), a ∈ before.map Prod.fst →
      ∀ (T : Table Bytes State), (∀ b z, T b = some z → (b,z) ∈ before ++ V) →
      AspisRows40.FinalStarts.decFinal a T ≠ none → NodeInert (before ++ V) →
      FS.firstReads (fun _ => none) (before ++ V) ≤ Q →
      ∀ (j : Nat) (u' : State),
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,u') →
      ∃ (i : Nat) (u : State) (o : VisitTrace.Origin),
        before[i]? = some (a,u) ∧
        (run H (genNK tape C D)).2.2.1[i]? = some o ∧
        (∀ j, j < i → ∀ v, before[j]? ≠ some (a,v)) ∧
        (o = VisitTrace.Origin.adversary ∨ o = VisitTrace.Origin.verifier ∨
          ∃ root : State, LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root ∧
            ((∃ w : Invocation SRun, w ∈ pre.flatMap KBlk.vis ∧
              root ∈ (Round47.drawn w.publicInput w.history w.call).roots) ∨
              BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) ∨
              AspisRR.Round220.DomainPrefixAnswer (before ++ V))) := by
  obtain ⟨bs, lg, og, good, classified⟩ := prefix_read_classified_good tape C D H iv Q
  refine ⟨bs, lg, og, good, ?_⟩
  intro pre post L V inp eq before a mem T hT dec inert budget j u' hj
  let origins := pre.flatMap KBlk.orig ++ List.replicate L.length VisitTrace.Origin.adversary
  have len : before.length = origins.length := by
    simp only [before, origins, List.length_append, List.length_replicate]
    rw [flat_orig_lengthK]
  obtain ⟨i, u, o, read, origin, least⟩ := AspisRR.Round239.first_read_with_origin before origins len a mem
  have hi : i < before.length := (List.getElem?_eq_some_iff.mp read).1
  have hor : (run H (genNK tape C D)).2.2.1[i]? = some o := by
    have hpref : (run H (genNK tape C D)).2.2.1 = origins ++
        (List.replicate V.length VisitTrace.Origin.verifier ++ post.flatMap KBlk.orig) := by
      rw [og, eq]
      simp [origins, List.flatMap_append, KBlk.orig, List.append_assoc]
    rw [hpref, List.getElem?_append_left (by rw [← len]; exact hi)]
    exact origin
  exact ⟨i, u, o, read, hor, least, classified pre post L V inp eq i a u o hi read hor T hT dec inert budget j u' hj⟩


#print axioms prefix_read_classified_good
#print axioms prefix_first_read_classified_good
end AspisRR.Round244
end
