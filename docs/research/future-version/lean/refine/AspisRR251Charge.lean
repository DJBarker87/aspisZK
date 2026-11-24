import AspisRR250Fresh
import AspisRR229Prefix

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round251
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational AspisRR.VisitTrace OraclePortStoredExperimentC4
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216 AspisRR.Round222 AspisRR.Round223
open AspisRR.Round224 AspisRR.Round226 AspisRR.Round227 AspisRR.Round228 AspisRR.Round249
attribute [local instance] Classical.propDecidable

/-- The row's first reader is paid in the prefix or in the selected verifier pass. -/
theorem forged_start_charged_once {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (wA wV : ℚ) (hA : 0 ≤ wA) (hV : 0 ≤ wV) :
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
      ∀ (j : Nat) (u' : State),
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,u') →
      ¬ Round243.ReusedK bs (pre.filter KBlk.isSub).length →
      ¬ BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) →
      ¬ AspisRR.Round220.DomainPrefixAnswer (before ++ V) →
      ∃ root : State,
      LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root ∧
      RowRead inp.statement (before ++ V) root (PL D inp.stored H inp.statement inp.proof)
        (before.length + j) a u' ∧
      (∃ first e later, (run H (genNK tape C D)).1.zip
          (run H (genNK tape C D)).2.2.1 = first ++ e :: later ∧
        entAddr e = a ∧ a ∉ first.map entAddr ∧
        wK wA wV e ≤ kScore wA wV
          ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1) ∧
        fcount entAddr a (first.reverse.map entAddr) [e] = 1 ∧
        fcount entAddr a ((first ++ [e]).reverse.map entAddr) later = 0) ∧
      ((∃ (i : Nat) (u : State) (o : VisitTrace.Origin),
        before[i]? = some (a,u) ∧
        (run H (genNK tape C D)).2.2.1[i]? = some o ∧
        (∀ j, j < i → ∀ v, before[j]? ≠ some (a,v)) ∧
        (o = VisitTrace.Origin.adversary ∨
         (o = VisitTrace.Origin.verifier ∧
           ∃ (prior between : List KBlk) (L' V' : List (Bytes × State)) (inp' : Input) (ok' : Bool),
             pre = prior ++ KBlk.sub L' inp' ok' V' :: between ∧
             plenK prior + L'.length ≤ i ∧ i < plenK prior + L'.length + V'.length ∧
             (V', ok') = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp') ∧
             a ∈ (pre.flatMap KBlk.log).map Prod.fst ∧
             fcount entAddr a (((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).reverse.map entAddr)
               (blockSeg (KBlk.sub L inp true V)) = 0)) ∧
        wK wA wV ((a,u),o) ≤ kScore wA wV
          ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1)) ∨
      (a ∉ before.map Prod.fst ∧ ∃ (i : Nat) (u : State),
        (before ++ V)[i]? = some (a,u) ∧
        (run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.verifier ∧
        (∀ j, j < i → ∀ v, (before ++ V)[j]? ≠ some (a,v)) ∧
        wV ≤ kScore wA wV ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1))) := by
  obtain ⟨bs, lg, og, good, paid⟩ := forged_start_prefix_charged tape C D H iv Q wA wV hA hV
  refine ⟨bs, lg, og, good, ?_⟩
  intro pre post L V inp eq before a T hT dec inert budget j u' hj noreuse nocoll nodomain
  have hv := good_sub_splitK tape D H pre post L inp true V 0 (by rw [← eq]; exact good)
  have hv1 : V = (eval H (AspisR33.Decision.verifier D inp.stored
      (AspisR33.dV_aspisR33 inp.stored) inp.statement inp.proof)).1 := congrArg Prod.fst hv
  have ha : (eval H (AspisR33.Decision.verifier D inp.stored
      (AspisR33.dV_aspisR33 inp.stored) inp.statement inp.proof)).2 = true := (congrArg Prod.snd hv).symm
  obtain ⟨root, tail, h0, hV', _, _, _, hP⟩ :=
    accepted_verifier_chained D inp.stored H inp.statement inp.proof ha before
  have hjlt := (List.getElem?_eq_some_iff.mp hj).1
  have hrow : (before ++ V)[before.length + j]? = some (a,u') := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hv1, hV',
      List.getElem?_append_left hjlt]
    exact hj
  have full : (run H (genNK tape C D)).1 = (before ++ V) ++ post.flatMap KBlk.log := by
    rw [lg, eq]
    simp [before, KBlk.log, List.flatMap_append, List.append_assoc]
  have hr : (run H (genNK tape C D)).1[before.length + j]? = some (a,u') := by
    rw [full, List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hrow).1)]
    exact hrow
  have lens : (run H (genNK tape C D)).1.length = (run H (genNK tape C D)).2.2.1.length := by
    rw [lg, og, flat_orig_lengthK]
  have ix : before.length + j < (run H (genNK tape C D)).2.2.1.length := by
    rw [← lens]; exact (List.getElem?_eq_some_iff.mp hr).1
  let o := (run H (genNK tape C D)).2.2.1[before.length + j]
  have ho : (run H (genNK tape C D)).2.2.1[before.length + j]? = some o := by simp [o]
  have hz : ((run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1)[before.length + j]? = some ((a,u'),o) := List.getElem?_zip_eq_some.mpr ⟨hr, ho⟩
  have support : a ∈ ((run H (genNK tape C D)).1.zip
      (run H (genNK tape C D)).2.2.1).map entAddr :=
    List.mem_map.mpr ⟨((a,u'),o), List.mem_of_getElem? hz, rfl⟩
  refine ⟨root, h0, ?_, Round248.genNK_address_first_charge tape C D H wA wV hA hV a support, ?_⟩
  · rw [hv1]
    exact hP j a u' hjlt (by simpa [hv1] using hrow)
  · by_cases mem : a ∈ before.map Prod.fst
    · left
      exact paid pre post L V inp eq a mem T hT dec inert budget j u' hj noreuse nocoll nodomain
    · right
      refine ⟨mem, ?_⟩
      have rowmem : a ∈ V.map Prod.fst := by
        rw [hv1, hV']
        exact List.mem_map.mpr ⟨(a,u'), List.mem_append_left _ (List.mem_of_getElem? hj), rfl⟩
      exact Round250.selected_pass_fresh_charged tape C D H wA wV hA hV pre post L V inp true
        (by rw [lg, eq]) (by rw [og, eq]) a mem rowmem

#print axioms forged_start_charged_once
end AspisRR.Round251
end
