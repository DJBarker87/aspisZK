import AspisRR229Prefix
import AspisRR230Entry
import AspisRR231Visits
import AspisRR224Reused

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round232
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216 AspisRR.Round222 AspisRR.Round223
open AspisRR.Round224 AspisRR.Round226 AspisRR.Round228 AspisRR.Round229 AspisRR.Round230 AspisRR.Round231
attribute [local instance] Classical.propDecidable

/-- Binding for an honest read and a row of an accepted selected submission. -/
theorem honest_read_forged_binding_vis {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) {O : Type}
    (iv : State) (Q : Nat) (v : View Bytes State O)
    (hv : v.1 = (run H (genNK tape C D)).1)
    (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
    (inert : NodeInert v.1)
    (i0 : Nat) (a : Bytes) (u0 : State) (hi0 : v.1[i0]? = some (a, u0))
    (hhon : (run H (genNK tape C D)).2.2.1[i0]? = some VisitTrace.Origin.sampler ∨
      (run H (genNK tape C D)).2.2.1[i0]? = some VisitTrace.Origin.simulator)
    (T : Table Bytes State) (hT : ∀ b w, T b = some w → (b, w) ∈ v.1)
    (hdec : AspisRows40.FinalStarts.decFinal a T ≠ none) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      ∀ (pre post : List KBlk) (L : List (Bytes × State)) (inp : Input)
        (V : List (Bytes × State)),
        bs = pre ++ KBlk.sub L inp true V :: post →
        ∀ (j : Nat) (u1 : State), (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
          ⟨inp.statement, []⟩)).1[j]? = some (a,u1) →
        ∃ root : State, LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root ∧
          ((∃ w : Invocation SRun, w ∈ (run H (genNK tape C D)).2.2.2 ∧
            root ∈ (Round47.drawn w.publicInput w.history w.call).roots) ∨
            BinCombinedMerkleCollision.Coll iv Q v ∨ AspisRR.Round220.DomainPrefixAnswer v.1) := by
  obtain ⟨bs, lg, rows⟩ := genNK_forged_rows_chained_PL tape C D H
  refine ⟨bs, lg, ?_⟩
  intro pre post L inp V eq j u1 hj
  obtain ⟨root, tail, hV, h0, _, hrr⟩ := rows pre post L inp V eq
  refine ⟨root, h0, ?_⟩
  have cls := decodable_class v.1 inert a T hT hdec
  obtain ⟨hlive, hleaf, hchal, hnode⟩ := cls
  have hjlt := (List.getElem?_eq_some_iff.mp hj).1
  have hrow : (pre.flatMap KBlk.log ++ L ++ V)[(pre.flatMap KBlk.log ++ L).length + j]? = some (a,u1) := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hV,
      List.getElem?_append_left hjlt]
    exact hj
  have hforged := hrr j a u1 hjlt hrow
  have full : (run H (genNK tape C D)).1 =
      (pre.flatMap KBlk.log ++ L ++ V) ++ post.flatMap KBlk.log := by
    rw [lg, eq]
    simp [List.flatMap_append, KBlk.log, List.append_assoc]
  obtain ⟨k1, hk1, ch1⟩ : ∃ k1, k1 ≤ 88 ∧ Round77.ChainAt inp.statement
      (run H (genNK tape C D)).1 root (PL D inp.stored H inp.statement inp.proof) k1
      ((pre.flatMap KBlk.log ++ L).length + j) u1 := by
    rcases hforged with ⟨k1, hk1, ch⟩ | ⟨s, k', j', hs, _, _, _⟩
    · refine ⟨k1, hk1, ?_⟩
      rw [full]
      exact Round77.chain_append _ _ _ _ _ _ _ _ ch
    · exact absurd ⟨s, hs⟩ hchal
  have hi1 : v.1[(pre.flatMap KBlk.log ++ L).length + j]? = some (a,u1) := by
    rw [hv, full, List.getElem?_append_left]
    · exact hrow
    · exact (List.getElem?_eq_some_iff.mp hrow).1
  have hl0 : (run H (genNK tape C D)).1[i0]? = some (a,u0) := by rw [← hv]; exact hi0
  obtain ⟨_, _, _, _, cases⟩ := genNK_entry_class_vis tape C D H i0 a u0 hl0
  rcases cases with hadv | ⟨hver, _⟩ | ⟨hsamp, hlive'⟩ | ⟨hsim, w, m, hw, hpub, hm, hcall, hlt, shape⟩
  · rcases hhon with e | e <;> rw [hadv] at e <;> cases e
  · rcases hhon with e | e <;> rw [hver] at e <;> cases e
  · exact absurd hlive' (not_not.mpr hlive)
  · rcases shape with hl | hn | hc | ⟨k', hk, ch0⟩
    · exact absurd hl hleaf
    · exact absurd (by rw [hv]; exact hn) hnode
    · exact absurd hc hchal
    · have cons : ∀ q ∈ v.1, q.2 = H q.1 := by rw [hv]; exact run_log_consistent H _
      have ch0' := ch0
      rw [← hv] at ch0' ch1
      rcases chain_last_binding88 iv Q H v cons budget Round155.fixedPublic _ _ _ _ _ k' k1 i0 _ u0 u1
        ch0' ch1 a hi0 hi1 with ⟨_, _, hc, _⟩ | hcoll | hdp
      · refine Or.inl ⟨w, hw, ?_⟩
        subst hm
        have dr := genNK_visit_root_drawn tape C D H w hw hpub hcall
        rw [← hc]
        exact dr
      · exact Or.inr (Or.inl hcoll)
      · exact Or.inr (Or.inr hdp)

#print axioms honest_read_forged_binding_vis
end AspisRR.Round232
end
