import AspisRR223Paid
import AspisRR224Entry
import AspisRR224Forged

/-! Round 224, item 1: the honest root counts under `Reused`, and the forged root counts under
`Reused`.

`honest_read_forged_binding_vis` is round 223's `honest_read_forged_binding` with the owning visit
`w` of the honest call named (round 224's `genN_entry_class_vis`): the forged first root `root` is
drawn by the observer of a visit of the run (`root` is among the roots of
`Round47.drawn w.publicInput w.history w.call`, by `visit_root_drawn` and the table agreement
`genN_visit_agree`), or `Coll`, or `DomainPrefixAnswer`.

`first_read_paid_or_reused`: the statement of round 223's `first_read_paid_or_bound` with the
second disjunct replaced by `RootSplit.Reused (Round47.own (genN tape C D)) (eval H (erase (genN tape C D)))`:
the first read of the first cell of a forged row is paid, or the stored bytes of the forged proof
have a committed root among the roots produced by the honest visits, or `Coll`, or
`DomainPrefixAnswer`.  The identification of the forged first root with a committed root of the stored
bytes is `forged_root_committed`; the identification of the honest root with a produced root is
`visit_root_drawn` with `Round37.produced`.  No premise of round 223 is changed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round224
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216 AspisRR.Round222 AspisRR.Round223
open AspisRR.Round218 (prodNM isAdv mbind erase_mbind)
open AspisRR.Round219 (firstMark firstMark_mbind)
attribute [local instance] Classical.propDecidable

theorem honest_read_forged_binding_vis {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) {O : Type}
    (iv : State) (Q : Nat) (v : View Bytes State O)
    (hv : v.1 = (run H (genN tape C D)).1)
    (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
    (ha : ((run H (genN tape C D)).2.1).2 = true)
    (inert : NodeInert v.1)
    (i0 : Nat) (a : Bytes) (u0 : State) (hi0 : v.1[i0]? = some (a, u0))
    (hhon : (run H (genN tape C D)).2.2.1[i0]? = some VisitTrace.Origin.sampler ∨
      (run H (genN tape C D)).2.2.1[i0]? = some VisitTrace.Origin.simulator)
    (T : Table Bytes State) (hT : ∀ b w, T b = some w → (b, w) ∈ v.1)
    (hdec : AspisRows40.FinalStarts.decFinal a T ≠ none)
    (j : Nat) (u1 : State)
    (hj : (eval H (AspisR33.rowsR33 (AspisR33.pr D) (run H (gameN tape C)).2.1.forgery.stored
      (run H (gameN tape C)).2.1.forgery.proof 40 0
      ⟨(run H (gameN tape C)).2.1.forgery.statement, []⟩)).1[j]? = some (a, u1)) :
    ∃ root : State,
      LiteralTranscript.erase (MS D (run H (gameN tape C)).2.1.forgery.stored H
        (run H (gameN tape C)).2.1.forgery.statement (run H (gameN tape C)).2.1.forgery.proof 0) =
          .initial root ∧
      ((∃ w : Invocation SRun, w ∈ (run H (genN tape C D)).2.2.2 ∧
          root ∈ (Round47.drawn w.publicInput w.history w.call).roots) ∨
        BinCombinedMerkleCollision.Coll iv Q v ∨ AspisRR.Round220.DomainPrefixAnswer v.1) := by
  obtain ⟨root, T', hlog, h0, hpl, hrr⟩ := genN_forged_rows_chained_PL tape C D H ha
  refine ⟨root, h0, ?_⟩
  have cls := decodable_class v.1 inert a T hT hdec
  obtain ⟨hlive, hleaf, hchal, hnode⟩ := cls
  have hjlt := (List.getElem?_eq_some_iff.mp hj).1
  have hi1 : (run H (genN tape C D)).1[(run H (gameN tape C)).1.length + j]? = some (a, u1) := by
    rw [hlog, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hjlt]
    exact hj
  have hforged := hrr j a u1 hjlt hi1
  obtain ⟨k1, hk1, ch1⟩ : ∃ k1, k1 ≤ 88 ∧ Round77.ChainAt
      (run H (gameN tape C)).2.1.forgery.statement (run H (genN tape C D)).1 root
      (PL D (run H (gameN tape C)).2.1.forgery.stored H (run H (gameN tape C)).2.1.forgery.statement
        (run H (gameN tape C)).2.1.forgery.proof) k1
      ((run H (gameN tape C)).1.length + j) u1 := by
    rcases hforged with ⟨k1, hk1, ch⟩ | ⟨s, k, j', hs, _, _, _⟩
    · exact ⟨k1, hk1, ch⟩
    · exact absurd ⟨s, hs⟩ hchal
  have hl0 : (run H (genN tape C D)).1[i0]? = some (a, u0) := by rw [← hv]; exact hi0
  obtain ⟨bs, V, lg, og, cases⟩ := genN_entry_class_vis tape C D H i0 a u0 hl0
  rcases cases with ⟨_, hver⟩ | hadv | ⟨hsamp, hlive'⟩ | ⟨hsim, w, m, hw, hpub, hm, hcall, hlt, shape⟩
  · rcases hhon with e | e <;> rw [hver] at e <;> cases e
  · rcases hhon with e | e <;> rw [hadv] at e <;> cases e
  · exact absurd hlive' (not_not.mpr hlive)
  · rcases shape with hl | hn | hc | ⟨k, hk, ch0⟩
    · exact absurd hl hleaf
    · exact absurd (by rw [hv]; exact hn) hnode
    · exact absurd hc hchal
    · have cons : ∀ q ∈ v.1, q.2 = H q.1 := by
        rw [hv]; exact run_log_consistent H _
      have ch0' : Round77.ChainAt Round155.fixedPublic v.1
          (Round163Core.indexedValue (saltsN tape w.history) (baseN m) H 18 0) Round87.payload k i0 u0 := by
        rw [hv]; exact ch0
      have ch1' : Round77.ChainAt (run H (gameN tape C)).2.1.forgery.statement v.1 root
          (PL D (run H (gameN tape C)).2.1.forgery.stored H
            (run H (gameN tape C)).2.1.forgery.statement
            (run H (gameN tape C)).2.1.forgery.proof) k1 ((run H (gameN tape C)).1.length + j) u1 := by
        rw [hv]; exact ch1
      have hi1' : v.1[(run H (gameN tape C)).1.length + j]? = some (a, u1) := by
        rw [hv]; exact hi1
      rcases chain_last_binding88 iv Q H v cons budget Round155.fixedPublic _ _ _ _ _ k k1 i0 _ u0 u1
        ch0' ch1' a hi0 hi1' with ⟨_, _, hc, _⟩ | hcoll | hdp
      · refine Or.inl ⟨w, hw, ?_⟩
        have agree := genN_visit_agree tape C D H w hw
        subst hm
        have dr := visit_root_drawn tape H w agree hpub hcall
        rw [← hc]
        exact dr
      · exact Or.inr (Or.inl hcoll)
      · exact Or.inr (Or.inr hdp)

/-- A root drawn by a visit that equals the forged first root makes the forged proof `Reused`. -/
theorem reused_of_drawn {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ha : ((run H (genN tape C D)).2.1).2 = true) (root : State)
    (h0 : LiteralTranscript.erase (MS D (run H (gameN tape C)).2.1.forgery.stored H
        (run H (gameN tape C)).2.1.forgery.statement (run H (gameN tape C)).2.1.forgery.proof 0) =
          .initial root)
    (w : Invocation SRun) (hw : w ∈ (run H (genN tape C D)).2.2.2)
    (hr : root ∈ (Round47.drawn w.publicInput w.history w.call).roots) :
    RootSplit.Reused (Round47.own (genN tape C D)) (eval H (erase (genN tape C D))) := by
  by_contra hnr
  rw [Round47.own, Round37.fresh_roots_iff] at hnr
  have hs : (run H (genN tape C D)).2.1.1 = (run H (gameN tape C)).2.1 := by
    rw [genN_result]
  have hres := genN_result tape C D H
  have hacc : (eval H (AspisR33.Decision.verifier D (run H (gameN tape C)).2.1.forgery.stored
      (AspisR33.dV_aspisR33 (run H (gameN tape C)).2.1.forgery.stored)
      (run H (gameN tape C)).2.1.forgery.statement (run H (gameN tape C)).2.1.forgery.proof)).2 = true := by
    rw [hres] at ha
    exact ha
  obtain ⟨p, hp, hc⟩ := forged_root_committed D _ H _ _ hacc root h0
  have hmem : root ∈ ParsedClassifierAttachment.parsedRoots (run H (gameN tape C)).2.1.forgery.stored :=
    (ParsedClassifierAttachment.mem_parsedRoots _ _).mpr ⟨p, hp, 0, by omega, hc⟩
  exact hnr w hw root (by rw [hs]; exact hmem) hr

theorem first_read_paid_or_reused {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) {O : Type}
    (iv : State) (Q : Nat) (v : View Bytes State O)
    (hv : v.1 = (run H (genN tape C D)).1)
    (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
    (ha : ((run H (genN tape C D)).2.1).2 = true)
    (inert : NodeInert v.1)
    (n0 : Nat) (hn0 : n0 < 40) (a : Bytes)
    (hfirst : firstCell (AspisR33.chainR33 (AspisR33.pr D)
      (run H (gameN tape C)).2.1.forgery.stored H
      (run H (gameN tape C)).2.1.forgery.statement
      (run H (gameN tape C)).2.1.forgery.proof n0) = some a)
    (hin : a ∈ (run H (gameN tape C)).1.map Prod.fst)
    (T : Table Bytes State) (hT : ∀ b w, T b = some w → (b, w) ∈ v.1)
    (hdec : AspisRows40.FinalStarts.decFinal a T ≠ none) :
    firstMark H a (prodNM tape C) = true ∨
      RootSplit.Reused (Round47.own (genN tape C D)) (eval H (erase (genN tape C D))) ∨
      BinCombinedMerkleCollision.Coll iv Q v ∨ AspisRR.Round220.DomainPrefixAnswer v.1 := by
  by_cases hfm : firstMark H a (prodNM tape C) = true
  · exact Or.inl hfm
  right
  have hfm' : firstMark H a (mark isAdv (gameN tape C)) = false := by
    have e := firstMark_mbind H a (fun o : Outcome => (MarkedMass.Marked.done o.forgery :
      MarkedMass.Marked Bytes State Input)) (mark isAdv (gameN tape C))
    have hmem : a ∈ (eval H (MarkedMass.erase (mark isAdv (gameN tape C)))).1.map Prod.fst := by
      rw [erase_mark, ← run_projection]
      exact hin
    rw [if_pos hmem] at e
    have e' : firstMark H a (prodNM tape C) = firstMark H a (mark isAdv (gameN tape C)) := e
    rw [e'] at hfm
    simpa using hfm
  obtain ⟨i0, u0, o, hlog0, hor0, hno⟩ := firstMark_mark_false H isAdv a (gameN tape C) hin hfm'
  have hno' : o ≠ VisitTrace.Origin.adversary := by
    intro e; subst e; simp [isAdv] at hno
  obtain ⟨bs, hbl, hbo, _, _, _⟩ := game_blocks tape H C 0 0 [] [] 0 Round168.Fixed.initial rfl
  have hog : (run H (gameN tape C)).2.2.1 = bs.flatMap Blk.orig := hbo
  have hmo : o ∈ bs.flatMap Blk.orig := by
    rw [← hog]; exact List.mem_of_getElem? hor0
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hmo
  have hhon' : o = VisitTrace.Origin.sampler ∨ o = VisitTrace.Origin.simulator := by
    rcases orig_not_verifier b o hb with e | e | e
    · exact absurd e hno'
    · exact Or.inl e
    · exact Or.inr e
  have hfull := run_experiment_full D H (gameN tape C)
  have hlt : i0 < (run H (gameN tape C)).1.length := (List.getElem?_eq_some_iff.mp hlog0).1
  have hlt' : i0 < (run H (gameN tape C)).2.2.1.length := (List.getElem?_eq_some_iff.mp hor0).1
  have hi0 : v.1[i0]? = some (a, u0) := by
    rw [hv, genN_eq, hfull.1, List.getElem?_append_left hlt]; exact hlog0
  have hhon : (run H (genN tape C D)).2.2.1[i0]? = some VisitTrace.Origin.sampler ∨
      (run H (genN tape C D)).2.2.1[i0]? = some VisitTrace.Origin.simulator := by
    rw [genN_eq, hfull.2.1, List.getElem?_append_left hlt', hor0]
    rcases hhon' with e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr (by rw [e])
  obtain ⟨j, u1, hj⟩ := firstCell_in_rows D (run H (gameN tape C)).2.1.forgery.stored H
    (run H (gameN tape C)).2.1.forgery.statement (run H (gameN tape C)).2.1.forgery.proof
    n0 hn0 a hfirst
  obtain ⟨root, h0, hroot⟩ := honest_read_forged_binding_vis tape C D H iv Q v hv budget ha inert
    i0 a u0 hi0 hhon T hT hdec j u1 hj
  rcases hroot with ⟨w, hw, hr⟩ | hcoll | hdp
  · exact Or.inl (reused_of_drawn tape C D H ha root h0 w hw hr)
  · exact Or.inr (Or.inl hcoll)
  · exact Or.inr (Or.inr hdp)

#print axioms honest_read_forged_binding_vis
#print axioms reused_of_drawn
#print axioms first_read_paid_or_reused
end AspisRR.Round224
end
