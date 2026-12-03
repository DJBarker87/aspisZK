import AspisRR228Class

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round230
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216 AspisRR.Round223
open AspisRR.Round226 AspisRR.Round228
attribute [local instance] Classical.propDecidable

theorem genNK_entry_class_vis {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Nat) (a : Bytes) (u : State)
    (hl : (run H (genNK tape C D)).1[i]? = some (a, u)) :
    ∃ (bs : List KBlk),
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      (run H (genNK tape C D)).2.2.2 = bs.flatMap KBlk.vis ∧
      ((run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.adversary ∨
       ((run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.verifier ∧
        ∃ (pre : List KBlk) (L : List (Bytes × State)) (inp : Input) (ok : Bool)
          (V : List (Bytes × State)) (post : List KBlk),
          bs = pre ++ KBlk.sub L inp ok V :: post ∧ plenK pre + L.length ≤ i ∧
          i < plenK pre + L.length + V.length ∧
          (V, ok) = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)) ∨
       ((run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.sampler ∧ ¬ liveB a) ∨
       ((run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.simulator ∧
        ∃ (w : Invocation SRun) (m : Nat), w ∈ (run H (genNK tape C D)).2.2.2 ∧
          w.publicInput = Round155.fixedPublic ∧ w.history.replies.length = m ∧
          w.call = callRecN tape H w.history m ∧ m < n ∧
          (LeafShape a ∨ NodeAddr (run H (genNK tape C D)).1 a ∨ ChalShape a ∨
           ∃ k', k' ≤ 71 ∧ Round77.ChainAt Round155.fixedPublic (run H (genNK tape C D)).1
             (Round163Core.indexedValue (saltsN tape w.history) (baseN m) H 18 0) Round87.payload k' i u))) := by
  obtain ⟨bs, lg, og, vs, _, cn, _, g⟩ := genNK_blocks tape C D H
  refine ⟨bs, lg, og, vs, ?_⟩
  have lt : i < (bs.flatMap KBlk.log).length := by
    have := (List.getElem?_eq_some_iff.mp hl).1
    rwa [lg] at this
  have orig_at : (run H (genNK tape C D)).2.2.1[i]? = (bs.flatMap KBlk.orig)[i]? := by rw [og]
  rcases entry_owner_blocksK bs i lt with ⟨pre, L, post, eq, ho⟩ |
      ⟨pre, L, inp, ok, V, post, eq, h1, h2, ho⟩ | ⟨pre, L, inp, ok, V, post, eq, h1, ho⟩ |
      ⟨pre, S, CL, v, post, eq, h1, h2, hs, hm⟩
  · left; rw [orig_at]; exact ho
  · right; left
    refine ⟨by rw [orig_at]; exact ho, pre, L, inp, ok, V, post, eq, h1, h2, ?_⟩
    rw [eq] at g
    exact good_sub_splitK tape D H pre post L inp ok V 0 g
  · left; rw [orig_at]; exact ho
  · right; right
    rw [eq] at g cn
    obtain ⟨a1, b1, c1, d1, e1, f1⟩ := good_splitK tape D H pre post S CL v 0 g
    simp only [Nat.zero_add] at a1 c1 d1 e1
    have ltn : (pre.filter KBlk.isCall).length < n := by
      rw [← cn]; simp [List.filter_append]
    have hw : (run H (genNK tape C D)).1 = ((pre.flatMap KBlk.log ++ S) ++ CL) ++
        post.flatMap KBlk.log := by
      rw [lg, eq]; simp [List.flatMap_append, List.flatMap_cons, KBlk.log, List.append_assoc]
    have hp : plenK pre = (pre.flatMap KBlk.log).length := rfl
    have hA : (pre.flatMap KBlk.log ++ S).length = plenK pre + S.length := by
      simp only [List.length_append]; rfl
    have h2' : i < (pre.flatMap KBlk.log ++ S).length + CL.length := by
      rw [hA]; omega
    have h2'' : i < (pre.flatMap KBlk.log).length + S.length + CL.length := by omega
    by_cases samp : i - plenK pre < S.length
    · left
      refine ⟨by rw [orig_at]; exact hs samp, ?_⟩
      have hi : i < (pre.flatMap KBlk.log ++ S).length := by rw [hA]; omega
      have hlen : (pre.flatMap KBlk.log).length ≤ i := h1
      rw [hw, List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_left hi, List.getElem?_append_right hlen] at hl
      have mem : (a, u) ∈ S := List.mem_of_getElem? hl
      have live : ((S.filter (fun q => decide (liveB q.1))).length) = 0 := by
        rw [a1]; exact Round215.sampler_live tape H (pre.filter KBlk.isCall).length
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at live
      have := live (a, u) mem
      simpa using this
    · right
      have hvis : v ∈ (run H (genNK tape C D)).2.2.2 := by
        rw [vs, eq]
        simp [List.flatMap_append, KBlk.vis]
      refine ⟨by rw [orig_at]; exact hm (by omega), v, (pre.filter KBlk.isCall).length,
        hvis, b1, c1, d1, ltn, ?_⟩
      have hge : (pre.flatMap KBlk.log ++ S).length ≤ i := by rw [hA]; omega
      have hj : (run H (genNK tape C D)).1[i]? =
          (CL)[i - (pre.flatMap KBlk.log ++ S).length]? := by
        rw [hw, List.getElem?_append_left (by simp only [List.length_append]; omega),
          List.getElem?_append_right hge]
      rw [hj] at hl
      rw [e1] at hl
      rcases joint_class (saltsN tape v.history) (baseN (pre.filter KBlk.isCall).length) H
        Round155.fixedPublic (pre.flatMap KBlk.log ++ S) (post.flatMap KBlk.log)
        (i - (pre.flatMap KBlk.log ++ S).length) a u hl with h | h | h | ⟨k', hk, ch⟩
      · exact Or.inl h
      · refine Or.inr (Or.inl ?_)
        rw [hw]
        exact h.mono (by intro x hx; rw [e1]; exact hx)
      · exact Or.inr (Or.inr (Or.inl h))
      · refine Or.inr (Or.inr (Or.inr ⟨k', hk, ?_⟩))
        have e : (pre.flatMap KBlk.log ++ S).length + (i - (pre.flatMap KBlk.log ++ S).length) = i := by
          omega
        rw [e] at ch
        rw [hw, e1]
        exact ch


#print axioms genNK_entry_class_vis
end AspisRR.Round230
end
