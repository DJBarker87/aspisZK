import AspisRR196_193Owner
import AspisRR223Class

/-! Round 223, item 2 (the entries of `genN`): every entry of the log of `genN tape C D` is an
adversary entry, a verifier entry, a sampler entry whose address is not live, or a simulator entry
of one honest call whose address is a leaf address, a tree-node address, a challenge input, or the
step of the honest call's own chain in the whole log.

`genN`, `Blk`, `sampleN` and `entry_ownerN` are those of the round 196 fixture
(`AspisRR196_193Owner.lean`, namespace `AspisRR.Round196`), the fixture of the endpoint
`RR_end_N_comp_F`: the client's per-call derivation carries no call counter.  The round 191
fixture (`AspisRR191Fixture.lean`) is a different definition of `genN`; nothing here refers to it.

This uses `entry_ownerN` for the position of the entry and `joint_class` for the shape of the
address inside the call's simulator segment.  The sampler case uses round 215's `sampler_live`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round223
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216
attribute [local instance] Classical.propDecidable

theorem blocks_log_split (pre post : List Blk) (S CL : List (Bytes × State)) (v : Invocation SRun)
    (V : List (Bytes × State)) :
    (pre ++ Blk.call S CL v :: post).flatMap Blk.log ++ V =
      ((pre.flatMap Blk.log ++ S) ++ CL) ++ (post.flatMap Blk.log ++ V) := by
  simp [List.flatMap_append, List.flatMap_cons, Blk.log, List.append_assoc]

/-- ITEM 2.  The class of an entry of the `genN` log by origin and address shape. -/
theorem genN_entry_class {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Nat) (a : Bytes) (u : State)
    (hl : (run H (genN tape C D)).1[i]? = some (a, u)) :
    ∃ (bs : List Blk) (V : List (Bytes × State)),
      (run H (genN tape C D)).1 = bs.flatMap Blk.log ++ V ∧
      (run H (genN tape C D)).2.2.1 =
        bs.flatMap Blk.orig ++ List.replicate V.length VisitTrace.Origin.verifier ∧
      (((bs.flatMap Blk.log).length ≤ i ∧
        (run H (genN tape C D)).2.2.1[i]? = some VisitTrace.Origin.verifier) ∨
       (run H (genN tape C D)).2.2.1[i]? = some VisitTrace.Origin.adversary ∨
       ((run H (genN tape C D)).2.2.1[i]? = some VisitTrace.Origin.sampler ∧ ¬ liveB a) ∨
       ((run H (genN tape C D)).2.2.1[i]? = some VisitTrace.Origin.simulator ∧
        ∃ (m : Nat) (h : History), m < n ∧ h.replies.length = m ∧
          (LeafShape a ∨ NodeAddr (run H (genN tape C D)).1 a ∨ ChalShape a ∨
           ∃ k, k ≤ 71 ∧ Round77.ChainAt Round155.fixedPublic (run H (genN tape C D)).1
             (Round163Core.indexedValue (saltsN tape h) (baseN m) H 18 0) Round87.payload k i u))) := by
  obtain ⟨bs, V, lg, og, cnt, owner⟩ := entry_ownerN tape C D H i (a, u) hl
  refine ⟨bs, V, lg, og, ?_⟩
  rcases owner with far | ⟨pre, L, post, eq, h1, h2, ho⟩ |
      ⟨pre, S, CL, v, post, eq, h1, h2, ltn, hS, hv, hCL, hafter, hsamp, hsim⟩
  · left
    refine ⟨far, ?_⟩
    have hi : i < (bs.flatMap Blk.log).length + V.length := by
      have := (List.getElem?_eq_some_iff.mp hl).1
      rw [lg] at this
      simpa using this
    rw [og, List.getElem?_append_right (by rw [flat_orig_length]; exact far)]
    rw [List.getElem?_replicate, if_pos (by rw [flat_orig_length]; omega)]
  · exact Or.inr (Or.inl ho)
  · right; right
    have hw : (run H (genN tape C D)).1 = ((pre.flatMap Blk.log ++ S) ++ CL) ++
        (post.flatMap Blk.log ++ V) := by
      rw [lg, eq]; exact blocks_log_split pre post S CL v V
    have hp : plen pre = (pre.flatMap Blk.log).length := rfl
    have hA : (pre.flatMap Blk.log ++ S).length = plen pre + S.length := by
      simp only [List.length_append]; rfl
    have h2' : i < (pre.flatMap Blk.log ++ S).length + CL.length := by
      rw [hA]; omega
    by_cases samp : i - plen pre < S.length
    · left
      refine ⟨hsamp samp, ?_⟩
      have hi : i < (pre.flatMap Blk.log ++ S).length := by rw [hA]; omega
      have hlen : (pre.flatMap Blk.log).length ≤ i := h1
      rw [hw, List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_left hi, List.getElem?_append_right hlen] at hl
      have mem : (a, u) ∈ S := List.mem_of_getElem? hl
      have live : ((S.filter (fun q => decide (liveB q.1))).length) = 0 := by
        rw [hS]; exact Round215.sampler_live tape H (pre.filter Blk.isCall).length
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at live
      have := live (a, u) mem
      simpa using this
    · right
      refine ⟨hsim (by omega), (pre.filter Blk.isCall).length, v.history, ltn, hv, ?_⟩
      have hge : (pre.flatMap Blk.log ++ S).length ≤ i := by rw [hA]; omega
      have hj : (run H (genN tape C D)).1[i]? =
          (CL)[i - (pre.flatMap Blk.log ++ S).length]? := by
        rw [hw, List.getElem?_append_left (by simp only [List.length_append]; omega),
          List.getElem?_append_right hge]
      rw [hj] at hl
      rw [hCL] at hl
      rcases joint_class (saltsN tape v.history) (baseN (pre.filter Blk.isCall).length) H
        Round155.fixedPublic (pre.flatMap Blk.log ++ S) (post.flatMap Blk.log ++ V)
        (i - (pre.flatMap Blk.log ++ S).length) a u hl with h | h | h | ⟨k, hk, ch⟩
      · exact Or.inl h
      · refine Or.inr (Or.inl ?_)
        rw [hw]
        exact h.mono (by intro x hx; rw [hCL]; exact hx)
      · exact Or.inr (Or.inr (Or.inl h))
      · refine Or.inr (Or.inr (Or.inr ⟨k, hk, ?_⟩))
        have e : (pre.flatMap Blk.log ++ S).length + (i - (pre.flatMap Blk.log ++ S).length) = i := by
          omega
        rw [e] at ch
        rw [hw, hCL]
        exact ch

#print axioms blocks_log_split
#print axioms genN_entry_class
end AspisRR.Round223
end
