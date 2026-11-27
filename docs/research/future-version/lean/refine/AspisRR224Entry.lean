import AspisRR223Entry
import AspisRR224Visits

/-! Round 224, item 1 (honest side, continued): the classification of the entries of the `genN` log
with the visit of the owning honest call.

Round 223's `genN_entry_class` ends in `exists m h, m < n /\ h.replies.length = m /\ ...`, where `h` is
an arbitrary history; the visit that owns the entry is not named, so the table agreement of the
visit's history, which `visit_root_drawn` needs, cannot be recovered from it.  This module
re-proves the classification from `genN_blocks` and `good_split` (round 193, round 196 fixture) with the visit
`w` in the conclusion: `w` is a member of the visit list of the run, its public input is the fixed public
input, its call record is `callRecN` from its history, and the shape clause is the clause of
round 223 for `m = w.history.replies.length` and the history `w.history`.  The statements of
rounds 193 and 223 are not changed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round224
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216 AspisRR.Round223
attribute [local instance] Classical.propDecidable

theorem entry_owner_vis {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Nat) (e : Bytes × State)
    (_hl : (run H (genN tape C D)).1[i]? = some e) :
    ∃ (bs : List Blk) (V : List (Bytes × State)),
      (run H (genN tape C D)).1 = bs.flatMap Blk.log ++ V ∧
      (run H (genN tape C D)).2.2.1 =
        bs.flatMap Blk.orig ++ List.replicate V.length VisitTrace.Origin.verifier ∧
      ((bs.flatMap Blk.log).length ≤ i ∨
       (∃ pre L post, bs = pre ++ Blk.adv L :: post ∧ plen pre ≤ i ∧ i < plen pre + L.length ∧
          (run H (genN tape C D)).2.2.1[i]? = some VisitTrace.Origin.adversary) ∨
       (∃ pre S CL v post, bs = pre ++ Blk.call S CL v :: post ∧ plen pre ≤ i ∧
          i < plen pre + (S.length + CL.length) ∧
          (pre.filter Blk.isCall).length < n ∧
          S = (eval H (sampleN tape (pre.filter Blk.isCall).length 0)).1 ∧
          v.history.replies.length = (pre.filter Blk.isCall).length ∧
          v.publicInput = Round155.fixedPublic ∧
          v.call = callRecN tape H v.history (pre.filter Blk.isCall).length ∧
          Round97.extendCall V v ∈ (run H (genN tape C D)).2.2.2 ∧
          CL = Round163Core.jointLog (saltsN tape v.history)
            (baseN (pre.filter Blk.isCall).length) 18 H Round155.fixedPublic ∧
          v.after = post.flatMap Blk.log ∧
          (i - plen pre < S.length →
            (run H (genN tape C D)).2.2.1[i]? = some VisitTrace.Origin.sampler) ∧
          (S.length ≤ i - plen pre →
            (run H (genN tape C D)).2.2.1[i]? = some VisitTrace.Origin.simulator))) := by
  obtain ⟨bs, V, lg, og, vs, cnt, g⟩ := genN_blocks tape C D H
  refine ⟨bs, V, lg, og, ?_⟩
  by_cases far : (bs.flatMap Blk.log).length ≤ i
  · exact Or.inl far
  right
  have lt : i < (bs.flatMap Blk.log).length := by omega
  have orig_at : (run H (genN tape C D)).2.2.1[i]? = (bs.flatMap Blk.orig)[i]? := by
    rw [og, List.getElem?_append_left (by rw [flat_orig_length]; exact lt)]
  rcases entry_owner_blocks bs i lt with ⟨pre, L, post, eq, h1, h2, ho⟩ |
      ⟨pre, S, CL, v, post, eq, h1, h2, hs, hm⟩
  · exact Or.inl ⟨pre, L, post, eq, h1, h2, by rw [orig_at]; exact ho⟩
  · right
    have hvis : Round97.extendCall V v ∈ (run H (genN tape C D)).2.2.2 := by
      rw [vs, eq]
      exact List.mem_map.mpr ⟨v, by simp [List.flatMap_append, Blk.vis], rfl⟩
    rw [eq] at g cnt
    obtain ⟨a, pi, c, cl, d, f⟩ := good_split tape H pre post S CL v 0 g
    simp only [Nat.zero_add] at a c cl d
    have ltn : (pre.filter Blk.isCall).length < n := by
      rw [← cnt]; simp [List.filter_append, List.filter_cons, Blk.isCall]
    exact ⟨pre, S, CL, v, post, eq, h1, h2, ltn, a, c, pi, cl, hvis, d, f,
      fun x => by rw [orig_at]; exact hs x, fun x => by rw [orig_at]; exact hm x⟩

/-- The classification of round 223 with the visit of the owning honest call named. -/
theorem genN_entry_class_vis {n : Nat} (tape : Nat → State) (C : CampN n)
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
        ∃ (w : Invocation SRun) (m : Nat), w ∈ (run H (genN tape C D)).2.2.2 ∧
          w.publicInput = Round155.fixedPublic ∧ w.history.replies.length = m ∧
          w.call = callRecN tape H w.history m ∧ m < n ∧
          (LeafShape a ∨ NodeAddr (run H (genN tape C D)).1 a ∨ ChalShape a ∨
           ∃ k, k ≤ 71 ∧ Round77.ChainAt Round155.fixedPublic (run H (genN tape C D)).1
             (Round163Core.indexedValue (saltsN tape w.history) (baseN m) H 18 0)
             Round87.payload k i u))) := by
  obtain ⟨bs, V, lg, og, owner⟩ := entry_owner_vis tape C D H i (a, u) hl
  refine ⟨bs, V, lg, og, ?_⟩
  rcases owner with far | ⟨pre, L, post, eq, h1, h2, ho⟩ |
      ⟨pre, S, CL, v, post, eq, h1, h2, ltn, hS, hv, hpub, hcall, hvis, hCL, hafter, hsamp, hsim⟩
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
      refine ⟨hsim (by omega), Round97.extendCall V v, (pre.filter Blk.isCall).length, hvis,
        hpub, hv, hcall, ltn, ?_⟩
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

#print axioms entry_owner_vis
#print axioms genN_entry_class_vis
end AspisRR.Round224
end
