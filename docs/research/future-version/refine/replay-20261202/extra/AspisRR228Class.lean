import AspisRR228View

/-! Round 228, item 1 (second part): the entries of the `genNK` log. Every entry of the log of
`genNK tape C D` is an adversary read, a verifier read inside the pass of one submission
(whose pass is `eval H (verifier D dV inp)` for that submission's input), a sampler entry whose
address is not live, or a simulator entry of one honest call `m < n` whose address is a leaf
address, a tree-node address, a challenge input, or the step of the honest call's own chain in the
whole log. This is `genN_entry_class` (round 223) for `genNK`: the terminal verifier tail of
`genN` is replaced by the verifier passes of the submissions, wherever they sit in the log.

Nothing here constrains what is submitted or queried. No probability is bounded. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round228
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round226 AspisRR.Round215 AspisRR.Round216 AspisRR.Round223
attribute [local instance] Classical.propDecidable

/-- The number of log entries before the blocks `pre`. -/
def plenK (pre : List KBlk) : Nat := (pre.flatMap KBlk.log).length

theorem orig_length_blkK (b : KBlk) : b.orig.length = b.log.length := by
  cases b <;> simp [KBlk.orig, KBlk.log]

theorem flat_orig_lengthK (bs : List KBlk) :
    (bs.flatMap KBlk.orig).length = (bs.flatMap KBlk.log).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, orig_length_blkK, ih]

theorem index_blockK : ∀ (bs : List KBlk) (i : Nat), i < (bs.flatMap KBlk.log).length →
    ∃ (pre : List KBlk) (b : KBlk) (post : List KBlk), bs = pre ++ b :: post ∧
      plenK pre ≤ i ∧ i < plenK pre + b.log.length ∧
      (bs.flatMap KBlk.orig)[i]? = b.orig[i - plenK pre]? := by
  intro bs
  induction bs with
  | nil => intro i h; simp at h
  | cons b bs ih =>
    intro i h
    by_cases c : i < b.log.length
    · refine ⟨[], b, bs, rfl, by simp [plenK], by simpa [plenK] using c, ?_⟩
      have c' : i < b.orig.length := by rw [orig_length_blkK]; exact c
      simp only [List.flatMap_cons, plenK, List.flatMap_nil, List.length_nil, Nat.sub_zero]
      rw [List.getElem?_append_left c']
    · have h' : i - b.log.length < (bs.flatMap KBlk.log).length := by
        simp only [List.flatMap_cons, List.length_append] at h; omega
      obtain ⟨pre, b', post, eq, h1, h2, h3⟩ := ih (i - b.log.length) h'
      refine ⟨b :: pre, b', post, by rw [eq]; rfl, ?_, ?_, ?_⟩
      · simp only [plenK, List.flatMap_cons, List.length_append] at h1 ⊢; omega
      · simp only [plenK, List.flatMap_cons, List.length_append] at h2 ⊢; omega
      · have c' : ¬ i < b.orig.length := by rw [orig_length_blkK]; exact c
        simp only [List.flatMap_cons]
        rw [List.getElem?_append_right (by omega)]
        rw [orig_length_blkK, h3]
        simp only [plenK, List.flatMap_cons, List.length_append]
        congr 1; omega

/-- Where an entry of the block list lies. -/
theorem entry_owner_blocksK (bs : List KBlk) (i : Nat) (h : i < (bs.flatMap KBlk.log).length) :
    (∃ pre L post, bs = pre ++ KBlk.adv L :: post ∧
        (bs.flatMap KBlk.orig)[i]? = some VisitTrace.Origin.adversary) ∨
    (∃ pre L inp ok V post, bs = pre ++ KBlk.sub L inp ok V :: post ∧
        plenK pre + L.length ≤ i ∧ i < plenK pre + L.length + V.length ∧
        (bs.flatMap KBlk.orig)[i]? = some VisitTrace.Origin.verifier) ∨
    (∃ pre L inp ok V post, bs = pre ++ KBlk.sub L inp ok V :: post ∧ i < plenK pre + L.length ∧
        (bs.flatMap KBlk.orig)[i]? = some VisitTrace.Origin.adversary) ∨
    (∃ pre S CL v post, bs = pre ++ KBlk.call S CL v :: post ∧ plenK pre ≤ i ∧
        i < plenK pre + (S.length + CL.length) ∧
        (i - plenK pre < S.length → (bs.flatMap KBlk.orig)[i]? = some VisitTrace.Origin.sampler) ∧
        (S.length ≤ i - plenK pre → (bs.flatMap KBlk.orig)[i]? = some VisitTrace.Origin.simulator)) := by
  obtain ⟨pre, b, post, eq, h1, h2, h3⟩ := index_blockK bs i h
  cases b with
  | adv L =>
    left
    refine ⟨pre, L, post, eq, ?_⟩
    rw [h3]
    simp only [KBlk.log] at h2
    simp only [KBlk.orig, List.getElem?_replicate]
    rw [if_pos (by omega)]
  | sub L inp ok V =>
    simp only [KBlk.log, List.length_append] at h2
    by_cases lt : i - plenK pre < L.length
    · right; right; left
      refine ⟨pre, L, inp, ok, V, post, eq, by omega, ?_⟩
      rw [h3]
      simp only [KBlk.orig]
      rw [List.getElem?_append_left (by simpa using lt), List.getElem?_replicate, if_pos lt]
    · right; left
      refine ⟨pre, L, inp, ok, V, post, eq, by omega, by omega, ?_⟩
      rw [h3]
      simp only [KBlk.orig]
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getElem?_replicate]
      rw [if_pos (by omega)]
  | call S CL v =>
    right; right; right
    simp only [KBlk.log, List.length_append] at h2
    refine ⟨pre, S, CL, v, post, eq, h1, h2, ?_, ?_⟩
    · intro lt
      rw [h3]
      simp only [KBlk.orig]
      rw [List.getElem?_append_left (by simpa using lt), List.getElem?_replicate, if_pos lt]
    · intro ge
      rw [h3]
      simp only [KBlk.orig]
      rw [List.getElem?_append_right (by simpa using ge)]
      simp only [List.length_replicate, List.getElem?_replicate]
      rw [if_pos (by omega)]

theorem good_splitK (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∀ (pre post : List KBlk) (S CL : List (Bytes × State)) (v : Invocation SRun) (k : Nat),
      GoodK tape D H (pre ++ KBlk.call S CL v :: post) k →
      S = (eval H (sampleN tape (k + (pre.filter KBlk.isCall).length) 0)).1 ∧
      v.publicInput = Round155.fixedPublic ∧
      v.history.replies.length = k + (pre.filter KBlk.isCall).length ∧
      v.call = callRecN tape H v.history (k + (pre.filter KBlk.isCall).length) ∧
      CL = Round163Core.jointLog (saltsN tape v.history)
        (baseN (k + (pre.filter KBlk.isCall).length)) 18 H Round155.fixedPublic ∧
      v.after = post.flatMap KBlk.log := by
  intro pre
  induction pre with
  | nil =>
    intro post S CL v k g
    obtain ⟨a, b, c, d, e, f, _⟩ := g
    simpa using ⟨a, b, c, d, e, f⟩
  | cons b pre ih =>
    intro post S CL v k g
    cases b with
    | adv L =>
      have := ih post S CL v k (by simpa [GoodK] using g)
      simpa using this
    | sub L inp ok V =>
      have := ih post S CL v k (by simpa [GoodK] using g.2)
      simpa using this
    | call S' CL' v' =>
      obtain ⟨_, _, _, _, _, _, g'⟩ := g
      obtain ⟨a, b, c, d, e, f⟩ := ih post S CL v (k+1) g'
      have idx : k + 1 + (pre.filter KBlk.isCall).length =
          k + ((KBlk.call S' CL' v' :: pre).filter KBlk.isCall).length := by
        simp only [fc_call, List.length_cons]; omega
      rw [idx] at a c d e
      exact ⟨a, b, c, d, e, f⟩

theorem good_sub_splitK (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∀ (pre post : List KBlk) (L : List (Bytes × State)) (inp : Input) (ok : Bool)
      (V : List (Bytes × State)) (k : Nat),
      GoodK tape D H (pre ++ KBlk.sub L inp ok V :: post) k →
      (V, ok) = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp) := by
  intro pre
  induction pre with
  | nil => intro post L inp ok V k g; exact g.1
  | cons b pre ih =>
    intro post L inp ok V k g
    cases b with
    | adv L' => exact ih post L inp ok V k (by simpa [GoodK] using g)
    | sub L' inp' ok' V' => exact ih post L inp ok V k (by simpa [GoodK] using g.2)
    | call S' CL' v' => exact ih post L inp ok V (k+1) g.2.2.2.2.2.2

/-- ITEM 1 (second part).  The class of an entry of the `genNK` log by origin and address shape. -/
theorem genNK_entry_class {n k : Nat} (tape : Nat → State) (C : CampNK n k)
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
        ∃ (m : Nat) (h : History), m < n ∧ h.replies.length = m ∧
          (LeafShape a ∨ NodeAddr (run H (genNK tape C D)).1 a ∨ ChalShape a ∨
           ∃ k', k' ≤ 71 ∧ Round77.ChainAt Round155.fixedPublic (run H (genNK tape C D)).1
             (Round163Core.indexedValue (saltsN tape h) (baseN m) H 18 0) Round87.payload k' i u))) := by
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
      refine ⟨by rw [orig_at]; exact hm (by omega), (pre.filter KBlk.isCall).length, v.history, ltn,
        c1, ?_⟩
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

#print axioms entry_owner_blocksK
#print axioms good_splitK
#print axioms good_sub_splitK
#print axioms genNK_entry_class
end AspisRR.Round228
end
