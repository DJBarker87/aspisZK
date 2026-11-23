import AspisRR196_193Classify

/-! Round 193, item 1 (end): the visited-call classification. For every campaign
`C : CampN n`, tape, oracle and decoder:
* `saved_exactN`: every saved leaf of every visit of `genN tape C D` is the leaf
  `callLeaf (saltsN tape h) (baseN m) H 18 p` of some call `m < n`, with `h` the
  history at that call (`h.replies.length = m`) and `p = l.position < 2^18`;
* `entry_ownerN`: every log entry of `genN tape C D` is in exactly one of: an
  adversary block, the block of call `m < n` (its sampler segment of call `m` if
  its origin is `sampler`, then its simulator segment), or the terminal
  verifier's tail; the `m`-th call block follows exactly `m` earlier call blocks.
No probability is bounded; nothing restricts the adversary. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round196
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196
attribute [local instance] Classical.propDecidable

/-- The number of log entries before the blocks `pre`. -/
def plen (pre : List Blk) : Nat := (pre.flatMap Blk.log).length

theorem orig_length_blk (b : Blk) : b.orig.length = b.log.length := by
  cases b <;> simp [Blk.orig, Blk.log]

theorem flat_orig_length (bs : List Blk) :
    (bs.flatMap Blk.orig).length = (bs.flatMap Blk.log).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, orig_length_blk, ih]

theorem index_block : ∀ (bs : List Blk) (i : Nat), i < (bs.flatMap Blk.log).length →
    ∃ (pre : List Blk) (b : Blk) (post : List Blk), bs = pre ++ b :: post ∧
      plen pre ≤ i ∧ i < plen pre + b.log.length ∧
      (bs.flatMap Blk.orig)[i]? = b.orig[i - plen pre]? := by
  intro bs
  induction bs with
  | nil => intro i h; simp at h
  | cons b bs ih =>
    intro i h
    by_cases c : i < b.log.length
    · refine ⟨[], b, bs, rfl, by simp [plen], by simpa [plen] using c, ?_⟩
      have c' : i < b.orig.length := by rw [orig_length_blk]; exact c
      simp only [List.flatMap_cons, plen, List.flatMap_nil, List.length_nil, Nat.sub_zero]
      rw [List.getElem?_append_left c']
    · have h' : i - b.log.length < (bs.flatMap Blk.log).length := by
        simp only [List.flatMap_cons, List.length_append] at h; omega
      obtain ⟨pre, b', post, eq, h1, h2, h3⟩ := ih (i - b.log.length) h'
      refine ⟨b :: pre, b', post, by rw [eq]; rfl, ?_, ?_, ?_⟩
      · simp only [plen, List.flatMap_cons, List.length_append] at h1 ⊢; omega
      · simp only [plen, List.flatMap_cons, List.length_append] at h2 ⊢; omega
      · have c' : ¬ i < b.orig.length := by rw [orig_length_blk]; exact c
        simp only [List.flatMap_cons]
        rw [List.getElem?_append_right (by omega)]
        rw [orig_length_blk, h3]
        simp only [plen, List.flatMap_cons, List.length_append]
        congr 1; omega

/-- Where an entry of the block list lies. -/
theorem entry_owner_blocks (bs : List Blk) (i : Nat) (h : i < (bs.flatMap Blk.log).length) :
    (∃ pre L post, bs = pre ++ Blk.adv L :: post ∧ plen pre ≤ i ∧ i < plen pre + L.length ∧
        (bs.flatMap Blk.orig)[i]? = some VisitTrace.Origin.adversary) ∨
    (∃ pre S CL v post, bs = pre ++ Blk.call S CL v :: post ∧ plen pre ≤ i ∧
        i < plen pre + (S.length + CL.length) ∧
        (i - plen pre < S.length → (bs.flatMap Blk.orig)[i]? = some VisitTrace.Origin.sampler) ∧
        (S.length ≤ i - plen pre → (bs.flatMap Blk.orig)[i]? = some VisitTrace.Origin.simulator)) := by
  obtain ⟨pre, b, post, eq, h1, h2, h3⟩ := index_block bs i h
  cases b with
  | adv L =>
    left
    refine ⟨pre, L, post, eq, h1, by simpa [Blk.log] using h2, ?_⟩
    rw [h3]
    simp only [Blk.log] at h2
    simp only [Blk.orig, List.getElem?_replicate]
    rw [if_pos (by omega)]
  | call S CL v =>
    right
    simp only [Blk.log, List.length_append] at h2
    refine ⟨pre, S, CL, v, post, eq, h1, h2, ?_, ?_⟩
    · intro lt
      rw [h3]
      simp only [Blk.orig]
      rw [List.getElem?_append_left (by simpa using lt), List.getElem?_replicate, if_pos lt]
    · intro ge
      rw [h3]
      simp only [Blk.orig]
      rw [List.getElem?_append_right (by simpa using ge)]
      simp only [List.length_replicate, List.getElem?_replicate]
      rw [if_pos (by omega)]

theorem good_split (tape : Nat → State) (H : Bytes → State) :
    ∀ (pre post : List Blk) (S CL : List (Bytes × State)) (v : Invocation SRun) (k : Nat),
      Good tape H (pre ++ Blk.call S CL v :: post) k →
      S = (eval H (sampleN tape (k + (pre.filter Blk.isCall).length) 0)).1 ∧
      v.publicInput = Round155.fixedPublic ∧
      v.history.replies.length = k + (pre.filter Blk.isCall).length ∧
      v.call = callRecN tape H v.history (k + (pre.filter Blk.isCall).length) ∧
      CL = Round163Core.jointLog (saltsN tape v.history)
        (baseN (k + (pre.filter Blk.isCall).length)) 18 H Round155.fixedPublic ∧
      v.after = post.flatMap Blk.log := by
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
      have := ih post S CL v k (by simpa [Good] using g)
      simpa [List.filter_cons, Blk.isCall] using this
    | call S' CL' v' =>
      obtain ⟨_, _, _, _, _, _, g'⟩ := g
      obtain ⟨a, b, c, d, e, f⟩ := ih post S CL v (k+1) g'
      have idx : k + 1 + (pre.filter Blk.isCall).length =
          k + ((Blk.call S' CL' v' :: pre).filter Blk.isCall).length := by
        simp only [List.filter_cons, Blk.isCall, ite_true, List.length_cons]; omega
      rw [idx] at a c d e
      exact ⟨a, b, c, d, e, f⟩

theorem mem_vis_split : ∀ (bs : List Blk) (v : Invocation SRun), v ∈ bs.flatMap Blk.vis →
    ∃ (pre post : List Blk) (S CL : List (Bytes × State)), bs = pre ++ Blk.call S CL v :: post := by
  intro bs
  induction bs with
  | nil => intro v h; simp at h
  | cons b bs ih =>
    intro v h
    cases b with
    | adv L =>
      simp only [List.flatMap_cons, Blk.vis, List.nil_append] at h
      obtain ⟨pre, post, S, CL, eq⟩ := ih v h
      exact ⟨Blk.adv L :: pre, post, S, CL, by rw [eq]; rfl⟩
    | call S CL w =>
      simp only [List.flatMap_cons, Blk.vis, List.singleton_append, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨[], bs, S, CL, rfl⟩
      · obtain ⟨pre, post, S', CL', eq⟩ := ih v h
        exact ⟨Blk.call S CL w :: pre, post, S', CL', by rw [eq]; rfl⟩

/-- Item 1, saved leaves: every saved leaf of a visit of the `N`-call experiment
is a leaf of call `m < n`, computed from that call's history. -/
theorem saved_exactN {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run H (genN tape C D)).2.2.2 t l) :
    ∃ (m : Nat) (h : History), m < n ∧ h.replies.length = m ∧
      l = Round173.callLeaf (saltsN tape h) (baseN m) H 18 l.position ∧
      l.position < 2 ^ 18 ∧ l.instanceId = (baseN m).instanceId ∧ t = Tree.C1 := by
  obtain ⟨bs, V, _, _, vis, cnt, g⟩ := genN_blocks tape C D H
  obtain ⟨v, mem, sv⟩ := saved
  rw [vis] at mem
  obtain ⟨v0, mem0, rfl⟩ := List.mem_map.mp mem
  obtain ⟨pre, post, S, CL, eq⟩ := mem_vis_split bs v0 mem0
  rw [eq] at g cnt
  obtain ⟨_, _, hr, hc, _, _⟩ := good_split tape H pre post S CL v0 0 g
  simp only [Nat.zero_add] at hr hc
  have lt : (pre.filter Blk.isCall).length < n := by
    rw [← cnt]; simp [List.filter_append, List.filter_cons, Blk.isCall]
  have sv' : Round49.Saved (Round163Core.jointRun (saltsN tape v0.history)
      (baseN (pre.filter Blk.isCall).length) 18 H Round155.fixedPublic) t l := by
    have e : (Round97.extendCall V v0).call = v0.call := rfl
    simp only [e, hc, callRecN] at sv
    exact sv
  have facts := Round163Core.joint_saved_meta _ _ H 18 _ t l sv'
  exact ⟨_, v0.history, lt, hr, Round173.joint_saved_exact _ _ H 18 _ t l sv',
    facts.2.2.2, facts.2.1, facts.1⟩

/-- Item 1, log entries: every entry of the `N`-call experiment's log is in an
adversary block, in the block of one call `m < n` (sampler segment of call `m`,
then simulator segment, the `m`-th call block following exactly `m` call blocks),
or in the terminal verifier's tail. -/
theorem entry_ownerN {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Nat) (e : Bytes × State)
    (_hl : (run H (genN tape C D)).1[i]? = some e) :
    ∃ (bs : List Blk) (V : List (Bytes × State)),
      (run H (genN tape C D)).1 = bs.flatMap Blk.log ++ V ∧
      (run H (genN tape C D)).2.2.1 =
        bs.flatMap Blk.orig ++ List.replicate V.length VisitTrace.Origin.verifier ∧
      (bs.filter Blk.isCall).length = n ∧
      ((bs.flatMap Blk.log).length ≤ i ∨
       (∃ pre L post, bs = pre ++ Blk.adv L :: post ∧ plen pre ≤ i ∧ i < plen pre + L.length ∧
          (run H (genN tape C D)).2.2.1[i]? = some VisitTrace.Origin.adversary) ∨
       (∃ pre S CL v post, bs = pre ++ Blk.call S CL v :: post ∧ plen pre ≤ i ∧
          i < plen pre + (S.length + CL.length) ∧
          (pre.filter Blk.isCall).length < n ∧
          S = (eval H (sampleN tape (pre.filter Blk.isCall).length 0)).1 ∧
          v.history.replies.length = (pre.filter Blk.isCall).length ∧
          CL = Round163Core.jointLog (saltsN tape v.history)
            (baseN (pre.filter Blk.isCall).length) 18 H Round155.fixedPublic ∧
          v.after = post.flatMap Blk.log ∧
          (i - plen pre < S.length →
            (run H (genN tape C D)).2.2.1[i]? = some VisitTrace.Origin.sampler) ∧
          (S.length ≤ i - plen pre →
            (run H (genN tape C D)).2.2.1[i]? = some VisitTrace.Origin.simulator))) := by
  obtain ⟨bs, V, lg, og, _, cnt, g⟩ := genN_blocks tape C D H
  refine ⟨bs, V, lg, og, cnt, ?_⟩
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
    rw [eq] at g cnt
    obtain ⟨a, _, c, _, d, f⟩ := good_split tape H pre post S CL v 0 g
    simp only [Nat.zero_add] at a c d
    have ltn : (pre.filter Blk.isCall).length < n := by
      rw [← cnt]; simp [List.filter_append, List.filter_cons, Blk.isCall]
    exact ⟨pre, S, CL, v, post, eq, h1, h2, ltn, a, c, d, f,
      fun x => by rw [orig_at]; exact hs x, fun x => by rw [orig_at]; exact hm x⟩

#print axioms index_block
#print axioms entry_owner_blocks
#print axioms good_split
#print axioms mem_vis_split
#print axioms saved_exactN
#print axioms entry_ownerN
end AspisRR.Round196
end
