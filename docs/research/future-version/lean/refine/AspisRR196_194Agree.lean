import AspisRR196_194Canon

/-! Round 194, item 1 (second part): the canonical view agrees with the view of
ANY block decomposition that has the facts of `game_blocks` (`Round193.Facts`).
The block boundary is read off the origin list: the view before call `m` is the
prefix of the log that precedes the `(m * 262145 + 1)`-th sampler-origin entry,
and the origin list is the same for every decomposition. The comparison is
therefore at the level of the log and origin lists, which is all the view
contains; `BlkEq` data of the blocks is not compared (an adversary block may be
split in several ways). -/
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

def cntS (l : List VisitTrace.Origin) : Nat :=
  (l.filter (fun o => o = VisitTrace.Origin.sampler)).length

theorem cntS_append (a b : List VisitTrace.Origin) : cntS (a ++ b) = cntS a + cntS b := by
  simp only [cntS, List.filter_append, List.length_append]

theorem cntS_cons_sampler (l : List VisitTrace.Origin) :
    cntS (VisitTrace.Origin.sampler :: l) = cntS l + 1 := by
  simp [cntS, List.filter_cons]

theorem cntS_cons_ne (o : VisitTrace.Origin) (ne : o ≠ VisitTrace.Origin.sampler)
    (l : List VisitTrace.Origin) : cntS (o :: l) = cntS l := by
  simp [cntS, List.filter_cons, ne]

def BlkWide : Blk → Prop
  | .adv _ => True
  | .call S _ _ => S.length = 262145

theorem good_wide (tape : Nat → State) (H : Bytes → State) :
    ∀ (bs : List Blk) (k : Nat), Good tape H bs k → ∀ b ∈ bs, BlkWide b := by
  intro bs
  induction bs with
  | nil => intro k _ b hb; simp at hb
  | cons b bs ih =>
    intro k g c hc
    cases b with
    | adv L =>
      simp only [Good] at g
      rcases List.mem_cons.mp hc with e | e
      · subst e; trivial
      · exact ih k g c e
    | call S CL v =>
      obtain ⟨hS, _, _, _, _, _, g'⟩ := g
      rcases List.mem_cons.mp hc with e | e
      · subst e
        show S.length = 262145
        rw [hS]; exact sampleN_length_any tape H k 0
      · exact ih (k+1) g' c e

theorem cnt_flat : ∀ (bs : List Blk), (∀ b ∈ bs, BlkWide b) →
    cntS (bs.flatMap Blk.orig) = (bs.filter Blk.isCall).length * 262145 := by
  intro bs
  induction bs with
  | nil => intro _; rfl
  | cons b bs ih =>
    intro w
    have w1 : BlkWide b := w b (List.mem_cons_self)
    have w2 : ∀ c ∈ bs, BlkWide c := fun c hc => w c (List.mem_cons_of_mem _ hc)
    have e := ih w2
    cases b with
    | adv L =>
      simp only [List.flatMap_cons, cntS_append, Blk.orig, List.filter_cons, Blk.isCall,
        Bool.false_eq_true, ite_false, e]
      have : cntS (List.replicate L.length VisitTrace.Origin.adversary) = 0 :=
        count_replicate_other _ _ (by intro h; cases h)
      rw [this]; omega
    | call S CL v =>
      simp only [BlkWide] at w1
      simp only [List.flatMap_cons, cntS_append, Blk.orig, List.filter_cons, Blk.isCall,
        ite_true, List.length_cons, e]
      have a : cntS (List.replicate S.length VisitTrace.Origin.sampler) = S.length :=
        count_replicate_self _
      have b : cntS (List.replicate CL.length VisitTrace.Origin.simulator) = 0 :=
        count_replicate_other _ _ (by intro h; cases h)
      rw [a, b, w1, Nat.succ_mul]; omega

theorem mem_before : ∀ (m : Nat) (bs : List Blk) (b : Blk), b ∈ before m bs → b ∈ bs := by
  intro m bs b hb
  obtain ⟨r, e⟩ := before_prefix m bs
  rw [e]
  exact List.mem_append_left _ hb

theorem mem_before_call {bs : List Blk} {m : Nat} {S CL : List (Bytes × State)}
    {v : Invocation SRun} {post : List Blk}
    (e : bs = before m bs ++ Blk.call S CL v :: post) : Blk.call S CL v ∈ bs := by
  have : Blk.call S CL v ∈ before m bs ++ Blk.call S CL v :: post :=
    List.mem_append_right _ List.mem_cons_self
  rwa [← e] at this

theorem orig_call_split (S CL : List (Bytes × State)) (v : Invocation SRun) (post : List Blk)
    (r : Nat) (hS : S.length = r + 1) :
    (Blk.call S CL v :: post).flatMap Blk.orig =
      VisitTrace.Origin.sampler :: (List.replicate r VisitTrace.Origin.sampler ++
        (List.replicate CL.length VisitTrace.Origin.simulator ++ post.flatMap Blk.orig)) := by
  simp only [List.flatMap_cons, Blk.orig, hS, List.replicate_succ, List.cons_append,
    List.append_assoc]

theorem before_whole : ∀ (bs : List Blk) (m : Nat), (bs.filter Blk.isCall).length ≤ m →
    before m bs = bs := by
  intro bs
  induction bs with
  | nil => intro m _; rfl
  | cons b bs ih =>
    intro m h
    cases b with
    | adv L =>
      simp only [List.filter_cons, Blk.isCall, Bool.false_eq_true, ite_false] at h
      simp only [before]; rw [ih m h]
    | call S CL v =>
      simp only [List.filter_cons, Blk.isCall, ite_true, List.length_cons] at h
      cases m with
      | zero => omega
      | succ m => simp only [before]; rw [ih m (by omega)]

theorem split_sampler (s : VisitTrace.Origin) :
    ∀ (O O' X X' : List VisitTrace.Origin), O ++ s :: X = O' ++ s :: X' →
      (O.filter (fun o => o = s)).length = (O'.filter (fun o => o = s)).length → O = O' := by
  intro O
  induction O with
  | nil =>
    intro O' X X' e c
    cases O' with
    | nil => rfl
    | cons o O2 =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, _⟩ := e
      simp [List.filter_cons] at c
  | cons o O1 ih =>
    intro O' X X' e c
    cases O' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, _⟩ := e
      simp [List.filter_cons] at c
    | cons o2 O2 =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e2⟩ := e
      by_cases h : o = s
      · simp [List.filter_cons, h] at c
        rw [ih O2 X X' e2 (by omega)]
      · simp [List.filter_cons, h] at c
        rw [ih O2 X X' e2 c]

/-- The view before call `m` is the same for any two block decompositions with
the facts of `game_blocks`. -/
theorem view_unique (tape : Nat → State) (H : Bytes → State) {n : Nat} (C : CampN n)
    (k j : Nat) (xs hs : List Public) (q : Nat) (h : History) (bs1 bs2 : List Blk)
    (F1 : Facts tape H C k j xs hs q h bs1) (F2 : Facts tape H C k j xs hs q h bs2)
    (m : Nat) :
    ((before m bs1).flatMap Blk.log, (before m bs1).flatMap Blk.orig) =
      ((before m bs2).flatMap Blk.log, (before m bs2).flatMap Blk.orig) := by
  obtain ⟨l1, o1, _, c1, g1⟩ := F1
  obtain ⟨l2, o2, _, c2, g2⟩ := F2
  have tl : bs1.flatMap Blk.log = bs2.flatMap Blk.log := l1.symm.trans l2
  have tot : bs1.flatMap Blk.orig = bs2.flatMap Blk.orig := o1.symm.trans o2
  by_cases lt : m < n
  · have w1 := good_wide tape H bs1 k g1
    have w2 := good_wide tape H bs2 k g2
    obtain ⟨S1, CL1, v1, post1, e1⟩ := before_call bs1 m (by rw [c1]; exact lt)
    obtain ⟨S2, CL2, v2, post2, e2⟩ := before_call bs2 m (by rw [c2]; exact lt)
    have wS1 : S1.length = 262144 + 1 := by
      have := w1 (Blk.call S1 CL1 v1) (mem_before_call e1)
      exact this
    have wS2 : S2.length = 262144 + 1 := by
      have := w2 (Blk.call S2 CL2 v2) (mem_before_call e2)
      exact this
    have cnt1 : cntS ((before m bs1).flatMap Blk.orig) = m * 262145 := by
      rw [cnt_flat _ (fun b hb => w1 b (mem_before m bs1 b hb)), before_count bs1 m (by rw [c1]; exact lt)]
    have cnt2 : cntS ((before m bs2).flatMap Blk.orig) = m * 262145 := by
      rw [cnt_flat _ (fun b hb => w2 b (mem_before m bs2 b hb)), before_count bs2 m (by rw [c2]; exact lt)]
    have eT1 : bs1.flatMap Blk.orig = (before m bs1).flatMap Blk.orig ++
        VisitTrace.Origin.sampler :: (List.replicate 262144 VisitTrace.Origin.sampler ++
          (List.replicate CL1.length VisitTrace.Origin.simulator ++
            post1.flatMap Blk.orig)) := by
      conv_lhs => rw [e1]
      rw [List.flatMap_append, orig_call_split S1 CL1 v1 post1 262144 wS1]
    have eT2 : bs2.flatMap Blk.orig = (before m bs2).flatMap Blk.orig ++
        VisitTrace.Origin.sampler :: (List.replicate 262144 VisitTrace.Origin.sampler ++
          (List.replicate CL2.length VisitTrace.Origin.simulator ++
            post2.flatMap Blk.orig)) := by
      conv_lhs => rw [e2]
      rw [List.flatMap_append, orig_call_split S2 CL2 v2 post2 262144 wS2]
    have eO : (before m bs1).flatMap Blk.orig = (before m bs2).flatMap Blk.orig :=
      split_sampler _ _ _ _ _ (by rw [← eT1, ← eT2]; exact tot) (by
        have a : cntS ((before m bs1).flatMap Blk.orig) = cntS ((before m bs2).flatMap Blk.orig) := by
          rw [cnt1, cnt2]
        exact a)
    have lenL : ((before m bs1).flatMap Blk.log).length = ((before m bs2).flatMap Blk.log).length := by
      rw [← flat_orig_length, ← flat_orig_length, eO]
    obtain ⟨r1, r2⟩ := before_prefix m bs1
    obtain ⟨s1, s2⟩ := before_prefix m bs2
    have tl' : (before m bs1).flatMap Blk.log ++ r1.flatMap Blk.log =
        (before m bs2).flatMap Blk.log ++ s1.flatMap Blk.log := by
      rw [← List.flatMap_append, ← List.flatMap_append, ← r2, ← s2]; exact tl
    have eL := (List.append_inj tl' lenL).1
    rw [eL, eO]
  · rw [before_whole bs1 m (by omega), before_whole bs2 m (by omega)]
    rw [tl, tot]

/-- The view before call `m` of the canonical blocks is the view of ANY block
decomposition with the facts of `game_blocks`. -/
theorem canon_view_agrees (tape : Nat → State) (H : Bytes → State) {n : Nat} (C : CampN n)
    (m : Nat) (bs : List Blk)
    (F : Facts tape H C 0 0 [] [] 0 Round168.Fixed.initial bs) :
    viewN tape H C m = ((before m bs).flatMap Blk.log, (before m bs).flatMap Blk.orig) :=
  view_unique tape H C 0 0 [] [] 0 Round168.Fixed.initial _ _
    (canon_facts tape H C 0 0 [] [] 0 Round168.Fixed.initial rfl) F m

#print axioms good_wide
#print axioms cnt_flat
#print axioms split_sampler
#print axioms view_unique
#print axioms canon_view_agrees
end AspisRR.Round196
end
