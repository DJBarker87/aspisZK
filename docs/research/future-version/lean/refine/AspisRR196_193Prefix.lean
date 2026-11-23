import AspisRR196_193Param

/-! Round 193, item 2 (prefix part): for any campaign `C : CampN n`, oracle and
two tapes that agree on every coordinate below `m`, the blocks of the experiment
before the `m`-th honest call (every adversary read, every sampler and simulator
segment and every visit core of calls `0 .. m-1`) are the same. The data of the
`m`-th call and everything after it may differ. Hence the adversary's view up to
the start of call `m` is computed without the `m`-th seed coordinate (any tape
`update tape m s` gives the same view). This is a deterministic statement about
the experiment for a given oracle; it is not the product law of the tape. -/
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

/-- The run of the game, abbreviated. -/
abbrev GR (tape : Nat → State) (H : Bytes → State) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) :=
  run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape adv j xs hs q h)

/-- The block facts of `game_blocks`, for a campaign and a block list. -/
def Facts (tape : Nat → State) (H : Bytes → State) {n : Nat} (C : CampN n) (k j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (bs : List Blk) : Prop :=
  (GR tape H (C.toAdv k) j xs hs q h).1 = bs.flatMap Blk.log ∧
  (GR tape H (C.toAdv k) j xs hs q h).2.2.1 = bs.flatMap Blk.orig ∧
  (GR tape H (C.toAdv k) j xs hs q h).2.2.2 = bs.flatMap Blk.vis ∧
  (bs.filter Blk.isCall).length = n ∧ Good tape H bs k

/-! ### The data of one honest call, named. -/

/-- The run equation of one honest call, with the data as variables. -/
def CallEq (tape : Nat → State) (H : Bytes → State) {n : Nat} (f : Reply → CampN n)
    (k j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (P : List (Bytes × State) × Public) (hx : History)
    (c : List (Bytes × State) × JointCall SRun) (h' : History) : Prop :=
  GR tape H (.prove_h k (fun r => (f r).toAdv (k+1))) j xs hs q h =
      (P.1 ++ (c.1 ++ (GR tape H ((f c.2.reply).toAdv (k+1)) (j+1) (P.2 :: xs) (P.2 :: hs) q h').1),
        (GR tape H ((f c.2.reply).toAdv (k+1)) (j+1) (P.2 :: xs) (P.2 :: hs) q h').2.1,
        List.replicate P.1.length VisitTrace.Origin.sampler ++
          (List.replicate c.1.length VisitTrace.Origin.simulator ++
            (GR tape H ((f c.2.reply).toAdv (k+1)) (j+1) (P.2 :: xs) (P.2 :: hs) q h').2.2.1),
        ⟨P.2, hx, c.2, (GR tape H ((f c.2.reply).toAdv (k+1)) (j+1) (P.2 :: xs) (P.2 :: hs) q h').1⟩ ::
          (GR tape H ((f c.2.reply).toAdv (k+1)) (j+1) (P.2 :: xs) (P.2 :: hs) q h').2.2.2)

/-- The data of the honest call `k`, named. -/
def CallData (tape : Nat → State) (H : Bytes → State) {n : Nat} (f : Reply → CampN n)
    (k j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (P : List (Bytes × State) × Public) (hx : History)
    (c : List (Bytes × State) × JointCall SRun) (h' : History) : Prop :=
  P = eval H (sampleN tape k (Round155.tape j)) ∧
  hx = ⟨P.1.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ P.1, h.replies⟩ ∧
  c = eval H (callCodeN tape (Round155.tape j) P.2 hx) ∧
  h' = ⟨c.1.foldl (fun tab av => put tab av.1 av.2) hx.table, hx.log ++ c.1,
    hx.replies ++ [c.2.reply]⟩ ∧
  CallEq tape H f k j xs hs q h P hx c h'

theorem call_data (tape : Nat → State) (H : Bytes → State) {n : Nat} (f : Reply → CampN n)
    (k j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    ∃ P hx c h', CallData tape H f k j xs hs q h P hx c h' := by
  obtain ⟨P, hx, c, h', a, b, d, e, r⟩ :=
    game_call_named (sampleN tape) (callCodeN tape) Round155.tape Round155.tape k
      (fun r => (f r).toAdv (k+1)) j xs hs q h H
  exact ⟨P, hx, c, h', a, b, d, e, r⟩

/-- One honest call: facts of the rest give facts of the call node. -/
theorem facts_call (tape : Nat → State) (H : Bytes → State) {n : Nat} (f : Reply → CampN n)
    (k j : Nat) (xs hs : List Public) (q : Nat) (h : History) (hk : h.replies.length = k)
    (P : List (Bytes × State) × Public) (hx : History)
    (c : List (Bytes × State) × JointCall SRun) (h' : History)
    (dat : CallData tape H f k j xs hs q h P hx c h') (bs : List Blk)
    (rest : Facts tape H (f c.2.reply) (k+1) (j+1) (P.2 :: xs) (P.2 :: hs) q h' bs) :
    Facts tape H (.call f) k j xs hs q h
      (Blk.call P.1 c.1 ⟨P.2, hx, c.2, bs.flatMap Blk.log⟩ :: bs) := by
  obtain ⟨hP, hhx, hc, hh', e⟩ := dat
  obtain ⟨l, o, v, cnt, g⟩ := rest
  have hP' : P = ((inputsN tape k).map (fun z => (z,H z)) ++ [([],H [])], Round155.fixedPublic) := by
    rw [hP]; exact sampleN_eval_any tape H k _
  have hP1 : P.1 = (eval H (sampleN tape k 0)).1 := by rw [hP', sampleN_eval]
  have hP2 : P.2 = Round155.fixedPublic := by rw [hP']
  have hxr : hx.replies.length = k := by rw [hhx]; exact hk
  have hc' : c = (Round163Core.jointLog (saltsN tape hx) (baseN k) 18 H Round155.fixedPublic,
      callRecN tape H hx k) := by
    rw [hc, hP2, callN_eval, hxr]
  unfold CallEq at e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [CampN.toAdv]; rw [e, l]; simp [Blk.log]
  · simp only [CampN.toAdv]; rw [e, o]; simp [Blk.orig]
  · simp only [CampN.toAdv]; rw [e, v, l]; simp [Blk.vis]
  · simp only [List.filter_cons, Blk.isCall, ite_true, List.length_cons, cnt]
  · refine ⟨hP1, hP2, hxr, ?_, ?_, rfl, g⟩
    · rw [hc']
    · rw [hc']

theorem facts_ask (tape : Nat → State) (H : Bytes → State) {n : Nat} (a : Bytes)
    (f : State → CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (bs : List Blk)
    (rest : Facts tape H (f (H a)) k j xs hs (q+1)
      ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩ bs) :
    Facts tape H (.ask a f) k j xs hs q h (Blk.adv [(a,H a)] :: bs) := by
  obtain ⟨l, o, v, cnt, g⟩ := rest
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [CampN.toAdv]; rw [GR, game_hash_named, l]; simp [Blk.log]
  · simp only [CampN.toAdv]; rw [GR, game_hash_named, o]; simp [Blk.orig]
  · simp only [CampN.toAdv]; rw [GR, game_hash_named, v]; simp [Blk.vis]
  · simpa [Blk.isCall] using cnt
  · simpa [Good] using g

theorem facts_submit (tape : Nat → State) (H : Bytes → State) (P : Program Bytes State Input)
    (k j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    Facts tape H (.submit P) k j xs hs q h [Blk.adv (eval H P).1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [GR, CampN.toAdv, Round188.game_advOf, Round188.run_advPart, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Blk.log]
  · simp only [GR, CampN.toAdv, Round188.game_advOf, Round188.run_advPart, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Blk.orig]
  · simp only [GR, CampN.toAdv, Round188.game_advOf, Round188.run_advPart, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Blk.vis]
  · simp [Blk.isCall]
  · simp [Good]

/-! ### Agreement of blocks before the `m`-th call. -/

def BlkEq : Blk → Blk → Prop
  | .adv L, .adv L' => L = L'
  | .call S CL v, .call S' CL' v' =>
      S = S' ∧ CL = CL' ∧ v.publicInput = v'.publicInput ∧ v.history = v'.history ∧
        v.call = v'.call
  | _, _ => False

/-- The blocks before the `m`-th call block (all blocks if there are at most `m` calls). -/
def before : Nat → List Blk → List Blk
  | _, [] => []
  | m, .adv L :: bs => .adv L :: before m bs
  | 0, .call _ _ _ :: _ => []
  | m+1, .call S CL v :: bs => .call S CL v :: before m bs

theorem blkEq_refl_adv (L : List (Bytes × State)) : BlkEq (.adv L) (.adv L) := rfl

theorem blkEq_log : ∀ {a b : Blk}, BlkEq a b → a.log = b.log ∧ a.orig = b.orig := by
  intro a b h
  cases a <;> cases b <;> simp only [BlkEq] at h
  · subst h; exact ⟨rfl, rfl⟩
  · obtain ⟨h1, h2, _⟩ := h
    subst h1; subst h2; exact ⟨rfl, rfl⟩

theorem forall2_flat : ∀ {xs ys : List Blk}, List.Forall₂ BlkEq xs ys →
    xs.flatMap Blk.log = ys.flatMap Blk.log ∧ xs.flatMap Blk.orig = ys.flatMap Blk.orig := by
  intro xs ys h
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hab _ ih =>
    obtain ⟨a1, a2⟩ := blkEq_log hab
    simp only [List.flatMap_cons, a1, a2, ih.1, ih.2, and_self]

theorem before_prefix : ∀ (m : Nat) (bs : List Blk), ∃ rest, bs = before m bs ++ rest := by
  intro m bs
  induction bs generalizing m with
  | nil => exact ⟨[], rfl⟩
  | cons b bs ih =>
    cases b with
    | adv L =>
      obtain ⟨r, e⟩ := ih m
      exact ⟨r, by simp only [before, List.cons_append]; rw [← e]⟩
    | call S CL v =>
      cases m with
      | zero => exact ⟨Blk.call S CL v :: bs, by simp [before]⟩
      | succ m =>
        obtain ⟨r, e⟩ := ih m
        exact ⟨r, by simp only [before, List.cons_append]; rw [← e]⟩

theorem prefix_agree (tape tape' : Nat → State) (H : Bytes → State) (m : Nat)
    (agree : ∀ j, j < m → tape j = tape' j) :
    ∀ {n : Nat} (C : CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      h.replies.length = k → k ≤ m →
      ∃ bs bs' : List Blk, Facts tape H C k j xs hs q h bs ∧ Facts tape' H C k j xs hs q h bs' ∧
        List.Forall₂ BlkEq (before (m - k) bs) (before (m - k) bs') := by
  intro n C
  induction C with
  | submit P =>
    intro k j xs hs q h hk km
    exact ⟨_, _, facts_submit tape H P k j xs hs q h, facts_submit tape' H P k j xs hs q h,
      by simp only [before]; exact List.Forall₂.cons (blkEq_refl_adv _) List.Forall₂.nil⟩
  | ask a f ih =>
    intro k j xs hs q h hk km
    obtain ⟨bs, bs', r, r', agr⟩ := ih (H a) k j xs hs (q+1)
      ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩ hk km
    exact ⟨_, _, facts_ask tape H a f k j xs hs q h bs r, facts_ask tape' H a f k j xs hs q h bs' r',
      by simp only [before]; exact List.Forall₂.cons (blkEq_refl_adv _) agr⟩
  | call f ih =>
    intro k j xs hs q h hk km
    obtain ⟨P, hx, c, h', dat⟩ := call_data tape H f k j xs hs q h
    obtain ⟨P', hx', c', h'', dat'⟩ := call_data tape' H f k j xs hs q h
    by_cases lt : k < m
    · have eP : P' = P := by
        rw [dat'.1, dat.1]; exact sampleN_congr tape' tape k (agree k lt).symm H _
      subst eP
      have eHx : hx' = hx := by rw [dat'.2.1, dat.2.1]
      subst eHx
      have hxr : hx'.replies.length = k := by rw [dat.2.1]; exact hk
      have eC : c' = c := by
        rw [dat'.2.2.1, dat.2.2.1]
        have hP2 : P'.2 = Round155.fixedPublic := by
          rw [dat.1, sampleN_eval_any]
        rw [hP2]
        exact callCodeN_congr tape' tape H _ _ (by rw [hxr]; exact (agree k lt).symm)
      subst eC
      have eH : h'' = h' := by rw [dat'.2.2.2.1, dat.2.2.2.1]
      subst eH
      have hh'r : h''.replies.length = k + 1 := by
        rw [dat.2.2.2.1]; simp only [List.length_append, List.length_singleton, hxr]
      obtain ⟨bs, bs', r, r', agr⟩ := ih c'.2.reply (k+1) (j+1) (P'.2 :: xs) (P'.2 :: hs) q h''
        hh'r (by omega)
      refine ⟨_, _, facts_call tape H f k j xs hs q h hk P' hx' c' h'' dat bs r,
        facts_call tape' H f k j xs hs q h hk P' hx' c' h'' dat' bs' r', ?_⟩
      have idx : m - k = (m - (k + 1)) + 1 := by omega
      rw [idx]
      simp only [before]
      refine List.Forall₂.cons ?_ agr
      simp only [BlkEq, and_self]
    · have kk : k = m := by omega
      subst kk
      obtain ⟨bs, r⟩ := game_blocks tape H (f c.2.reply) (k+1) (j+1)
        (P.2 :: xs) (P.2 :: hs) q h'
        (by rw [dat.2.2.2.1, dat.2.1]; simp [hk])
      obtain ⟨bs', r'⟩ := game_blocks tape' H (f c'.2.reply) (k+1) (j+1)
        (P'.2 :: xs) (P'.2 :: hs) q h''
        (by rw [dat'.2.2.2.1, dat'.2.1]; simp [hk])
      exact ⟨_, _, facts_call tape H f k j xs hs q h hk P hx c h' dat bs r,
        facts_call tape' H f k j xs hs q h hk P' hx' c' h'' dat' bs' r',
        by simp [before]⟩

#print axioms call_data
#print axioms facts_call
#print axioms facts_ask
#print axioms facts_submit
#print axioms forall2_flat
#print axioms before_prefix
#print axioms prefix_agree
end AspisRR.Round196
end
