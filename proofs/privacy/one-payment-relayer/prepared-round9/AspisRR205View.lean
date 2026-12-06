import AspisRR205Canon

/-! Round 205, item 1(b) (second part): `chainSpec` from a fresh campaign state is the
canonical view followed by the sampler segment.

* `preSpec m C k h`: the log of the game from the campaign `C`, call index `k` and history
  `h`, up to and including the sampler segment of the `m`-th honest call from here (the
  same recursion as round 198's `phasedLog`, stopped after the sampler of call `m`).
* `readySpec m C j xs hs q h`: the state the stage program of that call ends in.
* `preSpec_viewN`: for `m < n`, `(viewN tape K C m).1 ++ (stepP tape K m).1 = preSpec ..`
  (generalized to every call index `k` and history `h`).
* `chainSpec_after`: the chain from an `after` state is the rest of the call followed by the
  chain from the fresh continuation.
* `chainSpec_fresh`: for `m < n`, `chainSpec m (fresh C ..) = (preSpec .., readySpec ..)`.
* `chain_prefix_log`: the log of the program `chainPre` of `m` stages on `K`, at the start
  state of `genN_chain`, is `(viewN tape K C m).1 ++ (stepP tape K m).1`.
No tape, oracle or campaign is restricted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round205
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round198 AspisRR.Round199
open AspisRR.Round201 AspisRR.Round202 AspisRR.Round204
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- The log up to the sampler segment of call `m`, for an arbitrary sampler run `SP` and
published-code run `SC`: the recursion of `preSpec` with those two runs as variables, so that no
equation about it unfolds a concrete tape. -/
def preSpecG (SP : Nat → List (Bytes × State) × Public)
    (SC : History → List (Bytes × State) × JointCall SRun) (K : Bytes → State) :
    (m : Nat) → {n : Nat} → CampN n → Nat → History → List (Bytes × State)
  | _, _, .submit _, _, _ => []
  | m, _, .ask a f, k, h =>
      (a, K a) :: preSpecG SP SC K m (f (K a)) k
        ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩
  | 0, _, .call _, k, _ => (SP k).1
  | m + 1, _, .call f, k, h =>
      (SP k).1 ++ ((SC (stepHx (SP k) h)).1 ++
        preSpecG SP SC K m (f (SC (stepHx (SP k) h)).2.reply) (k + 1)
          (stepH' (stepHx (SP k) h) (SC (stepHx (SP k) h))))

/-- The log of the game from the campaign `C`, call index `k` and history `h`, up to and including
the sampler segment of the `m`-th honest call from here: `preSpecG` at the sampler `stepP` and the
published code `stepC` (its equations are `preSpec_ask`, `preSpec_call_zero`, `preSpec_call_succ`). -/
def preSpec (tape : Nat → State) (K : Bytes → State) :
    (m : Nat) → {n : Nat} → CampN n → Nat → History → List (Bytes × State) :=
  preSpecG (stepP tape K) (stepC tape K) K

def readySpec (tape : Nat → State) (K : Bytes → State) :
    (m : Nat) → {n : Nat} → CampN n → Nat → List Public → List Public → Nat → History → St
  | _, _, .submit P, j, xs, hs, q, h => St.fresh (.submit P) j xs hs q h
  | m, _, .ask a f, j, xs, hs, q, h =>
      readySpec tape K m (f (K a)) j xs hs (q + 1)
        ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩
  | 0, _, .call f, j, xs, hs, q, h => St.ready f j xs hs q (stepHx (stepP tape K j) h)
  | m + 1, _, .call f, j, xs, hs, q, h =>
      readySpec tape K m (f (stepC tape K (stepHx (stepP tape K j) h)).2.reply) (j + 1)
        (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
        (stepH' (stepHx (stepP tape K j) h) (stepC tape K (stepHx (stepP tape K j) h)))

/-! ### Equation lemmas over variables (no tape, oracle or campaign is unfolded) -/

theorem preSpecG_ask (SP : Nat → List (Bytes × State) × Public)
    (SC : History → List (Bytes × State) × JointCall SRun) (K : Bytes → State) (m : Nat) {n : Nat}
    (a : Bytes) (f : State → CampN n) (k : Nat) (h : History) :
    preSpecG SP SC K m (.ask a f) k h =
      (a, K a) :: preSpecG SP SC K m (f (K a)) k
        ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩ := by
  cases m <;> rfl

theorem preSpecG_call_zero (SP : Nat → List (Bytes × State) × Public)
    (SC : History → List (Bytes × State) × JointCall SRun) (K : Bytes → State) {n : Nat}
    (f : Reply → CampN n) (k : Nat) (h : History) :
    preSpecG SP SC K 0 (.call f) k h = (SP k).1 := rfl

theorem preSpecG_call_succ (SP : Nat → List (Bytes × State) × Public)
    (SC : History → List (Bytes × State) × JointCall SRun) (K : Bytes → State) (m : Nat) {n : Nat}
    (f : Reply → CampN n) (k : Nat) (h : History) :
    preSpecG SP SC K (m + 1) (.call f) k h =
      (SP k).1 ++ ((SC (stepHx (SP k) h)).1 ++
        preSpecG SP SC K m (f (SC (stepHx (SP k) h)).2.reply) (k + 1)
          (stepH' (stepHx (SP k) h) (SC (stepHx (SP k) h)))) := rfl

theorem preSpec_ask (tape : Nat → State) (K : Bytes → State) (m : Nat) {n : Nat}
    (a : Bytes) (f : State → CampN n) (k : Nat) (h : History) :
    preSpec tape K m (.ask a f) k h =
      (a, K a) :: preSpec tape K m (f (K a)) k
        ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩ :=
  preSpecG_ask (stepP tape K) (stepC tape K) K m a f k h

theorem preSpec_call_zero (tape : Nat → State) (K : Bytes → State) {n : Nat}
    (f : Reply → CampN n) (k : Nat) (h : History) :
    preSpec tape K 0 (.call f) k h = (stepP tape K k).1 :=
  preSpecG_call_zero (stepP tape K) (stepC tape K) K f k h

theorem preSpec_call_succ (tape : Nat → State) (K : Bytes → State) (m : Nat) {n : Nat}
    (f : Reply → CampN n) (k : Nat) (h : History) :
    preSpec tape K (m + 1) (.call f) k h =
      (stepP tape K k).1 ++ ((stepC tape K (stepHx (stepP tape K k) h)).1 ++
        preSpec tape K m (f (stepC tape K (stepHx (stepP tape K k) h)).2.reply) (k + 1)
          (stepH' (stepHx (stepP tape K k) h) (stepC tape K (stepHx (stepP tape K k) h)))) :=
  preSpecG_call_succ (stepP tape K) (stepC tape K) K m f k h

theorem readySpec_call_succ (tape : Nat → State) (K : Bytes → State) (m : Nat) {n : Nat}
    (f : Reply → CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    readySpec tape K (m + 1) (.call f) j xs hs q h =
      readySpec tape K m (f (stepC tape K (stepHx (stepP tape K j) h)).2.reply) (j + 1)
        (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
        (stepH' (stepHx (stepP tape K j) h) (stepC tape K (stepHx (stepP tape K j) h))) := rfl

theorem canonBlocks_ask (tape : Nat → State) (K : Bytes → State) {n : Nat}
    (a : Bytes) (f : State → CampN n) (k : Nat) (h : History) :
    canonBlocks tape K k (.ask a f) h =
      Blk.adv [(a, K a)] ::
        canonBlocks tape K k (f (K a)) ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩ :=
  rfl

theorem canonBlocks_call (tape : Nat → State) (K : Bytes → State) {n : Nat}
    (f : Reply → CampN n) (k : Nat) (h : History) :
    canonBlocks tape K k (.call f) h =
      Blk.call (stepP tape K k).1 (stepC tape K (stepHx (stepP tape K k) h)).1
        ⟨(stepP tape K k).2, stepHx (stepP tape K k) h,
          (stepC tape K (stepHx (stepP tape K k) h)).2,
          (canonBlocks tape K (k+1) (f (stepC tape K (stepHx (stepP tape K k) h)).2.reply)
            (stepH' (stepHx (stepP tape K k) h)
              (stepC tape K (stepHx (stepP tape K k) h)))).flatMap Blk.log⟩ ::
        canonBlocks tape K (k+1) (f (stepC tape K (stepHx (stepP tape K k) h)).2.reply)
          (stepH' (stepHx (stepP tape K k) h) (stepC tape K (stepHx (stepP tape K k) h))) :=
  rfl

theorem before_adv_cons (m : Nat) (L : List (Bytes × State)) (bs : List Blk) :
    before m (Blk.adv L :: bs) = Blk.adv L :: before m bs := by
  cases m <;> rfl

theorem before_call_zero (S CL : List (Bytes × State)) (v : Invocation SRun) (bs : List Blk) :
    before 0 (Blk.call S CL v :: bs) = [] := rfl

theorem before_call_succ (m : Nat) (S CL : List (Bytes × State)) (v : Invocation SRun)
    (bs : List Blk) :
    before (m + 1) (Blk.call S CL v :: bs) = Blk.call S CL v :: before m bs := rfl

theorem blk_log_call (S CL : List (Bytes × State)) (v : Invocation SRun) :
    Blk.log (Blk.call S CL v) = S ++ CL := rfl

theorem append_regroup {α : Type} (A B F P R : List α) (h : F ++ P = R) :
    A ++ B ++ F ++ P = A ++ (B ++ R) := by
  subst h; simp only [List.append_assoc]

/-! ### The two cases, each on its own -/

theorem preSpec_view_ask (tape : Nat → State) (K : Bytes → State) {n : Nat}
    (a : Bytes) (f : State → CampN n)
    (ih : ∀ (v : State) (m k : Nat) (h : History), m < n →
      (before m (canonBlocks tape K k (f v) h)).flatMap Blk.log ++ (stepP tape K (k + m)).1 =
        preSpec tape K m (f v) k h)
    (m k : Nat) (h : History) (hm : m < n) :
    (before m (canonBlocks tape K k (.ask a f) h)).flatMap Blk.log ++ (stepP tape K (k + m)).1 =
      preSpec tape K m (.ask a f) k h := by
  rw [canonBlocks_ask, before_adv_cons, List.flatMap_cons, preSpec_ask]
  exact congrArg (List.cons _) (ih (K a) m k _ hm)

theorem preSpec_view_call_succ (tape : Nat → State) (K : Bytes → State) {n : Nat}
    (f : Reply → CampN n)
    (ih : ∀ (r : Reply) (m k : Nat) (h : History), m < n →
      (before m (canonBlocks tape K k (f r) h)).flatMap Blk.log ++ (stepP tape K (k + m)).1 =
        preSpec tape K m (f r) k h)
    (m k : Nat) (h : History) (hm : m + 1 < n + 1) :
    (before (m + 1) (canonBlocks tape K k (.call f) h)).flatMap Blk.log ++
        (stepP tape K (k + (m + 1))).1 =
      preSpec tape K (m + 1) (.call f) k h := by
  have hm' : m < n := Nat.lt_of_succ_lt_succ hm
  have e : k + (m + 1) = (k + 1) + m := by omega
  rw [canonBlocks_call, before_call_succ, List.flatMap_cons, blk_log_call, preSpec_call_succ, e]
  exact append_regroup _ _ _ _ _ (ih _ m (k + 1) _ hm')

theorem preSpec_viewN (tape : Nat → State) (K : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (m k : Nat) (h : History), m < n →
      (before m (canonBlocks tape K k C h)).flatMap Blk.log ++ (stepP tape K (k + m)).1 =
        preSpec tape K m C k h := by
  intro n C
  induction C with
  | submit P => intro m k h hm; exact absurd hm (Nat.not_lt_zero _)
  | ask a f ih => intro m k h hm; exact preSpec_view_ask tape K a f ih m k h hm
  | call f ih =>
    intro m k h hm
    cases m with
    | zero =>
      rw [canonBlocks_call, before_call_zero, preSpec_call_zero, List.flatMap_nil, List.nil_append,
        Nat.add_zero]
    | succ m => exact preSpec_view_call_succ tape K f ih m k h hm

/-- The chain from an `after` state is the rest of the call, then the chain from the fresh
continuation. -/
theorem chainSpec_after (tape : Nat → State) (K : Bytes → State) (m : Nat) {n : Nat}
    (f : Reply → CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (hx : History)
    (tr : List (Bytes × State) × State) :
    chainSpec tape K m (St.after f j xs hs q hx tr) =
      ((eval K (postN tape hx tr)).1 ++
        (chainSpec tape K m (St.fresh (f (eval K (postN tape hx tr)).2.reply) (j + 1)
          (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
          (histReply ((eval K (postN tape hx tr)).2.reply,
            ⟨((eval K (postN tape hx tr)).1).foldl (fun tab av => put tab av.1 av.2)
                (histAdd hx tr.1).table,
              (histAdd hx tr.1).log ++ (eval K (postN tape hx tr)).1,
              (histAdd hx tr.1).replies⟩)))).1,
       (chainSpec tape K m (St.fresh (f (eval K (postN tape hx tr)).2.reply) (j + 1)
          (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
          (histReply ((eval K (postN tape hx tr)).2.reply,
            ⟨((eval K (postN tape hx tr)).1).foldl (fun tab av => put tab av.1 av.2)
                (histAdd hx tr.1).table,
              (histAdd hx tr.1).log ++ (eval K (postN tape hx tr)).1,
              (histAdd hx tr.1).replies⟩)))).2) := by
  cases m with
  | zero => rfl
  | succ m =>
    simp only [chainSpec, nxt, List.append_assoc]

/-- An adversary read is prepended. -/
theorem chainSpec_ask (tape : Nat → State) (K : Bytes → State) (m : Nat) {n : Nat}
    (a : Bytes) (f : State → CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    chainSpec tape K m (St.fresh (.ask a f) j xs hs q h) =
      ((a, K a) :: (chainSpec tape K m (St.fresh (f (K a)) j xs hs (q + 1)
          ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩)).1,
       (chainSpec tape K m (St.fresh (f (K a)) j xs hs (q + 1)
          ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩)).2) := by
  cases m with
  | zero => rfl
  | succ m =>
    simp only [chainSpec, nxt, advSpec, List.cons_append]

/-- The chain from the `after` state of a call, whose tree is the evaluated tree, in the form
of the canonical recursion (`stepC`, `stepH'`). -/
theorem after_tree (tape : Nat → State) (K : Bytes → State) (m : Nat) {n : Nat}
    (f : Reply → CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (hx : History) :
    chainSpec tape K m (St.after f j xs hs q hx (treeV tape K hx)) =
      ((eval K (postN tape hx (treeV tape K hx))).1 ++
        (chainSpec tape K m (St.fresh (f (stepC tape K hx).2.reply) (j + 1)
          (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
          (stepH' hx (stepC tape K hx)))).1,
       (chainSpec tape K m (St.fresh (f (stepC tape K hx).2.reply) (j + 1)
          (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
          (stepH' hx (stepC tape K hx)))).2) := by
  have hc := stepC_eq tape K hx
  have hh := histReply_gen hx (treeV tape K hx).1 (eval K (postN tape hx (treeV tape K hx))).1
    (eval K (postN tape hx (treeV tape K hx))).2
  rw [← hc] at hh
  have h2 : (stepC tape K hx).2 = (eval K (postN tape hx (treeV tape K hx))).2 := by rw [hc]
  rw [chainSpec_after, hh, h2]

theorem nxt_fresh_call (tape : Nat → State) (K : Bytes → State) {n : Nat}
    (f : Reply → CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    nxt tape K (St.fresh (.call f) j xs hs q h) =
      ((stepP tape K j).1, St.ready f j xs hs q (stepHx (stepP tape K j) h)) := rfl

theorem chainSpec_zero_gen (tape : Nat → State) (K : Bytes → State) (z : St) :
    chainSpec tape K 0 z = nxt tape K z := rfl

theorem chainSpec_succ_of (tape : Nat → State) (K : Bytes → State) (m : Nat) (z : St)
    (a : List (Bytes × State) × St) (hn : nxt tape K z = a) :
    chainSpec tape K (m + 1) z =
      (a.1 ++ ((eval K (Round176.HashTree.program (addrS tape a.2) TT)).1 ++
        (chainSpec tape K m (updS a.2
          (eval K (Round176.HashTree.program (addrS tape a.2) TT)))).1),
       (chainSpec tape K m (updS a.2
          (eval K (Round176.HashTree.program (addrS tape a.2) TT)))).2) := by
  subst hn; rfl

theorem addrS_ready (tape : Nat → State) {n : Nat} (f : Reply → CampN n) (j : Nat)
    (xs hs : List Public) (q : Nat) (hx : History) :
    addrS tape (St.ready f j xs hs q hx) =
      Round163Core.indexedAddress (saltsN tape hx) (baseN hx.replies.length) := rfl

theorem updS_ready {n : Nat} (f : Reply → CampN n) (j : Nat)
    (xs hs : List Public) (q : Nat) (hx : History) (l : List (Bytes × State) × State) :
    updS (St.ready f j xs hs q hx) l = St.after f j xs hs q hx l := rfl

theorem readySpec_call_zero (tape : Nat → State) (K : Bytes → State) {n : Nat}
    (f : Reply → CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    readySpec tape K 0 (.call f) j xs hs q h = St.ready f j xs hs q (stepHx (stepP tape K j) h) :=
  rfl

theorem treeV_eq (tape : Nat → State) (K : Bytes → State) (hx : History) :
    eval K (Round176.HashTree.program (Round163Core.indexedAddress
      (saltsN tape hx) (baseN hx.replies.length)) TT) = treeV tape K hx := rfl

/-- One stage of the chain from a fresh state at a call, for an arbitrary sampler result `P`
(the generic form: no tape is unfolded). -/
theorem chainSpec_fresh_call_succ_gen (tape : Nat → State) (K : Bytes → State) (m : Nat) {n : Nat}
    (f : Reply → CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (P : List (Bytes × State) × Public)
    (hP : nxt tape K (St.fresh (.call f) j xs hs q h) =
      (P.1, St.ready f j xs hs q (stepHx P h))) :
    chainSpec tape K (m + 1) (St.fresh (.call f) j xs hs q h) =
      (P.1 ++ ((treeV tape K (stepHx P h)).1 ++
        (chainSpec tape K m (St.after f j xs hs q (stepHx P h) (treeV tape K (stepHx P h)))).1),
       (chainSpec tape K m (St.after f j xs hs q (stepHx P h) (treeV tape K (stepHx P h)))).2) := by
  rw [chainSpec_succ_of tape K m _ _ hP]
  simp only [addrS_ready, updS_ready, treeV_eq]

theorem chainSpec_fresh_call_succ (tape : Nat → State) (K : Bytes → State) (m : Nat) {n : Nat}
    (f : Reply → CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    chainSpec tape K (m + 1) (St.fresh (.call f) j xs hs q h) =
      ((stepP tape K j).1 ++ ((treeV tape K (stepHx (stepP tape K j) h)).1 ++
        (chainSpec tape K m (St.after f j xs hs q (stepHx (stepP tape K j) h)
          (treeV tape K (stepHx (stepP tape K j) h)))).1),
       (chainSpec tape K m (St.after f j xs hs q (stepHx (stepP tape K j) h)
          (treeV tape K (stepHx (stepP tape K j) h)))).2) :=
  chainSpec_fresh_call_succ_gen tape K m f j xs hs q h (stepP tape K j)
    (nxt_fresh_call tape K f j xs hs q h)

theorem chainSpec_fresh_call_zero_gen (tape : Nat → State) (K : Bytes → State) {n : Nat}
    (f : Reply → CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (P : List (Bytes × State) × Public)
    (hP : nxt tape K (St.fresh (.call f) j xs hs q h) =
      (P.1, St.ready f j xs hs q (stepHx P h)))
    (hpre : preSpec tape K 0 (.call f) j h = P.1)
    (hrdy : readySpec tape K 0 (.call f) j xs hs q h = St.ready f j xs hs q (stepHx P h)) :
    chainSpec tape K 0 (St.fresh (.call f) j xs hs q h) =
      (preSpec tape K 0 (.call f) j h, readySpec tape K 0 (.call f) j xs hs q h) := by
  rw [chainSpec_zero_gen, hP, hpre, hrdy]

theorem chainSpec_fresh_call_zero (tape : Nat → State) (K : Bytes → State) {n : Nat}
    (f : Reply → CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    chainSpec tape K 0 (St.fresh (.call f) j xs hs q h) =
      (preSpec tape K 0 (.call f) j h, readySpec tape K 0 (.call f) j xs hs q h) :=
  chainSpec_fresh_call_zero_gen tape K f j xs hs q h (stepP tape K j)
    (nxt_fresh_call tape K f j xs hs q h) (preSpec_call_zero tape K f j h)
    (readySpec_call_zero tape K f j xs hs q h)

theorem append_regroup2 {α : Type} (S T P Pre C : List α) (h : C = T ++ P) :
    S ++ (T ++ (P ++ Pre)) = S ++ (C ++ Pre) := by
  subst h; simp only [List.append_assoc]

theorem chainSpec_fresh_call_succ_case (tape : Nat → State) (K : Bytes → State) {n : Nat}
    (f : Reply → CampN n)
    (ih : ∀ (r : Reply) (m j : Nat) (xs hs : List Public) (q : Nat) (h : History), m < n →
      chainSpec tape K m (St.fresh (f r) j xs hs q h) =
        (preSpec tape K m (f r) j h, readySpec tape K m (f r) j xs hs q h))
    (m j : Nat) (xs hs : List Public) (q : Nat) (h : History) (hm : m + 1 < n + 1) :
    chainSpec tape K (m + 1) (St.fresh (.call f) j xs hs q h) =
      (preSpec tape K (m + 1) (.call f) j h, readySpec tape K (m + 1) (.call f) j xs hs q h) := by
  have hm' : m < n := Nat.lt_of_succ_lt_succ hm
  have hF := after_tree tape K m f j xs hs q (stepHx (stepP tape K j) h)
  have hI := ih (stepC tape K (stepHx (stepP tape K j) h)).2.reply m (j + 1)
    (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
    (stepH' (stepHx (stepP tape K j) h) (stepC tape K (stepHx (stepP tape K j) h))) hm'
  have hC := congrArg Prod.fst (stepC_eq tape K (stepHx (stepP tape K j) h))
  rw [chainSpec_fresh_call_succ, hF, hI, preSpec_call_succ, readySpec_call_succ]
  exact Prod.ext (append_regroup2 _ _ _ _ _ hC) rfl

theorem chainSpec_fresh (tape : Nat → State) (K : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (m j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      m < n →
      chainSpec tape K m (St.fresh C j xs hs q h) =
        (preSpec tape K m C j h, readySpec tape K m C j xs hs q h) := by
  intro n C
  induction C with
  | submit P => intro m j xs hs q h hm; exact absurd hm (Nat.not_lt_zero _)
  | ask a f ih =>
    intro m j xs hs q h hm
    rw [chainSpec_ask, ih (K a) m j xs hs (q + 1) _ hm]
    rfl
  | call f ih =>
    intro m j xs hs q h hm
    cases m with
    | zero => exact chainSpec_fresh_call_zero tape K f j xs hs q h
    | succ m => exact chainSpec_fresh_call_succ_case tape K f ih m j xs hs q h hm

#print axioms preSpec_viewN
#print axioms chainSpec_after
#print axioms chainSpec_ask
#print axioms after_tree
#print axioms chainSpec_fresh

/-- The log of the chain through the stage program of stage `m + 1`, at the start state of
`genN_chain`, on the oracle `K`: the view before call `m`, then the sampler segment of call
`m`. -/
theorem chain_prefix_log (tape : Nat → State) (K : Bytes → State) {n : Nat} (C : CampN n)
    (m : Nat) (hm : m < n) :
    (eval K (chainPre TT (midY tape) (addrY tape) updY m
      (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []))).1 =
      (viewN tape K C m).1 ++ (stepP tape K m).1 := by
  have h := congrArg Prod.fst (chain_eval tape K m (St.fresh C 0 [] [] 0 Round168.Fixed.initial) [])
  simp only at h
  rw [h, chainSpec_fresh tape K C m 0 [] [] 0 _ hm]
  have := preSpec_viewN tape K C m 0 Round168.Fixed.initial hm
  simp only [Nat.zero_add] at this
  rw [← this]
  rfl

#print axioms chain_prefix_log
end AspisRR.Round205
end
