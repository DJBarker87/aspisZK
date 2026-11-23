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

def preSpec (tape : Nat → State) (K : Bytes → State) :
    (m : Nat) → {n : Nat} → CampN n → Nat → History → List (Bytes × State)
  | _, _, .submit _, _, _ => []
  | m, _, .ask a f, k, h =>
      (a, K a) :: preSpec tape K m (f (K a)) k
        ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩
  | 0, _, .call _, k, _ => (stepP tape K k).1
  | m + 1, _, .call f, k, h =>
      (stepP tape K k).1 ++ ((stepC tape K (stepHx (stepP tape K k) h)).1 ++
        preSpec tape K m (f (stepC tape K (stepHx (stepP tape K k) h)).2.reply) (k + 1)
          (stepH' (stepHx (stepP tape K k) h) (stepC tape K (stepHx (stepP tape K k) h))))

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

theorem preSpec_viewN (tape : Nat → State) (K : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (m k : Nat) (h : History), m < n →
      (before m (canonBlocks tape K k C h)).flatMap Blk.log ++ (stepP tape K (k + m)).1 =
        preSpec tape K m C k h := by
  intro n C
  induction C with
  | submit P => intro m k h hm; exact absurd hm (Nat.not_lt_zero _)
  | ask a f ih =>
    intro m k h hm
    simp only [canonBlocks, before, List.flatMap_cons, Blk.log, preSpec, List.nil_append,
      List.cons_append]
    rw [ih (K a) m k _ hm]
  | call f ih =>
    intro m k h hm
    cases m with
    | zero =>
      simp only [canonBlocks, before, List.flatMap_nil, List.nil_append, preSpec, Nat.add_zero]
    | succ m =>
      have hm' : m < _ := Nat.lt_of_succ_lt_succ hm
      simp only [canonBlocks, before, List.flatMap_cons, Blk.log, preSpec, List.append_assoc]
      have e : k + (m + 1) = (k + 1) + m := by omega
      rw [e, ← ih _ m (k + 1) _ hm']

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
    | zero => rfl
    | succ m =>
      have hm' : m < _ := Nat.lt_of_succ_lt_succ hm
      have h1 : ∀ hx : History, (stepC tape K hx).1 =
          (treeV tape K hx).1 ++ (eval K (postN tape hx (treeV tape K hx))).1 := by
        intro hx; rw [stepC_eq]
      simp only [chainSpec, nxt, advSpec, updS, addrS, preSpec, readySpec]
      have tv : eval K (Round176.HashTree.program (Round163Core.indexedAddress
          (saltsN tape (stepHx (stepP tape K j) h))
          (baseN (stepHx (stepP tape K j) h).replies.length)) TT) =
          treeV tape K (stepHx (stepP tape K j) h) := rfl
      rw [tv, after_tree, ih _ m (j + 1) _ _ q _ hm', h1]
      simp only [List.append_assoc]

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
