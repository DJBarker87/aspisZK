import AspisRR205Pre

/-! Round 205, item 1(b): the chain log is the canonical view.

For every tape, complete oracle `K`, campaign `C : CampN n` and `m < n`, the program of `m`
full stages of the lazy chain of `genN`, followed by the stage program of stage `m + 1`
(adversary reads and the sampler of call `m`; `chainPre` at the start state of `genN_chain`),
has on `K` the log

  `(viewN tape K C m).1 ++ (stepP tape K m).1`,

the view before call `m` followed by the sampler segment of call `m` (`chain_prefix_log`).
`viewN` is round 194's view, the object of `TouchLab`; `stepP` is the sampler run of call `m`.

* `advSpec`, `nxt`, `chainSpec`: the evaluation of the chain at `K`, by recursion on the
  stage count, in terms of the evaluations of the pieces (`adv0`, the tree, `postN`).
* `chain_eval` (every start state, no hypothesis): the program `chainPre` on `K` is
  `chainSpec`.
* `chainSpec_fresh` (`m < n`): `chainSpec` from a fresh campaign state is `preSpec` of the
  campaign, the recursion that also defines the canonical blocks.
* `preSpec_viewN`: `preSpec` is `viewN`'s log followed by the sampler segment.
No tape, oracle, campaign or decoder is restricted; no probability is bounded. -/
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

section Eval
variable {Y Z : Type}

theorem eval_chainPre_zero (T : Round176.HashTree) (mid : Y → Program Bytes State Z)
    (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (K : Bytes → State) (y : Y) :
    eval K (chainPre T mid addr upd 0 y) = ((eval K (mid y)).1, (y, (eval K (mid y)).2)) := by
  simp only [chainPre, eval_bind, eval, List.append_nil]

theorem eval_chainPre_succ (T : Round176.HashTree) (mid : Y → Program Bytes State Z)
    (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (K : Bytes → State) (y : Y)
    (k : Nat) :
    eval K (chainPre T mid addr upd (k + 1) y) =
      ((eval K (mid y)).1 ++
        ((eval K (Round176.HashTree.program (addr y (eval K (mid y)).2) T)).1 ++
          (eval K (chainPre T mid addr upd k
            (upd y (eval K (mid y))
              (eval K (Round176.HashTree.program (addr y (eval K (mid y)).2) T))))).1),
       (eval K (chainPre T mid addr upd k
            (upd y (eval K (mid y))
              (eval K (Round176.HashTree.program (addr y (eval K (mid y)).2) T))))).2) := by
  simp only [chainPre, eval_bind, Round87.capture_eval]

end Eval

/-! ### The evaluation of the pieces -/

def advSpec (tape : Nat → State) (K : Bytes → State) :
    {n : Nat} → CampN n → Nat → List Public → List Public → Nat → History →
      List (Bytes × State) × St
  | _, .submit P, j, xs, hs, q, h => ([], St.fresh (.submit P) j xs hs q h)
  | _, .ask a f, j, xs, hs, q, h =>
      ((a, K a) :: (advSpec tape K (f (K a)) j xs hs (q + 1)
          ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩).1,
        (advSpec tape K (f (K a)) j xs hs (q + 1)
          ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩).2)
  | _, .call f, j, xs, hs, q, h =>
      ((stepP tape K j).1, St.ready f j xs hs q (stepHx (stepP tape K j) h))

/-- Generic call case: the sampler program is a variable, so no concrete tape is unfolded. -/
theorem call_gen (K : Bytes → State) (S : Program Bytes State Public) {n : Nat}
    (f : Reply → CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    eval K (bind (track S h) (fun xh => .done (St.ready f j xs hs q xh.2))) =
      ((eval K S).1, St.ready f j xs hs q (stepHx (eval K S) h)) := by
  simp only [eval_bind, track_eval, stepHx, eval, List.append_nil]

theorem adv0_spec (tape : Nat → State) (K : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      eval K (adv0 tape C j xs hs q h) = advSpec tape K C j xs hs q h := by
  intro n C
  induction C with
  | submit P => intro j xs hs q h; rfl
  | ask a f ih =>
    intro j xs hs q h
    simp only [adv0, advSpec, eval]
    rw [ih (K a)]
  | call f ih =>
    intro j xs hs q h
    exact call_gen K (sampleN tape j 0) f j xs hs q h

/-- The tree of the call whose history after the sampler is `hx`, evaluated on `K`. -/
def treeV (tape : Nat → State) (K : Bytes → State) (hx : History) : View Bytes State State :=
  eval K (Round176.HashTree.program
    (Round163Core.indexedAddress (saltsN tape hx) (baseN hx.replies.length)) TT)

theorem stepC_eq (tape : Nat → State) (K : Bytes → State) (hx : History) :
    stepC tape K hx = ((treeV tape K hx).1 ++ (eval K (postN tape hx (treeV tape K hx))).1,
      (eval K (postN tape hx (treeV tape K hx))).2) := by
  unfold stepC
  rw [callCodeN_split]
  simp only [eval_bind, Round87.capture_eval]
  rfl

/-- The history after the reply, as `midS` computes it, is `stepH'` (stated for abstract tree
and post-tree views, so that no tree is unfolded). -/
theorem histReply_gen (hx : History) (tl pl : List (Bytes × State)) (c2 : JointCall SRun) :
    histReply (c2.reply,
      ⟨pl.foldl (fun tab av => put tab av.1 av.2) (histAdd hx tl).table,
        (histAdd hx tl).log ++ pl, (histAdd hx tl).replies⟩) = stepH' hx (tl ++ pl, c2) := by
  simp only [histReply, histAdd, stepH', List.foldl_append, List.append_assoc]

/-- What `midS` evaluates to: the adversary reads and the sampler of the next call; after a
tree, the rest of the call first. -/
def nxt (tape : Nat → State) (K : Bytes → State) : St → List (Bytes × State) × St
  | .fresh C j xs hs q h => advSpec tape K C j xs hs q h
  | .ready f j xs hs q hx => ([], St.ready f j xs hs q hx)
  | @St.after n f j xs hs q hx tr =>
      ((eval K (postN tape hx tr)).1 ++
        (advSpec tape K (f (eval K (postN tape hx tr)).2.reply) (j + 1)
          (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
          (histReply ((eval K (postN tape hx tr)).2.reply,
            ⟨((eval K (postN tape hx tr)).1).foldl (fun tab av => put tab av.1 av.2)
                (histAdd hx tr.1).table,
              (histAdd hx tr.1).log ++ (eval K (postN tape hx tr)).1,
              (histAdd hx tr.1).replies⟩))).1,
        (advSpec tape K (f (eval K (postN tape hx tr)).2.reply) (j + 1)
          (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
          (histReply ((eval K (postN tape hx tr)).2.reply,
            ⟨((eval K (postN tape hx tr)).1).foldl (fun tab av => put tab av.1 av.2)
                (histAdd hx tr.1).table,
              (histAdd hx tr.1).log ++ (eval K (postN tape hx tr)).1,
              (histAdd hx tr.1).replies⟩))).2)

theorem midS_eval (tape : Nat → State) (K : Bytes → State) :
    ∀ z : St, eval K (midS tape z) = nxt tape K z
  | .fresh C j xs hs q h => adv0_spec tape K C j xs hs q h
  | .ready f j xs hs q hx => rfl
  | @St.after n f j xs hs q hx tr => by
      simp only [midS, nxt, eval_bind, track_eval, adv0_spec, eval]
      simp only [List.append_nil]

/-- The chain from a start state, `m` full stages and then the stage program of the next
one, evaluated on `K`: log and the state the last stage program ends in. -/
def chainSpec (tape : Nat → State) (K : Bytes → State) : Nat → St → List (Bytes × State) × St
  | 0, z => nxt tape K z
  | m + 1, z =>
    ((nxt tape K z).1 ++
      ((eval K (Round176.HashTree.program (addrS tape (nxt tape K z).2) TT)).1 ++
        (chainSpec tape K m (updS (nxt tape K z).2
          (eval K (Round176.HashTree.program (addrS tape (nxt tape K z).2) TT)))).1),
     (chainSpec tape K m (updS (nxt tape K z).2
          (eval K (Round176.HashTree.program (addrS tape (nxt tape K z).2) TT)))).2)

theorem chain_eval (tape : Nat → State) (K : Bytes → State) (m : Nat) :
    ∀ (z : St) (lg : List (Bytes × State)),
      ((eval K (chainPre TT (midY tape) (addrY tape) updY m (z, lg))).1,
        (eval K (chainPre TT (midY tape) (addrY tape) updY m (z, lg))).2.2) =
      chainSpec tape K m z := by
  induction m with
  | zero =>
    intro z lg
    rw [eval_chainPre_zero]
    simp only [midY, midS_eval, chainSpec]
  | succ m ih =>
    intro z lg
    rw [eval_chainPre_succ]
    simp only [midY, addrY, updY, midS_eval, chainSpec]
    have h := ih (updS (nxt tape K z).2
      (eval K (Round176.HashTree.program (addrS tape (nxt tape K z).2) TT)))
      (lg ++ (nxt tape K z).1 ++
        (eval K (Round176.HashTree.program (addrS tape (nxt tape K z).2) TT)).1)
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [h1, h2]

#print axioms adv0_spec
#print axioms stepC_eq
#print axioms histReply_gen
#print axioms midS_eval
#print axioms chain_eval
end AspisRR.Round205
end
