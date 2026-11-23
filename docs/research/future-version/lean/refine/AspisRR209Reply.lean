import AspisRR209Post

/-! Round 209, item 1 (second part): `post_eval_tr`.

For the log and root of an evaluation `K0` of the honest tree of a call, the code that
follows the tree (round 201's `postN`), projected to the published reply, has on every
oracle the same log and reply as `postR` run from the root and the history after the tree.
The tree log enters `postN` only through `Round163Core.jointFinish`'s replay oracle, and the
published reply reads the root of the rebuilt tree, which is the root of the evaluation
(`rootOf_finish`, using `indexed_recover` and `extended_structure`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round209
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197 AspisRR.Round198
open AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203 AspisRR.Round207
attribute [local instance] Classical.propDecidable

/-- Round 201's `postN` with the height of the tree as a parameter. -/
def postG (n : Nat) (tape : Nat → State) (hx : History) (tr : List (Bytes × State) × State) :
    Program Bytes State (JointCall SRun) :=
  bind (Round87.capture (Round77.buildProgram Round155.fixedPublic tr.2 Round87.payload 71))
      fun chain => bind (.ask (Fixed.challengeInput chain.2) fun v =>
        .ask (Round163Core.indexedAddress (saltsN tape hx) (baseN hx.replies.length) 0) fun u =>
        .ask (Round163Core.indexedAddress (saltsN tape hx) (baseN hx.replies.length) 1) fun w =>
          .done (Round163Core.jointFinish (saltsN tape hx) (baseN hx.replies.length) n
            Round155.fixedPublic hx tr.1 chain.1 chain.2 v u w))
    (fun c => .done (Round163Core.publish (saltsN tape hx) n Round155.fixedPublic c))

theorem postN_eq_postG (tape : Nat → State) (hx : History) (tr : List (Bytes × State) × State) :
    postN tape hx tr = postG 18 tape hx tr := rfl

theorem rootOf_finish (n : Nat) (σ : Leaf → Nat → State) (b : Leaf) (K0 : Bytes → State) (x : Public)
    (h : History) (chain : List (Bytes × State)) (s v u w : State) :
    (Round163Core.rootOf σ) n
      (Round163Core.jointFinish σ b n x h (Round163Core.indexedLog σ b K0 n 0) chain s v u w).privateRun =
      Round163Core.indexedValue σ b K0 n 0 := by
  have agree := Round89.replayOracle_eq K0 (Round163Core.indexedLog σ b K0 n 0)
    (Round163Core.indexed_log_consistent σ b K0 n 0)
  have recov := Round163Core.indexed_recover σ b K0
    (Round89.replayOracle (Round163Core.indexedLog σ b K0 n 0)) n 0 agree
  have marker := (Round87.extended_structure
    (Round163Core.indexedRun σ b (Round89.replayOracle (Round163Core.indexedLog σ b K0 n 0)) n)
    ((chain.map (Round87.queryEvent x) ++
      [Round87.queryEvent x (Fixed.challengeInput s, v),
       .opening (Round163Core.indexedLeaf σ b 0 u
         (Round163Core.indexedValue σ b (Round89.replayOracle (Round163Core.indexedLog σ b K0 n 0)) n 0)),
       .opening (Round163Core.indexedLeaf σ b 1 w
         (Round163Core.indexedValue σ b (Round89.replayOracle (Round163Core.indexedLog σ b K0 n 0)) n 0))]))
    (Round89.cellCount n) _ (by intro a eq; cases eq)).mpr
    (Round163Core.indexed_marker σ b _ n)
  unfold Round163Core.rootOf
  simp only [Round163Core.jointFinish, Round47.replay]
  rw [marker]
  exact recov.1

theorem postG_reply (n : Nat) (tape : Nat → State) (hx : History) (K0 K : Bytes → State) :
    eval K (bind (postG n tape hx
        (Round163Core.indexedLog (saltsN tape hx) (baseN hx.replies.length) K0 n 0,
         Round163Core.indexedValue (saltsN tape hx) (baseN hx.replies.length) K0 n 0))
      (fun r => Program.done r.reply)) =
    eval K (postR tape hx (Round163Core.indexedValue (saltsN tape hx) (baseN hx.replies.length) K0 n 0)) := by
  simp only [postG, postR, AspisV8R19.OracleProgramOps.bind, eval_bind, Round87.capture_eval,
    Round77.build_eval, eval]
  refine Prod.ext (by simp only [List.append_nil]) ?_
  simp only [Round163Core.publish]
  rw [rootOf_finish n]

theorem postR_hist (tape : Nat → State) (hx : History) (L : List (Bytes × State))
    (hL : ∀ e ∈ L, e.1.length ≠ 138) (root : State) :
    postR tape (histAdd hx L) root = postR tape hx root := by
  simp only [postR, saltsN_histAdd tape hx L hL, histAdd_replies]

/-- The reply program after the tree, from the root and the history after the tree. -/
theorem post_eval_tr (n : Nat) (tape : Nat → State) (hx : History) (K0 K : Bytes → State)
    (tr : List (Bytes × State) × State)
    (htr : tr = (Round163Core.indexedLog (saltsN tape hx) (baseN hx.replies.length) K0 n 0,
      Round163Core.indexedValue (saltsN tape hx) (baseN hx.replies.length) K0 n 0)) :
    eval K (bind (postG n tape hx tr) (fun r => Program.done r.reply)) =
      eval K (postR tape (histAdd hx tr.1) tr.2) := by
  subst htr
  rw [postR_hist tape hx _ (fun e he => by
    rcases indexedLog_length _ _ K0 n 0 e he with h | h <;> rw [h] <;> norm_num)]
  exact postG_reply n tape hx K0 K

#print axioms rootOf_finish
#print axioms postG_reply
#print axioms post_eval_tr
end AspisRR.Round209
end
