import AspisRR338Blocks
import AspisRR196_195Reduce

/-! Round 339 (L1), part 1: a commit leaf of an actual honest call has the address
`LA (salt)` of the call's own salt at the leaf position. Generic in the node
grammar, the tape and the history; no layout of the payment statement enters. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round339
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round320 AspisRR.Round321 AspisRR.Round50
attribute [local instance] Classical.propDecidable

theorem leaves_address (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (K : Bytes → State) (root : State) :
    ∀ (n i off j : Nat) (l : Leaf),
      (j,l) ∈ ((indexedBuild node σ) base K root n i off).leaves →
      l.address = Round196.LA (σ base l.position) := by
  intro n
  induction n with
  | zero =>
    intro i off j l mem
    simp only [indexedBuild, TreeBuild.leaves, List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨_, rfl⟩ := mem
    exact (indexed_leaf_address σ base i _ _).trans (Round196.indexedAddress_LA σ base i)
  | succ n ih =>
    intro i off j l mem
    simp only [indexedBuild, TreeBuild.leaves, List.mem_append] at mem
    rcases mem with h | h
    · exact ih _ _ _ _ h
    · exact ih _ _ _ _ h

theorem joint_commit_address (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (n : Nat) (K : Bytes → State) (x : Public)
    (j : Nat) (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : ((jointRun node σ) base n K x).eventAt j = some (.commit t l v p c o)) :
    l.address = Round196.LA (σ base l.position) := by
  have h1 : ((indexedRun node σ) base K n).eventAt j = some (.commit t l v p c o) := by
    unfold jointRun at hit
    exact (Round87.extended_structure _ _ j _ (by intro a h; cases h)).mp hit
  rcases indexed_run_lookup node σ base K n j _ h1 with own | ⟨_, bad⟩
  · simp only [IndexedReceipt] at own
    obtain ⟨_, _, _, mem⟩ := own
    exact leaves_address node σ base K _ n 0 0 _ l mem
  · cases bad

theorem published_commit_address (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (n : Nat) (seed : Fin 1) (x : Public) (hx : History) (K : Bytes → State)
    (j : Nat) (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : (eval K (publishedCodeAt node σ base n seed x hx)).2.privateRun.eventAt j =
      some (.commit t l v p c o)) :
    l.address = Round196.LA (σ base l.position) := by
  rw [published_eval] at hit
  by_cases pub : Round84.SourcePublic x
  · simp only [codeAt, jointCode, if_pos pub, joint_eval, Round163Core.publish,
      Round320.replay] at hit
    have hit' : ((jointRun node σ) base n K x).eventAt j = some (.commit t l v p c o) := hit
    exact joint_commit_address node σ base n K x j t l v p c o hit'
  · simp only [codeAt, jointCode, if_neg pub, eval, Round320.replay, Round163Core.publish,
      SRun.eventAt] at hit
    simp at hit

theorem call_commit_address (node : NodeAddress) (tape : Nat → State) (seed : Fin 1)
    (x : Public) (hx : History) (K : Bytes → State)
    (j : Nat) (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : (eval K (callCodeN node tape seed x hx)).2.privateRun.eventAt j =
      some (.commit t l v p c o)) :
    l.address = Round196.LA
      (Round196.saltsN tape hx (Round196.baseN hx.replies.length) l.position) :=
  published_commit_address node (Round196.saltsN tape hx) (Round196.baseN hx.replies.length)
    18 seed x hx K j t l v p c o hit

#print axioms leaves_address
#print axioms joint_commit_address
#print axioms published_commit_address
#print axioms call_commit_address
end AspisRR.Round339
end
