import AspisRR322Ownership

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round322
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round226 AspisRR.Round318 AspisRR.Round320 AspisRR.Round321
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

open Round163Core (explicitOpenings openings_eq explicit_append)
theorem indexed_no_openings (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    (explicitOpenings σ) ((indexedEvents node σ) base K root n i off) = [] := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih =>
    simp only [indexedEvents,(explicit_append σ),ih]
    rfl

theorem query_no_openings (node : NodeAddress) (σ : Leaf → Nat → State) (x : Public) (log : List (Bytes × State)) :
    (explicitOpenings σ) ((log.map (Round320.queryEvent node x)).map SEvent.ordinary) = [] := by
  induction log with
  | nil => rfl
  | cons av log ih => simpa only [List.map_cons,explicitOpenings,Round320.queryEvent,List.filterMap_cons] using ih

theorem joint_openings (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    Round71.openings ((jointRun node σ) base n K x) =
      [(indexedLeaf σ) base 0 (K ((indexedAddress σ) base 0)) ((indexedValue node σ) base K n 0),
       (indexedLeaf σ) base 1 (K ((indexedAddress σ) base 1)) ((indexedValue node σ) base K n 0)] := by
  rw [(openings_eq σ)]
  simp only [jointRun,Round87.extend,indexedRun,List.map_append,
    (explicit_append σ),(indexed_no_openings node σ),(query_no_openings node σ)]
  rfl


/-- Result updates preserve the data-only opening inventory. -/
theorem openings_result (r : SRun) (result : Reply) :
    Round71.openings {r with result := result} = Round71.openings r := rfl

/-- A symbolic-height budget proof avoids reducing a concrete tree. -/
theorem codeAt_openingBudget (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (n : Nat) (seed : Fin 1) (x : Public) (h : History) (H : Bytes → State) :
    Round71.OpeningBudget (eval H (codeAt node σ base n seed x h)).2.privateRun := by
  by_cases pub : Round84.SourcePublic x
  · simp only [codeAt,jointCode,if_pos pub,joint_eval,Round320.replay]
    change (Round71.openings (jointRun node σ base n H x)).length ≤ 22*3
    rw [joint_openings]
    change 2 ≤ 22*3
    omega
  · simp [codeAt,jointCode,pub,eval,Round71.OpeningBudget,Round71.openings,
      Round320.replay,SRun.erase]

theorem publishedAt_openingBudget (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (n : Nat) (seed : Fin 1) (x : Public) (h : History) (H : Bytes → State) :
    Round71.OpeningBudget (eval H (publishedCodeAt node σ base n seed x h)).2.privateRun := by
  simp only [published_eval,Round163Core.publish,Round71.OpeningBudget,openings_result]
  exact codeAt_openingBudget node σ base n seed x h H

theorem callN_sourceBudget (node : NodeAddress) (tape : Nat → State) :
    Round71.SourceOpeningBudget (callCodeN node tape) := by
  intro seed x h H
  exact publishedAt_openingBudget node (Round196.saltsN tape h)
    (Round196.baseN h.replies.length) 18 seed x h (complete h.table H)

#print axioms indexed_no_openings
#print axioms query_no_openings
#print axioms joint_openings
#print axioms openings_result
#print axioms codeAt_openingBudget
#print axioms publishedAt_openingBudget
#print axioms callN_sourceBudget
end AspisRR.Round322
end
