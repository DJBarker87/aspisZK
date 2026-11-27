import AspisRR155ReplayLaw

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round155
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

def explicitOpenings (es : List SEvent) : List Leaf :=
  es.filterMap fun e => match e with | .ordinary (.opening l) => some l | _ => none

theorem openings_eq (r : SRun) : Round71.openings r = explicitOpenings r.events := by
  cases r with
  | mk coins es result =>
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases e with
      | ordinary e => cases e <;>
          simpa [Round71.openings,SRun.erase,SEvent.erase,explicitOpenings] using ih
      | commit t l v p c o =>
          simpa [Round71.openings,SRun.erase,SEvent.erase,explicitOpenings] using ih
      | buildNode id t n i le re a b v p c o =>
          simpa [Round71.openings,SRun.erase,SEvent.erase,explicitOpenings] using ih
      | treeBuilt id t n e root =>
          simpa [Round71.openings,SRun.erase,SEvent.erase,explicitOpenings] using ih

theorem explicit_append (es fs : List SEvent) :
    explicitOpenings (es ++ fs) = explicitOpenings es ++ explicitOpenings fs := by
  exact List.filterMap_append

theorem uniform_no_openings (base : Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    explicitOpenings (Round89.uniformEvents base K root n i off) = [] := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih =>
    simp only [Round89.uniformEvents,explicit_append,ih]
    rfl

theorem query_no_openings (x : Public) (log : List (Bytes × State)) :
    explicitOpenings ((log.map (Round87.queryEvent x)).map SEvent.ordinary) = [] := by
  induction log with
  | nil => rfl
  | cons av log ih => simpa only [List.map_cons,explicitOpenings,Round87.queryEvent,List.filterMap_cons] using ih

theorem joint_openings (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    Round71.openings (Round89.jointRun base n K x) =
      [Round89.uniformLeaf base 0 (K (Round89.uniformAddress base)) (Round89.uniformValue base K n),
       Round89.uniformLeaf base 1 (K (Round89.uniformAddress base)) (Round89.uniformValue base K n)] := by
  rw [openings_eq]
  simp only [Round89.jointRun,Round87.extend,Round89.uniformRun,List.map_append,
    explicit_append,uniform_no_openings,query_no_openings]
  rfl

theorem sourceBudget (base : Leaf) : Round71.SourceOpeningBudget (code base) := by
  intro seed x h H
  by_cases pub : Round84.SourcePublic x
  · change Round71.OpeningBudget (eval (complete h.table H) (codeAt base 18 seed x h)).2.privateRun
    simp only [codeAt,Round89.jointCode,if_pos pub,Round89.joint_eval]
    change (Round71.openings (Round89.jointRun base 18 (complete h.table H) x)).length ≤ 22*3
    rw [joint_openings]
    change 2 ≤ 22*3
    omega
  · simp [code,codeAt,Round89.jointCode,pub,eval,Round71.OpeningBudget,Round71.openings,
      Round47.replay,SRun.erase]

theorem classified (base : Leaf) : Round89.HonestRunsClassified (code base) := by
  have old := Round89.joint_satisfier base 18 rfl
  exact ⟨⟨⟨⟨fun seed => old.1.1.1.1 (),fun seed => old.1.1.1.2 ()⟩,
    fun seed => old.1.1.2 ()⟩,fun seed => old.1.2 ()⟩,fun seed => old.2 ()⟩

#print axioms openings_eq
#print axioms explicit_append
#print axioms uniform_no_openings
#print axioms query_no_openings
#print axioms joint_openings
#print axioms sourceBudget
#print axioms classified
end AspisRR.Round155
end
