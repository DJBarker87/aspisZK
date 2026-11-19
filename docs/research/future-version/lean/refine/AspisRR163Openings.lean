import AspisRR163Law

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open Round89 (cellCount)
attribute [local instance] Classical.propDecidable

def explicitOpenings (σ : Leaf → Nat → State) (es : List SEvent) : List Leaf :=
  es.filterMap fun e => match e with | .ordinary (.opening l) => some l | _ => none

theorem openings_eq (σ : Leaf → Nat → State) (r : SRun) : Round71.openings r = (explicitOpenings σ) r.events := by
  cases r with
  | mk coins es result =>
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases e with
      | ordinary e => cases e <;>
          simpa [Round71.openings,SRun.erase,SEvent.erase,(explicitOpenings σ)] using ih
      | commit t l v p c o =>
          simpa [Round71.openings,SRun.erase,SEvent.erase,(explicitOpenings σ)] using ih
      | buildNode id t n i le re a b v p c o =>
          simpa [Round71.openings,SRun.erase,SEvent.erase,(explicitOpenings σ)] using ih
      | treeBuilt id t n e root =>
          simpa [Round71.openings,SRun.erase,SEvent.erase,(explicitOpenings σ)] using ih

theorem explicit_append (σ : Leaf → Nat → State) (es fs : List SEvent) :
    (explicitOpenings σ) (es ++ fs) = (explicitOpenings σ) es ++ (explicitOpenings σ) fs := by
  exact List.filterMap_append

theorem indexed_no_openings (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    (explicitOpenings σ) ((indexedEvents σ) base K root n i off) = [] := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih =>
    simp only [(indexedEvents σ),(explicit_append σ),ih]
    rfl

theorem query_no_openings (σ : Leaf → Nat → State) (x : Public) (log : List (Bytes × State)) :
    (explicitOpenings σ) ((log.map (Round87.queryEvent x)).map SEvent.ordinary) = [] := by
  induction log with
  | nil => rfl
  | cons av log ih => simpa only [List.map_cons,(explicitOpenings σ),Round87.queryEvent,List.filterMap_cons] using ih

theorem joint_openings (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    Round71.openings ((jointRun σ) base n K x) =
      [(indexedLeaf σ) base 0 (K ((indexedAddress σ) base 0)) ((indexedValue σ) base K n 0),
       (indexedLeaf σ) base 1 (K ((indexedAddress σ) base 1)) ((indexedValue σ) base K n 0)] := by
  rw [(openings_eq σ)]
  simp only [(jointRun σ),Round87.extend,(indexedRun σ),List.map_append,
    (explicit_append σ),(indexed_no_openings σ),(query_no_openings σ)]
  rfl

theorem sourceBudget (σ : Leaf → Nat → State) (base : Leaf) : Round71.SourceOpeningBudget ((code σ) base) := by
  intro seed x h H
  by_cases pub : Round84.SourcePublic x
  · change Round71.OpeningBudget (eval (complete h.table H) ((codeAt σ) base 18 seed x h)).2.privateRun
    simp only [(codeAt σ),(jointCode σ),if_pos pub,(joint_eval σ)]
    change (Round71.openings ((jointRun σ) base 18 (complete h.table H) x)).length ≤ 22*3
    rw [(joint_openings σ)]
    change 2 ≤ 22*3
    omega
  · simp [(code σ),(codeAt σ),(jointCode σ),pub,eval,Round71.OpeningBudget,Round71.openings,
      Round47.replay,SRun.erase]

theorem classified (σ : Leaf → Nat → State) (base : Leaf) : Round89.HonestRunsClassified ((code σ) base) := by
  have old := (joint_satisfier σ) base 18 rfl
  exact ⟨⟨⟨⟨fun seed => old.1.1.1.1 (),fun seed => old.1.1.1.2 ()⟩,
    fun seed => old.1.1.2 ()⟩,fun seed => old.1.2 ()⟩,fun seed => old.2 ()⟩

#print axioms openings_eq
#print axioms explicit_append
#print axioms indexed_no_openings
#print axioms query_no_openings
#print axioms joint_openings
#print axioms sourceBudget
#print axioms classified
end AspisRR.Round163Core
end
