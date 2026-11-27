import CausalCode

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge
open AspisRR.Round84

/-- An explicit decidable test involving public bytes alone. -/
def sourcePublicCheck (x : Public) : Bool := decide
  (x.pubBytes.length % 4 = 0 ∧
    ((x.pubBytes.head?.getD 0).val = 0 ∨ (x.pubBytes.head?.getD 0).val = 1))

theorem sourcePublicCheck_iff (x : Public) : sourcePublicCheck x = true ↔ SourcePublic x := by
  simp [sourcePublicCheck,SourcePublic]

def rejectedCall (h : History) : JointCall SRun :=
  { reply := none, table := h.table, log := [], programmed := [], conflict := false,
    privateRun := ⟨[],[],none⟩ }

def honestCodeGuarded {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) : Program Bytes State (JointCall SRun) :=
  if sourcePublicCheck x then honestCode data seed x h else .done (rejectedCall h)

theorem guarded_fail_done {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (fail : ¬ SourcePublic x) :
    honestCodeGuarded data seed x h = .done (rejectedCall h) := by
  have hf : sourcePublicCheck x ≠ true := fun ht => fail ((sourcePublicCheck_iff x).mp ht)
  simp [honestCodeGuarded,hf]

theorem guarded_pass {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (pass : SourcePublic x) :
    honestCodeGuarded data seed x h = honestCode data seed x h := by
  simp [honestCodeGuarded,(sourcePublicCheck_iff x).mpr pass]

/-- No ask, no read trace, no private events, no accepted reply. -/
theorem guarded_fail_eval {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (fail : ¬ SourcePublic x) :
    eval H (honestCodeGuarded data seed x h) = ([],rejectedCall h) := by
  rw [guarded_fail_done data seed x h fail]
  rfl

theorem rejected_bodies (x : Public) (h : History) :
    AspisRR.Round49.WellFormedCommit x h (rejectedCall h).privateRun ∧
    AspisRR.Round50.WellFormedTree x h (rejectedCall h).privateRun ∧
    AspisRR.Round86.CompletedRootsBody x h (rejectedCall h).privateRun ∧
    AspisRR.Round68.RunSavesStructured (rejectedCall h).privateRun ∧
    AspisRR.Round89.SourceHeights (rejectedCall h).privateRun := by
  simp [rejectedCall,AspisRR.Round49.WellFormedCommit,AspisRR.Round50.WellFormedTree,
    AspisRR.Round49.Saved,AspisRR.Round86.CompletedRootsBody,AspisRR.Round54.BuiltRoot,
    AspisRR.Round68.RunSavesStructured,AspisRR.Round89.SourceHeights,SRun.eventAt]

#print axioms guarded_fail_done
#print axioms guarded_pass
#print axioms guarded_fail_eval
#print axioms rejected_bodies
end PVSim.Causal
end
