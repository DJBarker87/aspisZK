import AspisRR95InstancePerCall

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round95
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round84

/-- ONE code and the WHOLE conjunction, universally over histories and
oracles, including planted cache hits, on the actual one-call inventory.
Repeated uses of the constant-base code are not asserted wallet-conformant. -/
theorem joint_satisfier (base : Leaf) (height : Nat) (production : height = 18)
    (x : Public) (h : History) (H : Bytes → State) :
    HonestRunsClassified (Round89.jointCode base height)
      [⟨x,h,(eval (complete h.table H) (Round89.jointCode base height () x h)).2,[]⟩] :=
  ⟨Round89.joint_satisfier base height production,singleton_satisfier _⟩

/-- Universal conjunction together with the SAME production-height positive
witness: real build, structured saves, transcript, two openings, exact replay,
label unequal to root, off Coll. No per-clause choice of code or oracle. -/
theorem joint_real_build (base : Leaf) (x : Public) (pub : SourcePublic x) (iv : State) :
    (∀ (y : Public) (h : History) (H : Bytes → State),
      HonestRunsClassified (Round89.jointCode base 18)
        [⟨y,h,(eval (complete h.table H) (Round89.jointCode base 18 () y h)).2,[]⟩]) ∧
    Round89.JointWitness base 18 x iv :=
  ⟨fun y h H => joint_satisfier base 18 rfl y h H,Round89.source_height_joint base x pub iv⟩

#print axioms joint_satisfier
#print axioms joint_real_build
end AspisRR.Round95
end
