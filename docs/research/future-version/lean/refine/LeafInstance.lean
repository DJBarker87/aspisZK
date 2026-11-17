import AspisRR23Targets

/- Authored model mathematics. Imports are pinned by ../INPUTS.json.
   Client source: ea976ef67b6, state_only_private_merkle.rs:40-46.
   Leaf 10 and node 12 are hexadecimal bytes. -/
set_option autoImplicit false
noncomputable section
namespace PVSim.Round23
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR (Public Witness Reply History Law CallRecord IsLaw probability)
open AspisRR.Fixed (saltedLeafAddress challengeAddress leaf_not_challenge)
open AspisRR.ReadScope
open AspisRR.Repaired

structure Leaf where
  instanceId : CommitmentId
  root : State
  position : Nat
  tag : Fin 256
  payload : Bytes
  salt : State
  label : State

def Leaf.address (l : Leaf) : Bytes := saltedLeafAddress l.tag l.payload l.salt

theorem leaf_exact (l : Leaf) :
    l.address = [0x10,l.tag] ++ l.payload ++ bytes l.salt := rfl

theorem leaf_rejects_challenge (l : Leaf) : ¬ challengeAddress l.address :=
  leaf_not_challenge l.tag l.payload l.salt

/-- Labels belong to a commitment instance; the root is not its identity. -/
def Leaf.saved (l : Leaf) : CompletionEvent :=
  .save l.instanceId l.root l.position l.label

def Leaf.install (l : Leaf) : CompletionEvent :=
  .install l.instanceId l.root l.position l.address l.label

/-- A natural wrong completion changes a label within one commitment. -/
theorem changed_label_rejected (l : Leaf) (w : State) (different : l.label ≠ w)
    (S : AspisRR.Repaired.Simulator Unit) (trace : CompletionObserver Unit)
    (x : Public) (h : History) (ow : JointCall Unit × ℚ)
    (member : ow ∈ S x h) (positive : 0 < ow.2)
    (first : l.saved ∈ trace x h ow.1)
    (second : .save l.instanceId l.root l.position w ∈ trace x h ow.1) :
    ¬ ImmutableCompletion S trace := by
  intro good
  exact different ((good x h ow member positive).2.1
    l.instanceId l.root l.position l.label w first second)

#print axioms leaf_exact
#print axioms leaf_rejects_challenge
#print axioms changed_label_rejected
end PVSim.Round23
end
