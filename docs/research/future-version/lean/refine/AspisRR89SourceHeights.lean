import AspisRR87JointSatisfier

/-! Source attachment at client aee17fea8c4: multiproof.rs:17-18 fixes
LEAF_BITS=18 for C1, C2 and the padded folded tree. Binary arity has one
bit/level (:32-44); r0/mod.rs:33-34 fixes WORD_LEN=2^20,FIBRE_COUNT=2^18.
This authored classifier does not prove client execution conformance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round89
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
attribute [local instance] Classical.propDecidable

def treeHeight : Tree → Nat
  | .C1 => 18 | .C2 => 18 | .folded => 18

/-- All completions in this same call, including other kinds. No root-read
coverage, accepted-path routing, or collision exclusion is encoded here. -/
def SourceHeights (r : SRun) : Prop :=
  ∀ done id t n e root, r.eventAt done = some (.treeBuilt id t n e root) →
    n = treeHeight t

/-- Height is attached to the source-width read classification, including
cache hits. The retained per-kind byte grammar and ownership are unchanged. -/
def ReadOfKind (x : Public) (h : History) (call : JointCall SRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k : Kind) : Prop :=
  Round84.ReadOfKind x h call log i a v k ∧ SourceHeights call.privateRun

def HonestReadsClassified {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  Round82.EveryReadExactlyOne code ReadOfKind

def HonestRunsClassified {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  Round86.HonestCodeWellFormed4' code ∧ HonestReadsClassified code

theorem height_eq (t : Tree) : treeHeight t = 18 := by cases t <;> rfl

theorem no_taller_kind (t : Tree) : ¬ 18 < treeHeight t := by rw [height_eq]; omega

theorem retained {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (good : HonestRunsClassified code) : Round86.HonestRunsClassified' code := by
  refine ⟨good.1,?_⟩
  intro seed x h H i a v
  dsimp only
  intro hit
  obtain ⟨k,hk,_⟩ := good.2 seed x h H i a v hit
  exact ⟨k,hk.1,fun j hj => Round84.read_kind_unique x h _ _ i a v j k hj hk.1⟩

theorem classified_height (x : Public) (h : History) (call : JointCall SRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k : Kind)
    (read : ReadOfKind x h call log i a v k)
    (done : Nat) (id : CommitmentId) (t : Tree) (n e : Nat) (root : State)
    (marker : call.privateRun.eventAt done = some (.treeBuilt id t n e root)) : n = 18 :=
  (read.2 done id t n e root marker).trans (height_eq t)

/-- The old miniature cannot be offered as the new joint satisfier. -/
theorem round87_not_source_height (base : Leaf) (x : Public) (pub : SourcePublic x)
    (h : History) (H : Bytes → State) :
    ¬ HonestRunsClassified (Round87.code base) := by
  intro good
  have hit : (eval (complete h.table H) (Round87.code base () x h)).1[0]? =
      some (Round87.leafA base,complete h.table H (Round87.leafA base)) := by
    simp only [Round87.code,if_pos pub,Round87.real_eval]
    rfl
  obtain ⟨k,hk,_⟩ := good.2 () x h H 0 _ _ hit
  have marker := (Round87.joint_nonempty base x pub h H).2
  have bad := classified_height x h _ _ 0 _ _ k hk 3 base.instanceId .C1 1 2 _ marker
  omega

#print axioms height_eq
#print axioms no_taller_kind
#print axioms retained
#print axioms classified_height
#print axioms round87_not_source_height
end AspisRR.Round89
end
