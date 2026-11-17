import AspisRR85PublicationBoundary

/-! Satisfiability audit. Constant oracle answers are allowed by the existing
model. No collision-free or actual-client conformance claim is made. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round86
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84 Round85
attribute [local instance] Classical.propDecidable

/-- The per-call body of the UNCHANGED Round54 predicate. -/
def RootsBody (x : Public) (h : History) (r : SRun) : Prop :=
  ∀ value ∈ (Round47.drawn x h (Round47.replay x h r)).roots,
    Round54.BuiltRoot r value

/-- A single full-tree completion can cover all three answers if they agree.
This case is permitted; collision freeness is not a RootsBuilt premise. -/
theorem equal_pair_roots (x : Public) (t : Tree) (l m : Leaf) (root : State)
    (left : l.label = root) (right : m.label = root) :
    RootsBody x Provenance.empty.history (pairRun t l m root) := by
  intro value member
  have eq : value = root := by
    simpa [Round47.drawn,Round47.eraseCall,Round47.replay,PVSim.Round23.replay,
      PVSim.Round23.drawn,drawData,receivedRoots,pairRun,SRun.erase,SEvent.erase,
      Provenance.empty,left,right,PVSim.Round23.step,readOne,eventReads,
      Repaired.frameAddress,Repaired.completeEntry] at member
    split_ifs at member <;> simpa using member
  subst value
  exact ⟨3,l.instanceId,t,1,2,rfl⟩

/-- Public input is explicit in the program used below. -/
def buildProgram (x : Public) (t : Tree) (l m : Leaf) :
    Program Bytes State (JointCall SRun) :=
  .ask l.address fun a => .ask m.address fun b =>
    .ask (Fixed.nodeAddress a b) fun root =>
      .done (Round47.replay x Provenance.empty.history
        (pairRun t {l with label := a, root := root}
          {m with label := b, root := root} root))

/-- No existential oracle or annotation hypothesis: evaluation at a constant
oracle really produces these three queries and this completed binary run. -/
theorem program_constant (x : Public) (t : Tree) (l m : Leaf) (root : State)
    (left : l.label = root) (right : m.label = root)
    (lr : l.root = root) (mr : m.root = root) :
    eval (fun _ => root) (buildProgram x t l m) =
      ([(l.address,root),(m.address,root),(Fixed.nodeAddress root root,root)],
        Round47.replay x Provenance.empty.history (pairRun t l m root)) := by
  have le : {l with label := root, root := root} = l := by cases l; simp_all
  have me : {m with label := root, root := root} = m := by cases m; simp_all
  simp [buildProgram,eval,le,me,left,right]

/-- This is a source-width depth-one build, not a depth-zero or read-free
satisfier. Its only marker is the parent completion. The leaf inputs differ. -/
theorem source_build_satisfier (x : Public) (base : Leaf) :
    ∃ l m root,
      SourceLeaf .C1 l ∧ SourceLeaf .C1 m ∧ m.address ≠ l.address ∧
      (pairBuild l m root).valid x Provenance.empty.history (pairRun .C1 l m root)
        l.instanceId .C1 root 0 ∧
      RootsBody x Provenance.empty.history (pairRun .C1 l m root) ∧
      eval (fun _ => root) (buildProgram x .C1 l m) =
        ([(l.address,root),(m.address,root),(Fixed.nodeAddress root root,root)],
          Round47.replay x Provenance.empty.history (pairRun .C1 l m root)) := by
  let root : State := fun _ => 3
  let l : Leaf := {base with root := root,position := 0,tag := treeTag .C1, payload := 0 :: List.replicate 479 0,label := root}
  let m : Leaf := {base with root := root,position := 1,tag := treeTag .C1, payload := 1 :: List.replicate 479 1,label := root}
  have different : m.address ≠ l.address := by
    intro eq
    have octet := congrArg (fun a : Bytes => a[2]?) eq
    change some (1 : Fin 256) = some 0 at octet
    exact (by decide : some (1 : Fin 256) ≠ some 0) octet
  refine ⟨l,m,root,?_,?_,different,?_,?_,?_⟩
  · exact ⟨rfl,by change (0 :: List.replicate 479 (0 : Fin 256)).length = 480; simp⟩
  · exact ⟨rfl,by change (1 :: List.replicate 479 (1 : Fin 256)).length = 480; simp⟩
  · exact pair_valid x .C1 l m root rfl rfl rfl rfl rfl different
  · exact equal_pair_roots x .C1 l m root rfl rfl
  · exact program_constant x .C1 l m root rfl rfl rfl rfl

#print axioms equal_pair_roots
#print axioms program_constant
#print axioms source_build_satisfier
end AspisRR.Round86
end
