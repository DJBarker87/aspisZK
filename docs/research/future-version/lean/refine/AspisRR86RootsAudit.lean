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
    simp [Round47.drawn,Round47.eraseCall,Round47.replay,PVSim.Round23.replay,
      PVSim.Round23.drawn,drawData,receivedRoots,pairRun,SRun.erase,SEvent.erase,
      Provenance.empty,left,right,PVSim.Round23.step,readOne,eventReads,
      Repaired.frameAddress,Repaired.completeEntry] at member
    split_ifs at member <;> simpa using member
  subst value
  exact ⟨3,l.instanceId,t,1,2,rfl⟩

/-- Conversely the exact one-completion run must identify its left-leaf
answer with its full root. Thus the existential guard is NOT an all-oracle
honest-code conformance theorem. -/
theorem pair_roots_forces_left (x : Public) (t : Tree) (l m : Leaf) (root : State)
    (good : RootsBody x Provenance.empty.history (pairRun t l m root)) :
    l.label = root := by
  by_contra different
  exact pair_fails_roots_body x t l m root different good

/-- The equal-answer guard uses two genuinely DIFFERENT hash inputs. It is
therefore inappropriate to present it as a collision-free satisfier. -/
theorem leaf_parent_inputs_differ (l : Leaf) (a b : State) :
    l.address ≠ Fixed.nodeAddress a b := by
  intro eq
  have head := congrArg List.head? eq
  simp [Fixed.nodeAddress,Leaf.address,Fixed.saltedLeafAddress,
    BinMerkle32Leaf.leafInput] at head

/-- All leaves, internal reads and the completion belong to the SAME full
build under the existing bidirectional coverage predicate. -/
theorem pair_tree_wellformed (x : Public) (t : Tree) (l m : Leaf) (root : State)
    (lr : l.root = root) (mr : m.root = root)
    (ids : m.instanceId = l.instanceId) (lp : l.position = 0) (mp : m.position = 1)
    (different : m.address ≠ l.address) :
    WellFormedTree x Provenance.empty.history (pairRun t l m root) := by
  have valid := pair_valid x t l m root lr mr ids lp mp different
  have coverage : ∀ j q,
      (∃ v p c o, (pairRun t l m root).eventAt j = some (.commit t q v p c o) ∧
        q.instanceId = l.instanceId) ↔ (j,q) ∈ (pairBuild l m root).leaves := by
    intro j q
    cases j with
    | zero =>
      simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves,eq_comm]
      intro eq; subst q; rfl
    | succ j => cases j with
      | zero =>
        simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves,eq_comm]
        intro eq; subst q; exact ids.symm
      | succ j => cases j with
        | zero => simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves]
        | succ j => cases j with
          | zero => simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves]
          | succ j => simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves]
  refine ⟨?_,?_,?_⟩
  · intro u q saved
    have eq : u = t ∧ (q = l ∨ q = m) := by
      obtain ⟨v,p,c,o,mem⟩ := saved
      simp only [pairRun,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with eq | eq | eq | eq <;> cases eq
      · exact ⟨rfl,Or.inl rfl⟩
      · exact ⟨rfl,Or.inr rfl⟩
    obtain ⟨eu,eq⟩ := eq
    subst u
    rcases eq with eq | eq
    · subst q
      refine ⟨1,pairBuild l m root,3,lr.symm,?_,by change 2 < 3; omega,?_,?_⟩
      · simpa only [lr] using valid
      · simpa only [lr,pairBuild,TreeBuild.event] using (show (pairRun t l m root).eventAt 3 =
          some (.treeBuilt l.instanceId t 1 2 root) from rfl)
      · exact coverage
    · subst q
      refine ⟨1,pairBuild l m root,3,mr.symm,?_,by change 2 < 3; omega,?_,?_⟩
      · simpa only [mr,ids] using valid
      · simpa only [mr,ids,pairBuild,TreeBuild.event] using (show (pairRun t l m root).eventAt 3 =
          some (.treeBuilt l.instanceId t 1 2 root) from rfl)
      · simpa only [ids] using coverage
  · intro j id u level index le re a b answer pole commit origin hit
    cases j with
    | zero => simp [pairRun,SRun.eventAt] at hit
    | succ j => cases j with
      | zero => simp [pairRun,SRun.eventAt] at hit
      | succ j => cases j with
        | zero =>
          have eq : l.instanceId = id ∧ t = u ∧ 0 = level ∧ 0 = index ∧
              0 = le ∧ 1 = re ∧ l.label = a ∧ m.label = b ∧ root = answer ∧
              false = pole ∧ false = commit ∧ (root,[]) = origin := by
            simpa [pairRun,SRun.eventAt] using hit
          rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
          exact ⟨1,pairBuild l m root,3,root,rfl,valid,by change 2 < 3; omega,
            rfl,by simp [pairBuild,TreeBuild.nodes,TreeBuild.root]⟩
        | succ j => cases j with
          | zero => simp [pairRun,SRun.eventAt] at hit
          | succ j => simp [pairRun,SRun.eventAt] at hit
  · intro done id u n e value hit
    cases done with
    | zero => simp [pairRun,SRun.eventAt] at hit
    | succ done => cases done with
      | zero => simp [pairRun,SRun.eventAt] at hit
      | succ done => cases done with
        | zero => simp [pairRun,SRun.eventAt] at hit
        | succ done => cases done with
          | zero =>
            have eq : l.instanceId = id ∧ t = u ∧ 1 = n ∧ 2 = e ∧ root = value := by
              simpa [pairRun,SRun.eventAt] using hit
            rcases eq with ⟨rfl,rfl,rfl,rfl,rfl⟩
            exact ⟨pairBuild l m root,rfl,rfl,valid,by omega⟩
          | succ done => simp [pairRun,SRun.eventAt] at hit

/-- Bidirectional full-build coverage checks every structured commit answer.
This uses the existing predicate, not a new honest-code assumption. -/
theorem tree_implies_commit (x : Public) (h : History) (r : SRun)
    (good : WellFormedTree x h r) : Round49.WellFormedCommit x h r := by
  intro before after t l v p c o split
  have atEvent : r.eventAt before.length = some (.commit t l v p c o) := by
    simp [SRun.eventAt,split]
  have saved : Round49.Saved r t l := ⟨v,p,c,o,by simp [split]⟩
  obtain ⟨n,b,done,root,valid,prior,marker,coverage⟩ := good.1 t l saved
  have mem := (coverage before.length l).mp ⟨v,p,c,o,atEvent,rfl⟩
  obtain ⟨_,_,vv,pp,cc,oo,hit,received⟩ :=
    covered_leaf_receipt x h r l.instanceId t l.root b 0 before.length l valid mem
  have eq := Option.some.inj (atEvent.symm.trans hit)
  cases eq
  have take : r.events.take before.length = before := by simp [split]
  simpa only [receivedAt,take] using received.symm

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
  simp [buildProgram,eval,le,me]

/-- This is a source-width depth-one build, not a depth-zero or read-free
satisfier. Its only marker is the parent completion. The leaf inputs differ. -/
theorem source_build_satisfier (x : Public) (base : Leaf) :
    ∃ l m root,
      SourceLeaf .C1 l ∧ SourceLeaf .C1 m ∧ m.address ≠ l.address ∧
      (pairBuild l m root).valid x Provenance.empty.history (pairRun .C1 l m root)
        l.instanceId .C1 root 0 ∧
      RootsBody x Provenance.empty.history (pairRun .C1 l m root) ∧
      WellFormedTree x Provenance.empty.history (pairRun .C1 l m root) ∧
      Round49.WellFormedCommit x Provenance.empty.history (pairRun .C1 l m root) ∧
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
  refine ⟨l,m,root,?_,?_,different,?_,?_,?_,?_,?_⟩
  · exact ⟨rfl,by change (0 :: List.replicate 479 (0 : Fin 256)).length = 480; rw [List.length_cons,List.length_replicate]⟩
  · exact ⟨rfl,by change (1 :: List.replicate 479 (1 : Fin 256)).length = 480; rw [List.length_cons,List.length_replicate]⟩
  · exact pair_valid x .C1 l m root rfl rfl rfl rfl rfl different
  · exact equal_pair_roots x .C1 l m root rfl rfl
  · exact pair_tree_wellformed x .C1 l m root rfl rfl rfl rfl rfl different
  · exact tree_implies_commit x _ _
      (pair_tree_wellformed x .C1 l m root rfl rfl rfl rfl rfl different)
  · exact program_constant x .C1 l m root rfl rfl rfl rfl

#print axioms equal_pair_roots
#print axioms pair_roots_forces_left
#print axioms leaf_parent_inputs_differ
#print axioms pair_tree_wellformed
#print axioms tree_implies_commit
#print axioms program_constant
#print axioms source_build_satisfier
end AspisRR.Round86
end
