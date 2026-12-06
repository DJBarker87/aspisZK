import AspisRR84HonestRunsClassified

/-! Audit before composing the unmatched-root route. These are exact byte
and observer facts; no accepted-root inclusion or client conformance claim. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round85
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
attribute [local instance] Classical.propDecidable

/-- The outer binding is wholly determined by the public operands. Its
length is 30 + |PB| + 1 + 81; no transcript state or private seed is read. -/
theorem public_binding_length (x : Public) (variant : Fin 256) (digest nonce : State) :
    (Fixed.precommitAddress x variant digest nonce).length = 112 + x.pubBytes.length := by
  simp [Fixed.precommitAddress, Fixed.contextBytes, bytes_length]
  omega

/-- SourcePublic supplies the serialization's divisibility by four. This
excludes BOTH absorb families, even when the first 32 bytes equal a state.
No fresh-answer event or probabilistic assertion is needed for this pair. -/
theorem public_binding_not_absorb (x : Public) (pub : SourcePublic x)
    (variant : Fin 256) (digest nonce : State) (s : State) (row n : Nat)
    (tag : Fin 256) (payload : Bytes) (width : payload.length = n) :
    (semanticShape row = some (tag,n) →
      Fixed.precommitAddress x variant digest nonce ≠
        Fixed.semanticAbsorbAddress s row tag payload) ∧
    (openingWidth row = some n →
      Fixed.precommitAddress x variant digest nonce ≠
        Fixed.openingAbsorbAddress s row payload) := by
  constructor
  · intro shape eq
    have len := congrArg List.length eq
    have multiple := semantic_multiple row n tag shape
    rw [public_binding_length] at len
    simp [Fixed.semanticAbsorbAddress, RawTranscriptFrameBytes.absorb,
      RawTranscriptFrameBytes.lengthBytes, bytes_length, width] at len
    have publicMultiple := pub.1
    omega
  · intro shape eq
    have len := congrArg List.length eq
    have multiple := opening_multiple row n shape
    rw [public_binding_length] at len
    simp [Fixed.openingAbsorbAddress, RawTranscriptFrameBytes.absorb,
      RawTranscriptFrameBytes.lengthBytes, bytes_length, width] at len
    have publicMultiple := pub.1
    omega

/-- A minimal ordinary complete binary build: two structured leaf queries,
one parent query, then the parent's completion marker. All other fields are
execution data. The parent and both leaves retain the same instance. -/
def pairRun (t : Tree) (l m : Leaf) (root : State) : SRun :=
  ⟨[], [.commit t l l.label false false (l.label,[]),
    .commit t m m.label false false (m.label,[]),
    .buildNode l.instanceId t 0 0 0 1 l.label m.label root false false (root,[]),
    .treeBuilt l.instanceId t 1 2 root], none⟩

def pairBuild (l m : Leaf) (root : State) : TreeBuild 1 :=
  .node 2 (.leaf 0 l) (.leaf 1 m) root

/-- This is the existing TreeBuild.valid, not a replacement shape predicate.
The inequality excludes a cache hit of the right leaf at the left input. -/
theorem pair_valid (x : Public) (t : Tree) (l m : Leaf) (root : State)
    (leftRoot : l.root = root) (rightRoot : m.root = root)
    (sameId : m.instanceId = l.instanceId)
    (leftPosition : l.position = 0) (rightPosition : m.position = 1)
    (different : m.address ≠ l.address) :
    (pairBuild l m root).valid x Provenance.empty.history (pairRun t l m root)
      l.instanceId t root 0 := by
  have leftNode : Fixed.nodeAddress l.label m.label ≠ l.address := by
    intro eq
    have head := congrArg List.head? eq
    simp [Fixed.nodeAddress,Leaf.address,Fixed.saltedLeafAddress,
      BinMerkle32Leaf.leafInput] at head
  have rightNode : Fixed.nodeAddress l.label m.label ≠ m.address := by
    intro eq
    have head := congrArg List.head? eq
    simp [Fixed.nodeAddress,Leaf.address,Fixed.saltedLeafAddress,
      BinMerkle32Leaf.leafInput] at head
  refine ⟨by change 0 < 2; omega,by change 1 < 2; omega,?_,?_,?_⟩
  · refine ⟨root,false,false,(root,[]),rfl,?_⟩
    simp [receivedAt,pairRun,SEvent.erase,PVSim.Round23.step,readOne,eventReads,
      Provenance.empty,Repaired.frameAddress,Repaired.completeEntry,
      TreeBuild.root,Leaf.address] at leftNode rightNode ⊢
    simp only [leftNode,rightNode,ite_false,Option.getD_none]
  · exact ⟨rfl,leftRoot,leftPosition,l.label,false,false,(l.label,[]),rfl,rfl⟩
  · refine ⟨sameId,rightRoot,rightPosition,m.label,false,false,(m.label,[]),rfl,?_⟩
    simp [receivedAt,pairRun,SEvent.erase,PVSim.Round23.step,readOne,eventReads,
      Provenance.empty,Repaired.frameAddress,Repaired.completeEntry,Leaf.address] at different ⊢
    simp only [different,ite_false,Option.getD_none]

/-- The fixed drawn observer treats the first LEAF answer as a root. This
holds at every leaf width, including every Round84 source-shaped leaf. -/
theorem leaf_answer_drawn (x : Public) (t : Tree) (l m : Leaf) (root : State) :
    l.label ∈ (Round47.drawn x Provenance.empty.history
      (Round47.replay x Provenance.empty.history (pairRun t l m root))).roots := by
  simp [Round47.drawn,Round47.eraseCall,Round47.replay,PVSim.Round23.replay,
    PVSim.Round23.drawn,drawData,receivedRoots,pairRun,SRun.erase,SEvent.erase,
    Provenance.empty]

/-- The actual run has only the parent completion. Hence the per-call body
of RootsBuilt fails whenever the left answer differs from the parent answer.
This is an observer/conformance diagnostic, not a counterexample to the full
accepted context under HonestRunsClassified, which retains RootsBuilt. -/
theorem pair_fails_roots_body (x : Public) (t : Tree) (l m : Leaf) (root : State)
    (different : l.label ≠ root) :
    ¬ (∀ value ∈ (Round47.drawn x Provenance.empty.history
      (Round47.replay x Provenance.empty.history (pairRun t l m root))).roots,
      Round54.BuiltRoot (pairRun t l m root) value) := by
  intro good
  obtain ⟨done,id,u,height,event,hit⟩ := good l.label (leaf_answer_drawn x t l m root)
  cases done with
  | zero => simp [pairRun,SRun.eventAt] at hit
  | succ done => cases done with
    | zero => simp [pairRun,SRun.eventAt] at hit
    | succ done => cases done with
      | zero => simp [pairRun,SRun.eventAt] at hit
      | succ done => cases done with
        | zero =>
          have eq : l.instanceId = id ∧ t = u ∧ 1 = height ∧ 2 = event ∧
              root = l.label := by
            simpa [pairRun,SRun.eventAt] using hit
          exact different eq.2.2.2.2.symm
        | succ done => simp [pairRun,SRun.eventAt] at hit

/-- No free shape or inequality premise is needed for the diagnostic domain.
Both leaves have the exact C1 width and tag. Depth one is a local model test,
not an accepted height-18 execution or a counterexample to the final theorem. -/
theorem source_pair_exists (x : Public) (base : Leaf) :
    ∃ l m root, SourceLeaf .C1 l ∧ SourceLeaf .C1 m ∧
      (pairBuild l m root).valid x Provenance.empty.history (pairRun .C1 l m root)
        l.instanceId .C1 root 0 ∧
      ¬ (∀ value ∈ (Round47.drawn x Provenance.empty.history
        (Round47.replay x Provenance.empty.history (pairRun .C1 l m root))).roots,
        Round54.BuiltRoot (pairRun .C1 l m root) value) := by
  let root : State := fun _ => 3
  let l : Leaf := { base with root := root, position := 0, tag := treeTag .C1, payload := 0 :: List.replicate 479 0, label := fun _ => 1 }
  let m : Leaf := { base with root := root, position := 1, tag := treeTag .C1, payload := 1 :: List.replicate 479 1, label := fun _ => 2 }
  have different : m.address ≠ l.address := by
    intro eq
    have octet := congrArg (fun a : Bytes => a[2]?) eq
    change some (1 : Fin 256) = some 0 at octet
    exact (by decide : some (1 : Fin 256) ≠ some 0) octet
  have outputDifferent : l.label ≠ root := by
    intro eq
    have byte := congrFun eq 0
    change (1 : Fin 256) = 3 at byte
    exact (by decide : (1 : Fin 256) ≠ 3) byte
  refine ⟨l,m,root,?_,?_,?_,pair_fails_roots_body x .C1 l m root outputDifferent⟩
  · refine ⟨rfl,?_⟩
    change (0 :: List.replicate 479 (0 : Fin 256)).length = 480
    rw [List.length_cons,List.length_replicate]
  · refine ⟨rfl,?_⟩
    change (1 :: List.replicate 479 (1 : Fin 256)).length = 480
    rw [List.length_cons,List.length_replicate]
  · exact pair_valid x .C1 l m root rfl rfl rfl rfl rfl different

#print axioms public_binding_length
#print axioms public_binding_not_absorb
#print axioms pair_valid
#print axioms leaf_answer_drawn
#print axioms pair_fails_roots_body
#print axioms source_pair_exists
end AspisRR.Round85
end
