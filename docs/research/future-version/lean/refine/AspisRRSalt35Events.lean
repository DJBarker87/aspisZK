import AspisRRSalt34Stage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt35
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt9

/-- Generalised tree events retain the actual leaf data and node domain tag. -/
inductive TreeEvent where
  | leaf (family : Tree) (leaf : Leaf) (answer : State)
      (pole commit : Bool) (origin : State × List Bytes)
  | node (tag : Fin 256) (instanceId : CommitmentId) (family : Tree)
      (level index leftEvent rightEvent : Nat) (left right answer : State)
      (pole commit : Bool) (origin : State × List Bytes)
  | built (instanceId : CommitmentId) (marker : Tree)
      (height rootEvent : Nat) (root : State)

/-- Chronological oracle reads, retaining both the arbitrary leaf frame and node tag. -/
def TreeEvent.reads : TreeEvent → List (Bytes × State)
  | .leaf _ l v _ _ _ => [(l.address, v)]
  | .node tag _ _ _ _ _ _ l r v _ _ _ => [(nodeAddrT tag l r, v)]
  | .built _ _ _ _ _ => []

/-- Projection to the existing consumer is available only for its fixed node domain. -/
def TreeEvent.toDefault : TreeEvent → Option SEvent
  | .leaf f l v p c o => some (.commit f l v p c o)
  | .node tag id f level index le re l r v p c o =>
      if tag = 0x12 then some (.buildNode id f level index le re l r v p c o) else none
  | .built id marker height rootEvent root => some (.treeBuilt id marker height rootEvent root)

theorem leaf_reads (family : Tree) (l : Leaf) (v : State) (p c : Bool)
    (o : State × List Bytes) :
    (TreeEvent.leaf family l v p c o).reads = [([0x10,l.tag] ++ l.payload ++ bytes l.salt,v)] := rfl

theorem node_reads (tag : Fin 256) (id : CommitmentId) (family : Tree)
    (level index le re : Nat) (l r v : State) (p c : Bool) (o : State × List Bytes) :
    (TreeEvent.node tag id family level index le re l r v p c o).reads =
      [(nodeAddrT tag l r,v)] := rfl

/-- At the consumer's default node tag, projection preserves the complete read list. -/
theorem default_reads (x : Public) (e : TreeEvent) (old : SEvent)
    (h : e.toDefault = some old) : e.reads = allReads x old.erase := by
  cases e with
  | leaf f l v p c o =>
      simp only [TreeEvent.toDefault, Option.some.injEq] at h
      subst old
      rfl
  | node tag id f level index le re l r v p c o =>
      by_cases ht : tag = 0x12
      · subst tag
        simp [TreeEvent.toDefault] at h
        subst old
        simp only [TreeEvent.reads, nodeAddrT_default]
        rfl
      · simp [TreeEvent.toDefault, ht] at h
  | built id marker height rootEvent root =>
      simp only [TreeEvent.toDefault, Option.some.injEq] at h
      subst old
      rfl

#print axioms leaf_reads
#print axioms node_reads
#print axioms default_reads
end AspisRR.RoundSalt35
end
