import AspisRR322Alignment
import AspisRRKS28Levels

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round322
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round226 AspisRR.Round318 AspisRR.Round320 AspisRR.Round321
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

open AspisR1.BinMerkle32Path
open Round50 (TreeBuild RecordedInputs)
open Round51 (position position_slots)
open AspisRefine.HonestMerkleTree (appendPath)

/-- The node parameter interpreted on the existing binary-children data. -/
def childrenNode (node : NodeAddress) (c : Fin 2 → State) : Bytes := node (c 0) (c 1)

def fullTrace (node : NodeAddress) (H : Bytes → State) {ss : List (Fin 2)}
    (p : Path ss) (a : Bytes) : List Bytes :=
  a :: RoundKS28.trace (childrenNode node) p (H a) H

theorem fold_append (node : NodeAddress) (H : Bytes → State) {ss ts : List (Fin 2)}
    (p : Path ss) (q : Path ts) (v : State) :
    RoundKS28.fold (childrenNode node) (appendPath p q) v H =
      RoundKS28.fold (childrenNode node) q (RoundKS28.fold (childrenNode node) p v H) H := by
  induction p generalizing v with
  | nil => rfl
  | cons siblings tail ih =>
    simp only [appendPath,RoundKS28.fold]
    exact ih _

theorem trace_append (node : NodeAddress) (H : Bytes → State) {ss ts : List (Fin 2)}
    (p : Path ss) (q : Path ts) (v : State) :
    RoundKS28.trace (childrenNode node) (appendPath p q) v H =
      RoundKS28.trace (childrenNode node) p v H ++
        RoundKS28.trace (childrenNode node) q (RoundKS28.fold (childrenNode node) p v H) H := by
  induction p generalizing v with
  | nil => rfl
  | cons siblings tail ih =>
    simp only [appendPath,RoundKS28.trace,RoundKS28.fold,List.cons_append]
    exact congrArg (List.cons _) (ih _)

theorem build_path (node : NodeAddress) (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (consistent : ∀ q ∈ Round321.sharedLog node x h r, q.2 = H q.1)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i j : Nat) (l : Leaf)
    (valid : b.validAt node x h r id t root i) (member : (j,l) ∈ b.leaves) :
    ∃ slots : List (Fin 2), slots.length = n ∧ l.position = position slots i ∧
      ∃ path : Path slots, RoundKS28.fold (childrenNode node) path (H l.address) H = b.root ∧
        RecordedInputs H (Round321.sharedLog node x h r)
          (fullTrace node H path l.address) := by
  induction b generalizing i with
  | leaf k q =>
    have eq := List.mem_singleton.mp member
    have el : l = q := congrArg Prod.snd eq
    subst l
    obtain ⟨_,_,pos,v,p,c,o,atEvent,answer⟩ := valid
    have logged := Round321.commit_logged node x h r k t q v p c o atEvent
    rw [answer] at logged
    have label : q.label = H q.address := consistent _ logged
    refine ⟨[],rfl,pos,.nil,label.symm,?_⟩
    intro a ha
    have ea : a = q.address := List.mem_singleton.mp ha
    subst a
    rw [← label]
    exact logged
  | @node n k a b value ia ib =>
    obtain ⟨v,p,c,o,atEvent,answer⟩ := valid.2.2.1
    have logged := Round321.node_logged node x h r k id t n i a.event b.event a.root b.root v p c o atEvent
    rw [answer] at logged
    have received : value = H (node a.root b.root) := consistent _ logged
    have hash : H (childrenNode node (![a.root,b.root] : Children)) = value := received.symm
    have recorded : (childrenNode node (![a.root,b.root] : Children),
        H (childrenNode node (![a.root,b.root] : Children))) ∈ Round321.sharedLog node x h r := by
      change (node a.root b.root,H (node a.root b.root)) ∈ _
      simpa only [← received] using logged
    have extend (s : Fin 2) (child : TreeBuild n)
        (childRoot : child.root = (![a.root,b.root] : Children) s)
        (result : ∃ slots : List (Fin 2), slots.length = n ∧
          l.position = position slots (2*i+s.val) ∧
          ∃ path : Path slots, RoundKS28.fold (childrenNode node) path (H l.address) H = child.root ∧
            RecordedInputs H (Round321.sharedLog node x h r)
              (fullTrace node H path l.address)) :
        ∃ slots : List (Fin 2), slots.length = n+1 ∧ l.position = position slots i ∧
          ∃ path : Path slots, RoundKS28.fold (childrenNode node) path (H l.address) H = value ∧
            RecordedInputs H (Round321.sharedLog node x h r)
              (fullTrace node H path l.address) := by
      obtain ⟨slots,len,pos,path,fold,reads⟩ := result
      have fill : fillChild s (![a.root,b.root] : Children) child.root =
          (![a.root,b.root] : Children) := by
        rw [childRoot]
        exact Function.update_eq_self _ _
      refine ⟨slots++[s],by simp [len],?_,
        appendPath path (.cons (slot := s) (![a.root,b.root] : Children) .nil),?_,?_⟩
      · simpa only [position,List.foldr_append,List.foldr_cons,List.foldr_nil] using pos
      · rw [fold_append,fold]
        simpa only [RoundKS28.fold,fill] using hash
      · intro q hq
        simp only [fullTrace,trace_append,fold,RoundKS28.trace,fill,
          List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hq
        rcases hq with eq | old | eq
        · subst q
          exact reads _ List.mem_cons_self
        · exact reads q (List.mem_cons_of_mem _ old)
        · subst q
          exact recorded
    rcases List.mem_append.mp member with left | right
    · exact extend 0 a rfl (ia (2*i) valid.2.2.2.1 left)
    · exact extend 1 b rfl (ib (2*i+1) valid.2.2.2.2 right)

/-- Completed coverage discharges the historical recorded-path premise for
EVERY saved leaf, at its exact position and its actual (existential) depth. -/
theorem historical_path (node : NodeAddress) (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (consistent : ∀ q ∈ Round321.sharedLog node x h r, q.2 = H q.1)
    (good : Round321.WellFormedTree node x h r) (t : Tree) (l : Leaf)
    (saved : Round49.Saved r t l) :
    ∃ n, ∃ path : Path (BinMultiproof.slots n l.position),
      RoundKS28.fold (childrenNode node) path (H l.address) H = l.root ∧
      RecordedInputs H (Round321.sharedLog node x h r)
        (fullTrace node H path l.address) := by
  obtain ⟨n,b,done,root,valid,prior,marker,coverage⟩ := good.1 t l saved
  obtain ⟨v,p,c,o,mem⟩ := saved
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  have member := (coverage j l).mp ⟨v,p,c,o,hit,rfl⟩
  obtain ⟨slots,len,pos,path,fold,reads⟩ := build_path node H x h r consistent
    l.instanceId t l.root b 0 j l valid member
  have eq : BinMultiproof.slots n l.position = slots := by
    rw [← len,pos]
    exact position_slots slots 0
  refine ⟨n,?_⟩
  rw [eq]
  exact ⟨path,fold.trans root,reads⟩

#print axioms fold_append
#print axioms trace_append
#print axioms build_path
#print axioms historical_path
end AspisRR.Round322
end
